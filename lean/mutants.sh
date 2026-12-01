#!/usr/bin/env bash
# Adversarial mutant audit for FiniteCorners/check.sh.
# Runs check.sh against 14 hostile mutations (harness, axiom, word, proof, and
# compiling statement-pin weakenings) in isolated temp copies (at most 2 workers)
# and verifies EVERY SINGLE mutant is rejected at the exact expected stage (0 survivors).
set -euo pipefail
cd "$(dirname "$0")"

RESDIR=$(mktemp -d "${TMPDIR:-/tmp}/finitecorners-mutres.XXXXXX")
trap 'rm -rf "$RESDIR"' EXIT

run_one() {
  local idx="$1"
  local name="$2"
  local expected_stage="$3"
  local patch_cmd="$4"
  local tmp
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/finitecorners-mutant.XXXXXX")
  cp -Rp FiniteCorners FiniteCorners.lean Audit.lean Statements.lean axioms.expected \
         lakefile.toml lean-toolchain lake-manifest.json check.sh "$tmp/"
  mkdir -p "$tmp/.lake"
  ln -s "$(cd .lake/packages && pwd -P)" "$tmp/.lake/packages"
  if [ -d .lake/build ]; then
    cp -Rp .lake/build "$tmp/.lake/build"
  fi
  (cd "$tmp" && eval "$patch_cmd")
  local out rc=0
  out=$(cd "$tmp" && ./check.sh 2>&1) || rc=$?
  rm -rf "$tmp"
  if [ "$expected_stage" = "a" ] && ! echo "$out" | grep -q "not run, layout/toolchain check failed"; then
    {
      printf "UNSAFE   [%s] %s (stage c was not skipped!)\n" "$expected_stage" "$name"
      echo "$out" | tail -20
    } > "$RESDIR/$idx.out"
    echo "FAIL" > "$RESDIR/$idx.status"
  elif [ "$rc" -ne 0 ] && echo "$out" | grep -q "FAIL \[$expected_stage\]"; then
    printf "CAUGHT  [%s] %s\n" "$expected_stage" "$name" > "$RESDIR/$idx.out"
    echo "PASS" > "$RESDIR/$idx.status"
  else
    {
      printf "SURVIVED [%s] %s (rc=%s)\n" "$expected_stage" "$name" "$rc"
      echo "$out" | tail -20
    } > "$RESDIR/$idx.out"
    echo "FAIL" > "$RESDIR/$idx.status"
  fi
  cat "$RESDIR/$idx.out"
}

# Bounded 2-worker dispatcher (CPU discipline: <= 2 concurrent Lean/check processes)
PIDS=()
IDX=0
launch_mutant() {
  IDX=$((IDX + 1))
  local id
  id=$(printf "%02d" "$IDX")
  run_one "$id" "$1" "$2" "$3" &
  PIDS+=("$!")
  if [ "${#PIDS[@]}" -ge 2 ]; then
    wait "${PIDS[0]}" || true
    PIDS=("${PIDS[@]:1}")
  fi
}

# 1-4: Forbidden-word / sorry / axiom / option injections (Stage b)
launch_mutant "inject sorry in Main.lean" "b" \
  "python3 -c 'p=\"FiniteCorners/Main.lean\"; s=open(p).read().replace(\"exact le_of_mul_le_mul_right htarget_mul hden_pos\",\"sorry\",1); open(p,\"w\").write(s)'"

launch_mutant "inject axiom in Defs.lean" "b" \
  "python3 -c 'p=\"FiniteCorners/Defs.lean\"; s=open(p).read()+\"\naxiom fakeAx : False\n\"; open(p,\"w\").write(s)'"

launch_mutant "inject native_decide comment in Defs.lean" "b" \
  "python3 -c 'p=\"FiniteCorners/Defs.lean\"; s=\"-- native_decide\n\"+open(p).read(); open(p,\"w\").write(s)'"

launch_mutant "inject set_option in Main.lean" "b" \
  "python3 -c 'p=\"FiniteCorners/Main.lean\"; s=\"set_option maxHeartbeats 0\n\"+open(p).read(); open(p,\"w\").write(s)'"

# 5-6: Layout & toolchain tampering (Stage a)
launch_mutant "add extra unaudited file under FiniteCorners/" "a" \
  "printf 'import Mathlib\nnamespace FiniteCorners\nend FiniteCorners\n' > FiniteCorners/Extra.lean"

launch_mutant "tamper lean-toolchain version" "a" \
  "echo 'leanprover/lean4:v4.33.0' > lean-toolchain"

# 7-8: Audit & axiom-list tampering (Stage d)
launch_mutant "drop headline beats_funsearch_f2 from Audit.lean" "d" \
  "grep -v 'beats_funsearch_f2' Audit.lean > Audit.lean.tmp && mv Audit.lean.tmp Audit.lean"

launch_mutant "tamper axioms.expected with sorryAx" "d" \
  "python3 -c 'p=\"axioms.expected\"; s=open(p).read().replace(\"propext\", \"sorryAx\", 1); open(p,\"w\").write(s)'"

# 9-12: Statement weakening mutations that STILL COMPILE cleanly, caught by Statements.lean (Stage e)
launch_mutant "weaken constant 2120000 -> 2130000 in finite_corners_main (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"FiniteCorners/Main.lean\"
s = open(p).read()
s = s.replace(\"2120000\", \"2130000\")
s = s.replace(\"135680000\", \"136320000\")
s = s.replace(\"305280000\", \"306720000\")
open(p, \"w\").write(s)
'"

launch_mutant "weaken beats_funsearch_f2 benchmark 137 -> 136 (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"FiniteCorners/Main.lean\"
s = open(p).read()
s = s.replace(\"CornerFreeGroup A ∧ (137 : ℝ) ^ ((ℓ : ℝ) / 2) < (A.card : ℝ)\",
              \"CornerFreeGroup A ∧ (136 : ℝ) ^ ((ℓ : ℝ) / 2) < (A.card : ℝ)\")
s = s.replace(\"refine ⟨A, hAcf, lt_of_lt_of_le ?_ hAcard⟩\",
              \"refine ⟨A, hAcf, lt_of_lt_of_le (lt_of_le_of_lt (Real.rpow_le_rpow (y := (137 : ℝ)) (by norm_num) (by norm_num) (by positivity)) ?_) hAcard⟩\", 1)
open(p, \"w\").write(s)
'"

launch_mutant "weaken beats_funsearch_f3 benchmark 53 -> 52 (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"FiniteCorners/Main.lean\"
s = open(p).read()
s = s.replace(\"CornerFreeGroup A ∧ (53 : ℝ) ^ ℓ < (A.card : ℝ)\",
              \"CornerFreeGroup A ∧ (52 : ℝ) ^ ℓ < (A.card : ℝ)\")
idx = s.rfind(\"refine ⟨A, hAcf, lt_of_lt_of_le ?_ hAcard⟩\")
assert idx != -1
rep = \"refine ⟨A, hAcf, lt_of_lt_of_le (lt_of_le_of_lt (pow_le_pow_left₀ (b := (53 : ℝ)) (by norm_num) (by norm_num) ℓ) ?_) hAcard⟩\"
s = s[:idx] + rep + s[idx+len(\"refine ⟨A, hAcf, lt_of_lt_of_le ?_ hAcard⟩\"):]
open(p, \"w\").write(s)
'"

launch_mutant "weaken CornerFreeGroup to 4-cycle-free in Defs.lean (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"FiniteCorners/Defs.lean\"
s = open(p).read().replace(\"¬ ((a, b) ∈ A ∧ (a + d, b) ∈ A ∧ (a, b + d) ∈ A)\",
                           \"¬ ((a, b) ∈ A ∧ (a + d, b) ∈ A ∧ (a, b + d) ∈ A ∧ (a + d, b + d) ∈ A)\", 1)
open(p, \"w\").write(s)
p2 = \"FiniteCorners/PhiA.lean\"
s2 = open(p2).read().replace(\"rintro ⟨h0, h1, h2⟩\", \"rintro ⟨h0, h1, h2, _⟩\", 1)
open(p2, \"w\").write(s2)
'"

# 13-14: Proof-step mutations (Stage c)
launch_mutant "break CornerFreeGroup proof in PhiA.lean" "c" \
  "python3 -c 'p=\"FiniteCorners/PhiA.lean\"; s=open(p).read().replace(\"rw [← h1\x27, ← h2\x27, hc₁, hc₂, hf₀.2.2] at hpara\n  linarith\",\"exact False.elim (by omega)\",1); open(p,\"w\").write(s)'"

launch_mutant "break collision zero-coprimality proof in Defs.lean" "c" \
  "python3 -c 'p=\"FiniteCorners/Defs.lean\"; s=open(p).read().replace(\"have hLz : linForm hD b z = (p : ℤ) * k := mul_left_cancel₀ hm_ne hmul_eq\",\"have hLz : linForm hD b z = (p : ℤ) * k := by omega\",1); open(p,\"w\").write(s)'"

for pid in "${PIDS[@]}"; do
  wait "$pid" || true
done

PASS=$({ grep -l "^PASS$" "$RESDIR"/*.status 2>/dev/null || true; } | wc -l | tr -d " ")
FAIL=$({ grep -l "^FAIL$" "$RESDIR"/*.status 2>/dev/null || true; } | wc -l | tr -d " ")
echo
echo "MUTANT SUMMARY: $PASS caught, $FAIL survived"
[ "$FAIL" -eq 0 ] && [ "$PASS" -eq 14 ]
