import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let n : ℕ := 3 ^ k
    ∃ (M : Matrix (Fin n) (Fin n) ℤ) (gamma : ℤ),
      gamma ≠ 0 ∧
      M * Matrix.transpose M = gamma • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      Finset.univ.sum (fun i : Fin n => (M i i) ^ 2) = gamma ∧
      Finset.univ.sum (fun i : Fin n => (M i (Fin.rev i)) ^ 2) = gamma ∧
      Function.Injective (fun p : Fin n × Fin n => (M p.1 p.2) ^ 2)
