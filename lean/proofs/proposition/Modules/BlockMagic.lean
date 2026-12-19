import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Matrix Equiv Finset
open scoped BigOperators

namespace EulerMagic

theorem orth_column {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (g : ℤ) (hg : g≠0)
    (h : A*Aᵀ=g • 1) : Aᵀ*A=g • 1 := by
  let B := A.map (Int.castRingHom ℚ)
  have hb : B*Bᵀ=(g:ℚ) • 1 := by
    have hh := congrArg (fun C : Matrix (Fin n) (Fin n) ℤ => C.map (Int.castRingHom ℚ)) h
    rw [Matrix.map_mul (f := Int.castRingHom ℚ),Matrix.transpose_map] at hh
    change B*Bᵀ = _
    rw [hh]
    ext i j
    change ((g * (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) = (g:ℚ) * (1 : Matrix (Fin n) (Fin n) ℚ) i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have hq : (g:ℚ)≠0 := by exact_mod_cast hg
  have h1 : B*((g:ℚ)⁻¹ • Bᵀ)=1 := by
    rw [Matrix.mul_smul,hb,smul_smul,inv_mul_cancel₀ hq,one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have h3 := congrArg (fun C : Matrix (Fin n) (Fin n) ℚ => (g:ℚ) • C) h2
  rw [smul_smul,mul_inv_cancel₀ hq,one_smul] at h3
  apply Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
  change (Aᵀ*A).map (Int.castRingHom ℚ)=(g • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℚ)
  rw [Matrix.map_mul (f := Int.castRingHom ℚ),Matrix.transpose_map]
  change Bᵀ*B=_
  rw [h3]
  ext i j
  change (g:ℚ) * (1 : Matrix (Fin n) (Fin n) ℚ) i j = ((g * (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ)
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

end EulerMagic

namespace EulerMagic

open Matrix Finset

def squared (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => A i j ^ 2

theorem semi_magic (A : Matrix (Fin 3) (Fin 3) ℤ) (g : ℤ) (hg : g≠0)
    (h : A*Aᵀ=g • 1) :
    (∀ i, ∑ j, squared A i j=g) ∧ (∀ j, ∑ i, squared A i j=g) := by
  constructor
  · intro i
    have hh := congrFun (congrFun h i) i
    simpa [Matrix.mul_apply, squared, pow_two] using hh
  · intro j
    have hh := congrFun (congrFun (orth_column A g hg h) j) j
    simpa [Matrix.mul_apply, squared, pow_two] using hh

def semiArray (a b c d g : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a,b,g-a-b; c,d,g-c-d; g-a-c,g-b-d,a+b+c+d-g]

theorem semiArray_repr (A : Matrix (Fin 3) (Fin 3) ℤ) (g : ℤ)
    (hrow : ∀ i, ∑ j, A i j=g) (hcol : ∀ j, ∑ i, A i j=g) :
    A=semiArray (A 0 0) (A 0 1) (A 1 0) (A 1 1) g := by
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  have hv0 := hcol 0
  have hv1 := hcol 1
  simp only [Fin.sum_univ_three] at h0 h1 h2 hv0 hv1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [semiArray] <;> omega

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset
open scoped BigOperators

noncomputable def L2 : (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) :=
  Equiv.ofBijective (fun (x,y) => (x+y,2*x+y)) (by decide)

noncomputable def L3 : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3) :=
  Equiv.ofBijective (fun (x,y,z) => (z,x+y,x+2*y)) (by decide)

theorem diag2 (a b c d g e f h i j : ℤ) :
    (∑ v : Fin 3 × Fin 3, semiArray a b c d g (L2 v).1 v.1 *
      semiArray e f h i j (L2 v).2 v.2) = g*j := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three,L2,semiArray,Fin.add_def,Fin.mul_def]
  ring

theorem anti2 (a b c d g e f h i j : ℤ) :
    (∑ v : Fin 3 × Fin 3, semiArray a b c d g (L2 v).1 (Fin.rev v.1) *
      semiArray e f h i j (L2 v).2 (Fin.rev v.2)) = g*j := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three,L2,semiArray,Fin.rev,Fin.add_def,Fin.mul_def]
  ring

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset

theorem diag3 (a b c d g e f h i j l m n o p : ℤ) :
    (∑ v : Fin 3 × Fin 3 × Fin 3, semiArray a b c d g (L3 v).1 v.1 *
      semiArray e f h i j (L3 v).2.1 v.2.1 * semiArray l m n o p (L3 v).2.2 v.2.2) = g*j*p := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three,L3,semiArray,Fin.add_def,Fin.mul_def]
  ring

theorem anti3 (a b c d g e f h i j l m n o p : ℤ) :
    (∑ v : Fin 3 × Fin 3 × Fin 3, semiArray a b c d g (L3 v).1 (Fin.rev v.1) *
      semiArray e f h i j (L3 v).2.1 (Fin.rev v.2.1) *
      semiArray l m n o p (L3 v).2.2 (Fin.rev v.2.2)) = g*j*p := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three,L3,semiArray,Fin.rev,Fin.add_def,Fin.mul_def]
  ring

end EulerMagic
