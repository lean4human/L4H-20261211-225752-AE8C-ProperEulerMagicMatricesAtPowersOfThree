import BlockMagic

open Matrix Equiv Finset
open scoped BigOperators

namespace EulerMagic

def Magic {V : Type*} [Fintype V] [DecidableEq V]
    (rev : V → V) (A : Matrix V V ℤ) (g : ℤ) : Prop :=
  A*Aᵀ=g • 1 ∧ (∑ v, A v v ^ 2)=g ∧ (∑ v, A v (rev v) ^ 2)=g

def productMatrix {V W : Type*} (A : Matrix V V ℤ) (B : Matrix W W ℤ) :
    Matrix (V × W) (V × W) ℤ :=
  fun x y => A x.1 y.1 * B x.2 y.2

theorem product_orth {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V ℤ) (B : Matrix W W ℤ) (g h : ℤ)
    (ha : A*Aᵀ=g • 1) (hb : B*Bᵀ=h • 1) :
    productMatrix A B * (productMatrix A B)ᵀ = (g*h) • 1 := by
  ext x y
  have he : (productMatrix A B * (productMatrix A B)ᵀ) x y =
      (A*Aᵀ) x.1 y.1 * (B*Bᵀ) x.2 y.2 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,productMatrix,Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,ha,hb]
  rcases x with ⟨i,j⟩
  rcases y with ⟨u,v⟩
  by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

theorem product_magic {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (a : V → V) (b : W → W) (A : Matrix V V ℤ) (B : Matrix W W ℤ) (g h : ℤ)
    (ha : Magic a A g) (hb : Magic b B h) :
    Magic (fun v => (a v.1,b v.2)) (productMatrix A B) (g*h) := by
  refine ⟨product_orth A B g h ha.1 hb.1,?_,?_⟩
  · simp only [productMatrix,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,ha.2.1,hb.2.1]
  · simp only [productMatrix,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,ha.2.2,hb.2.2]

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset
open scoped BigOperators

def reindexRows {V : Type*} (L : V ≃ V) (A : Matrix V V ℤ) : Matrix V V ℤ :=
  fun x y => A (L x) y

theorem reindex_orth {V : Type*} [Fintype V] [DecidableEq V]
    (L : V ≃ V) (A : Matrix V V ℤ) (g : ℤ) (ha : A*Aᵀ=g • 1) :
    reindexRows L A * (reindexRows L A)ᵀ=g • 1 := by
  ext i j
  have h : (reindexRows L A * (reindexRows L A)ᵀ) i j=(A*Aᵀ) (L i) (L j) := rfl
  rw [h,ha]
  simp [Matrix.one_apply]

theorem block2_magic (A B : Matrix (Fin 3) (Fin 3) ℤ) (g h : ℤ)
    (hg : g≠0) (hh : h≠0) (ha : A*Aᵀ=g • 1) (hb : B*Bᵀ=h • 1) :
    Magic (fun v : Fin 3 × Fin 3 => (Fin.rev v.1,Fin.rev v.2))
      (reindexRows L2 (productMatrix A B)) (g*h) := by
  have hA := semi_magic A g hg ha
  have hB := semi_magic B h hh hb
  have hA' := semiArray_repr (squared A) g hA.1 hA.2
  have hB' := semiArray_repr (squared B) h hB.1 hB.2
  refine ⟨reindex_orth _ _ _ (product_orth A B g h ha hb),?_,?_⟩
  · simp only [reindexRows,productMatrix,mul_pow]
    change (∑ v : Fin 3 × Fin 3, squared A (L2 v).1 v.1 * squared B (L2 v).2 v.2)=g*h
    rw [hA',hB']
    exact diag2 _ _ _ _ _ _ _ _ _ _
  · simp only [reindexRows,productMatrix,mul_pow]
    change (∑ v : Fin 3 × Fin 3, squared A (L2 v).1 (Fin.rev v.1) * squared B (L2 v).2 (Fin.rev v.2))=g*h
    rw [hA',hB']
    exact anti2 _ _ _ _ _ _ _ _ _ _

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset
open scoped BigOperators

theorem block3_magic (A B C : Matrix (Fin 3) (Fin 3) ℤ) (g h j : ℤ)
    (hg : g≠0) (hh : h≠0) (hj : j≠0) (ha : A*Aᵀ=g • 1) (hb : B*Bᵀ=h • 1) (hc : C*Cᵀ=j • 1) :
    Magic (fun v : Fin 3 × Fin 3 × Fin 3 => (Fin.rev v.1,Fin.rev v.2.1,Fin.rev v.2.2))
      (reindexRows L3 (productMatrix A (productMatrix B C))) (g*(h*j)) := by
  have hA := semi_magic A g hg ha
  have hB := semi_magic B h hh hb
  have hC := semi_magic C j hj hc
  have hA' := semiArray_repr (squared A) g hA.1 hA.2
  have hB' := semiArray_repr (squared B) h hB.1 hB.2
  have hC' := semiArray_repr (squared C) j hC.1 hC.2
  refine ⟨reindex_orth _ _ _ (product_orth A _ g (h*j) ha (product_orth B C h j hb hc)),?_,?_⟩
  · simp only [reindexRows,productMatrix,mul_pow]
    change (∑ v : Fin 3 × Fin 3 × Fin 3, squared A (L3 v).1 v.1 *
      (squared B (L3 v).2.1 v.2.1 * squared C (L3 v).2.2 v.2.2))=g*(h*j)
    rw [hA',hB',hC']
    simpa only [mul_assoc] using diag3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [reindexRows,productMatrix,mul_pow]
    change (∑ v : Fin 3 × Fin 3 × Fin 3, squared A (L3 v).1 (Fin.rev v.1) *
      (squared B (L3 v).2.1 (Fin.rev v.2.1) * squared C (L3 v).2.2 (Fin.rev v.2.2)))=g*(h*j)
    rw [hA',hB',hC']
    simpa only [mul_assoc] using anti3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset

theorem prod_rev {m n : ℕ} (x : Fin m × Fin n) :
    Fin.rev (finProdFinEquiv x) = finProdFinEquiv (Fin.rev x.1,Fin.rev x.2) := by
  apply Fin.ext
  change m*n-(x.2.val+n*x.1.val+1) = (n-(x.2.val+1))+n*(m-(x.1.val+1))
  rw [show m-(x.1.val+1)=m-1-x.1.val by omega,show n-(x.2.val+1)=n-1-x.2.val by omega]
  have hm : 1≤m := by have h := x.1.isLt; omega
  have hn : 1≤n := by have h := x.2.isLt; omega
  have he : n*(m-1-x.1.val)=m*n-n-n*x.1.val := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_comm n m]
  rw [he]
  have hle := Nat.mul_le_mul_left n (show x.1.val+1≤m from x.1.isLt)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n m] at hle
  omega

theorem magic_transport {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (r : V → V) (s : W → W) (hr : ∀ v, e (r v)=s (e v))
    (A : Matrix V V ℤ) (g : ℤ) (h : Magic r A g) :
    Magic s (fun i j => A (e.symm i) (e.symm j)) g := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    change (∑ v : W, A (e.symm i) (e.symm v) * A (e.symm j) (e.symm v)) = _
    rw [Equiv.sum_comp e.symm (fun v => A (e.symm i) v * A (e.symm j) v)]
    change (A*Aᵀ) (e.symm i) (e.symm j)=_
    rw [h.1]
    by_cases h : i=j <;> simp [h]
  · simpa using (Equiv.sum_comp e.symm (fun v => A v v ^ 2)).trans h.2.1
  · have he (w : W) : e.symm (s w)=r (e.symm w) := by
      apply e.injective
      rw [e.apply_symm_apply,hr,e.apply_symm_apply]
    simp_rw [he]
    exact (Equiv.sum_comp e.symm (fun v => A v (r v)^2)).trans h.2.2

end EulerMagic
