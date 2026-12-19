import TensorMagic

open Matrix Equiv Finset
open scoped BigOperators

namespace EulerMagic

def IndexedMagic (k : ℕ) (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (g : Fin k → ℤ) : Prop :=
  ∃ M : Matrix (Fin (3^k)) (Fin (3^k)) ℤ,
    Magic Fin.rev M (∏ i, g i) ∧
    ∃ label : Fin (3^k) × Fin (3^k) → (Fin k → Fin 3 × Fin 3),
      Function.Injective label ∧ ∀ x, M x.1 x.2 ^ 2 = ∏ i, A i (label x i).1 (label x i).2 ^ 2

theorem indexed_two (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ) (g : Fin 2 → ℤ)
    (h : ∀ i, g i≠0 ∧ A i*(A i)ᵀ=g i • 1) : IndexedMagic 2 A g := by
  let e : Fin 3 × Fin 3 ≃ Fin (3^2) := finProdFinEquiv
  let M := reindexRows L2 (productMatrix (A 0) (A 1))
  let B : Matrix (Fin (3^2)) (Fin (3^2)) ℤ := fun i j => M (e.symm i) (e.symm j)
  have hB := magic_transport e (fun v => (Fin.rev v.1,Fin.rev v.2)) Fin.rev
    (fun v => (prod_rev v).symm) M (g 0*g 1)
    (block2_magic (A 0) (A 1) (g 0) (g 1) (h 0).1 (h 1).1 (h 0).2 (h 1).2)
  refine ⟨B,by rw [Fin.prod_univ_two]; exact hB,?_⟩
  let label (x : Fin (3^2) × Fin (3^2)) : Fin 2 → Fin 3 × Fin 3 :=
    fun i => Fin.cases ((L2 (e.symm x.1)).1,(e.symm x.2).1)
      (fun _ => ((L2 (e.symm x.1)).2,(e.symm x.2).2)) i
  refine ⟨label,?_,?_⟩
  · intro x y he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    change ((L2 (e.symm x.1)).1,(e.symm x.2).1) = ((L2 (e.symm y.1)).1,(e.symm y.2).1) at h0
    change ((L2 (e.symm x.1)).2,(e.symm x.2).2) = ((L2 (e.symm y.1)).2,(e.symm y.2).2) at h1
    have ha := congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) h0
    have hb := congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) h1
    have hc := congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) h0
    have hd := congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) h1
    apply Prod.ext
    · apply e.symm.injective
      apply L2.injective
      exact Prod.ext ha hb
    · apply e.symm.injective
      exact Prod.ext hc hd
  · intro x
    rw [Fin.prod_univ_two]
    change (A 0 (L2 (e.symm x.1)).1 (e.symm x.2).1 * A 1 (L2 (e.symm x.1)).2 (e.symm x.2).2)^2 = _
    rw [mul_pow]
    rfl

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset
open scoped BigOperators

theorem indexed_three (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ) (g : Fin 3 → ℤ)
    (h : ∀ i, g i≠0 ∧ A i*(A i)ᵀ=g i • 1) : IndexedMagic 3 A g := by
  let e : Fin 3 × Fin 3 × Fin 3 ≃ Fin (3^3) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let M := reindexRows L3 (productMatrix (A 0) (productMatrix (A 1) (A 2)))
  let B : Matrix (Fin (3^3)) (Fin (3^3)) ℤ := fun i j => M (e.symm i) (e.symm j)
  have he (v : Fin 3 × Fin 3 × Fin 3) : e (Fin.rev v.1,Fin.rev v.2.1,Fin.rev v.2.2)=Fin.rev (e v) := by
    change finProdFinEquiv (Fin.rev v.1,finProdFinEquiv (Fin.rev v.2.1,Fin.rev v.2.2)) =
      Fin.rev (finProdFinEquiv (v.1,finProdFinEquiv v.2))
    rw [prod_rev,prod_rev]
  have hB := magic_transport e (fun v => (Fin.rev v.1,Fin.rev v.2.1,Fin.rev v.2.2)) Fin.rev he M
    (g 0*(g 1*g 2)) (block3_magic (A 0) (A 1) (A 2) (g 0) (g 1) (g 2)
      (h 0).1 (h 1).1 (h 2).1 (h 0).2 (h 1).2 (h 2).2)
  refine ⟨B,by rw [Fin.prod_univ_three,mul_assoc]; exact hB,?_⟩
  let label (x : Fin (3^3) × Fin (3^3)) : Fin 3 → Fin 3 × Fin 3 :=
    fun i => Fin.cases ((L3 (e.symm x.1)).1,(e.symm x.2).1)
      (Fin.cases ((L3 (e.symm x.1)).2.1,(e.symm x.2).2.1)
        (fun _ => ((L3 (e.symm x.1)).2.2,(e.symm x.2).2.2))) i
  refine ⟨label,?_,?_⟩
  · intro x y heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have a0 := congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) h0
    have a1 := congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) h1
    have a2 := congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) h2
    have b0 := congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) h0
    have b1 := congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) h1
    have b2 := congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) h2
    apply Prod.ext
    · apply e.symm.injective
      apply L3.injective
      exact Prod.ext a0 (Prod.ext a1 a2)
    · apply e.symm.injective
      exact Prod.ext b0 (Prod.ext b1 b2)
  · intro x
    rw [Fin.prod_univ_three]
    change (A 0 (L3 (e.symm x.1)).1 (e.symm x.2).1 *
      (A 1 (L3 (e.symm x.1)).2.1 (e.symm x.2).2.1 * A 2 (L3 (e.symm x.1)).2.2 (e.symm x.2).2.2))^2 = _
    rw [mul_pow,mul_pow,mul_assoc]
    rfl

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset
open scoped BigOperators

theorem indexed_combine (k l : ℕ) (A : Fin (k+l) → Matrix (Fin 3) (Fin 3) ℤ) (g : Fin (k+l) → ℤ)
    (hk : IndexedMagic k (A ∘ Fin.castAdd l) (g ∘ Fin.castAdd l))
    (hl : IndexedMagic l (A ∘ Fin.natAdd k) (g ∘ Fin.natAdd k)) :
    IndexedMagic (k+l) A g := by
  obtain ⟨M,hM,labelM,hMi,hMe⟩ := hk
  obtain ⟨N,hN,labelN,hNi,hNe⟩ := hl
  let e : Fin (3^k) × Fin (3^l) ≃ Fin (3^(k+l)) :=
    finProdFinEquiv.trans (finCongr (pow_add 3 k l).symm)
  let B : Matrix (Fin (3^(k+l))) (Fin (3^(k+l))) ℤ :=
    fun i j => productMatrix M N (e.symm i) (e.symm j)
  have he (v : Fin (3^k) × Fin (3^l)) : e (Fin.rev v.1,Fin.rev v.2)=Fin.rev (e v) := by
    dsimp [e]
    rw [← prod_rev]
    apply Fin.ext
    simp [Fin.rev, pow_add]
  have hB := magic_transport e (fun v => (Fin.rev v.1,Fin.rev v.2)) Fin.rev he
    (productMatrix M N) _ (product_magic Fin.rev Fin.rev M N _ _ hM hN)
  refine ⟨B,by rw [Fin.prod_univ_add]; exact hB,?_⟩
  let label (x : Fin (3^(k+l)) × Fin (3^(k+l))) : Fin (k+l) → Fin 3 × Fin 3 :=
    Fin.addCases (labelM ((e.symm x.1).1,(e.symm x.2).1))
      (labelN ((e.symm x.1).2,(e.symm x.2).2))
  refine ⟨label,?_,?_⟩
  · intro x y h
    have h1 : labelM ((e.symm x.1).1,(e.symm x.2).1) =
        labelM ((e.symm y.1).1,(e.symm y.2).1) := by
      funext i
      have hh := congrFun h (Fin.castAdd l i)
      simpa [label] using hh
    have h2 : labelN ((e.symm x.1).2,(e.symm x.2).2) =
        labelN ((e.symm y.1).2,(e.symm y.2).2) := by
      funext i
      have hh := congrFun h (Fin.natAdd k i)
      simpa [label] using hh
    have h1' := hMi h1
    have h2' := hNi h2
    have a1 := congrArg Prod.fst h1'
    have a2 := congrArg Prod.fst h2'
    have b1 := congrArg Prod.snd h1'
    have b2 := congrArg Prod.snd h2'
    apply Prod.ext
    · apply e.symm.injective
      exact Prod.ext a1 a2
    · apply e.symm.injective
      exact Prod.ext b1 b2
  · intro x
    rw [Fin.prod_univ_add]
    change (M (e.symm x.1).1 (e.symm x.2).1 * N (e.symm x.1).2 (e.symm x.2).2)^2 = _
    rw [mul_pow,hMe ((e.symm x.1).1,(e.symm x.2).1),hNe ((e.symm x.1).2,(e.symm x.2).2)]
    simp [label]

end EulerMagic

namespace EulerMagic

open Matrix Equiv Finset

theorem indexed_all (k : ℕ) (hk : 2≤k) (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (g : Fin k → ℤ)
    (h : ∀ i, g i≠0 ∧ A i*(A i)ᵀ=g i • 1) : IndexedMagic k A g := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h2 : k=2
    · subst k
      exact indexed_two A g h
    · by_cases h3 : k=3
      · subst k
        exact indexed_three A g h
      · have he : k=2+(k-2) := by omega
        obtain ⟨m,rfl⟩ : ∃ m, k=2+m := ⟨k-2,he⟩
        apply indexed_combine 2 m A g
        · exact indexed_two _ _ (fun i => h (Fin.castAdd m i))
        · exact ih m (by omega) (by omega) _ _ (fun i => h (Fin.natAdd 2 i))

end EulerMagic
