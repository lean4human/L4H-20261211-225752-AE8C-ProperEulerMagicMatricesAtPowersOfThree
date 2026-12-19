-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import IndexedMagic
import D5.S3.Arith.Mehat.OrthogonalityProducts

open EulerMagic
open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  obtain ⟨A,g,hg,hinj⟩ :=
    D5.S3.Arith.Mehat.OrthogonalityProducts.problem92 k (by omega)
  obtain ⟨M,hM,label,hlabel,hentry⟩ := indexed_all k hk A g hg
  refine ⟨M,∏ i,g i,Finset.prod_ne_zero_iff.mpr (fun i _ => (hg i).1),hM.1,hM.2.1,hM.2.2,?_⟩
  intro x y h
  apply hlabel
  apply hinj
  simpa only [hentry] using h
