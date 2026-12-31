module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_triangle_projector
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms.Stack

 /-- Projectors agreeing after the two tests on a cone induce isomorphic
summands, even when the second test detects only homology. -/
theorem bigJFixed_projector_bridge {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V S X Y K : DerivedCategory C} {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (P : Retract X S) (Q : Retract Y S)
    (hb : b ≫ P.r ≫ P.i = b ≫ Q.r ≫ Q.i) (r : U ⟶ K)
    (hj : P.r ≫ P.i ≫ j ≫ r⟦(1 : ℤ)⟧' = Q.r ≫ Q.i ≫ j ≫ r⟦(1 : ℤ)⟧')
    (hs : S.IsGE (-1)) (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor C i).map r)) :
    IsIso (P.i ≫ Q.r) := by
  apply (DerivedCategory.isIso_iff C _).mpr
  intro i
  let F := homologyFunctor C i
  have aux {Z W : DerivedCategory C} (L : Retract Z S) (M : Retract W S)
      (h : b ≫ L.r ≫ L.i = b ≫ M.r ≫ M.i)
      (k : L.r ≫ L.i ≫ j ≫ r⟦(1 : ℤ)⟧' = M.r ≫ M.i ≫ j ≫ r⟦(1 : ℤ)⟧') :
      F.map (L.i ≫ M.r) ≫ F.map (M.i ≫ L.r) = 𝟙 _ := by
    let e := L.r ≫ L.i - M.r ≫ M.i
    have he : b ≫ e = 0 := by
      unfold e
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc b M.r,
        Category.assoc, Category.assoc b M.r, h, sub_self]
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₃ _ full e he
    change e = j ≫ t at ht
    have hz : F.map (e ≫ j) = 0 := by
      by_cases hi : i < -1
      · exact (isZero_of_isGE S (-1) i hi).eq_of_src _ _
      have hu : IsIso (F.map (r⟦(1 : ℤ)⟧')) :=
        (NatIso.isIso_map_iff ((homologyFunctor C 0).shiftIso 1 i (1 + i) rfl) r).mpr
          (hr _ (by omega))
      apply (cancel_mono (F.map (r⟦(1 : ℤ)⟧'))).mp
      rw [← Functor.map_comp, Category.assoc, show e ≫ j ≫ _ = 0 by
        unfold e
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc M.r, k, sub_self],
        Functor.map_zero, zero_comp]
    have hee : F.map (L.i ≫ e ≫ e ≫ L.r) = 0 := by
      rw [show e ≫ L.r = j ≫ t ≫ L.r by rw [← Category.assoc, ← ht],
        ← Category.assoc e, Functor.map_comp, Functor.map_comp, hz, zero_comp, comp_zero]
    have eq : L.i ≫ e ≫ e ≫ L.r = 𝟙 Z - (L.i ≫ M.r) ≫ M.i ≫ L.r := by
      unfold e
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, L.retract,
        L.retract_assoc, M.retract_assoc, Category.comp_id, sub_self, sub_zero]
    rw [eq, F.map_sub, F.map_id, sub_eq_zero, F.map_comp] at hee
    exact hee.symm
  exact ⟨F.map (Q.i ≫ P.r), aux P Q hb hj, aux Q P hb.symm hj.symm⟩

end HodgeAtoms.Stack
