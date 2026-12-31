module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ghost_pair
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms.Stack

/-- Four errors undetected by the incoming arrow and the tested
boundary have zero composite for a cone of amplitude [-1,0]. -/
theorem bigJFixed_projector_nilpotent {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V S K : DerivedCategory C} {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (r : U ⟶ K)
    (hs : S.IsGE (-1)) (ht : S.IsLE 0)
    (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor C i).map r))
    (f g u v : S ⟶ S)
    (hf : b ≫ f = 0 ∧ f ≫ j ≫ r⟦(1 : ℤ)⟧' = 0)
    (hg : b ≫ g = 0 ∧ g ≫ j ≫ r⟦(1 : ℤ)⟧' = 0)
    (hu : b ≫ u = 0 ∧ u ≫ j ≫ r⟦(1 : ℤ)⟧' = 0)
    (hv : b ≫ v = 0 ∧ v ≫ j ≫ r⟦(1 : ℤ)⟧' = 0) : f ≫ g ≫ u ≫ v = 0 := by
  have pair (x y : S ⟶ S) (hx : x ≫ j ≫ r⟦(1 : ℤ)⟧' = 0) (hy : b ≫ y = 0)
      (i : ℤ) : (homologyFunctor C i).map (x ≫ y) = 0 := by
    by_cases hi : i < -1
    · exact (isZero_of_isGE S (-1) i hi).eq_of_src _ _
    let F := homologyFunctor C i
    have h : IsIso (F.map (r⟦(1 : ℤ)⟧')) :=
      (NatIso.isIso_map_iff ((homologyFunctor C 0).shiftIso 1 i (1 + i) rfl) r).mpr
        (hr _ (by omega))
    have hz : F.map (x ≫ j) = 0 := by
      apply (cancel_mono (F.map (r⟦(1 : ℤ)⟧'))).mp
      rw [← Functor.map_comp, Category.assoc, hx, Functor.map_zero, zero_comp]
    obtain ⟨t, hy'⟩ := Triangle.yoneda_exact₃ _ full y hy
    change y = j ≫ t at hy'
    change F.map (x ≫ y) = 0
    rw [hy', ← Category.assoc, Functor.map_comp, hz, zero_comp]
  rw [← Category.assoc f g]
  exact bigJFixed_ghost_pair hs ht _ _ (pair f g hf.2 hg.1) (pair u v hu.2 hv.1)

end HodgeAtoms.Stack
