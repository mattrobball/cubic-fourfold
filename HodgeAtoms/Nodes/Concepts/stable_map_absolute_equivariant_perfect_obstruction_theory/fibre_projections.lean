module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms

/-- Changing both projections of a fibre without changing their cohomology
preserves the fibre triangle when its first map is monic on cohomology. -/
theorem stableMapFibreProjections {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K E L B : DerivedCategory A} (i : K ⟶ E) (u : K ⟶ L) (φ : E ⟶ B) (r : L ⟶ B)
    (δ : B ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (biprod.lift i u) (biprod.desc φ (-r)) δ ∈ distTriang _)
    (hm : ∀ n, Mono ((DerivedCategory.homologyFunctor A n).map (biprod.lift i u)))
    (i' : K ⟶ E) (u' : K ⟶ L) (hs : i' ≫ φ = u' ≫ r)
    (hi : ∀ n, (DerivedCategory.homologyFunctor A n).map i' =
      (DerivedCategory.homologyFunctor A n).map i)
    (hu : ∀ n, (DerivedCategory.homologyFunctor A n).map u' =
      (DerivedCategory.homologyFunctor A n).map u) :
    ∃ δ' : B ⟶ K⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift i' u') (biprod.desc φ (-r)) δ' ∈ distTriang _ := by
  have hz : biprod.lift i' u' ≫ biprod.desc φ (-r) = 0 := by
    rw [biprod.lift_desc, Preadditive.comp_neg, hs, add_neg_cancel]
  obtain ⟨t, he⟩ := Triangle.coyoneda_exact₂ _ ht (biprod.lift i' u') hz
  change biprod.lift i' u' = t ≫ biprod.lift i u at he
  have htiso : IsIso t := by
    apply (DerivedCategory.isIso_iff A t).mpr
    intro n
    let H := DerivedCategory.homologyFunctor A n
    have hm' : Mono (H.map (biprod.lift i u)) := hm n
    have hid : H.map t = 𝟙 _ := by
      rw [← cancel_mono (H.map (biprod.lift i u)), Category.id_comp, ← H.map_comp, ← he,
        biprod.lift_eq, biprod.lift_eq, H.map_add, H.map_add, H.map_comp, H.map_comp,
        H.map_comp, H.map_comp]
      rw [show H.map i' = H.map i from hi n, show H.map u' = H.map u from hu n]
    change IsIso (H.map t)
    rw [hid]
    infer_instance
  refine ⟨δ ≫ (inv t)⟦(1 : ℤ)⟧', isomorphic_distinguished _ ht _ ?_⟩
  refine Triangle.isoMk _ _ (asIso t) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simpa using he
  · simp
  · simp

end HodgeAtoms
