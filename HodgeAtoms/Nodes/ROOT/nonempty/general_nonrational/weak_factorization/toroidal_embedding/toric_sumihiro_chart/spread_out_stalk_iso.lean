module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.ResidueFieldOpenImmersion

/-!
# Spreading out an isomorphism of local rings
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If the morphism from the spectrum of a local ring of `Y` given by an isomorphism with a local ring
of `X` factors through a morphism from an open neighbourhood in `Y`, then this morphism is an
isomorphism on the local rings. -/
private theorem isIso_stalkMap_of_specMap_comp_eq {X Y : Scheme} {U : Y.Opens} (f : U.toScheme ⟶ X)
    (z : U.toScheme) (e : X.presheaf.stalk (f z) ≅ Y.presheaf.stalk (U.ι z))
    (h : Spec.map e.hom ≫ X.fromSpecStalk (f z) =
      Spec.map (inv (U.ι.stalkMap z)) ≫ U.toScheme.fromSpecStalk z ≫ f) :
    IsIso (f.stalkMap z) := by
  have h1 : e.hom = f.stalkMap z ≫ inv (U.ι.stalkMap z) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (f z)), Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact h
  have h2 : f.stalkMap z = e.hom ≫ U.ι.stalkMap z := by
    rw [h1, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [h2]
  infer_instance

/-- Let `X` and `Y` be locally of finite type over a locally noetherian scheme `S`, with `Y`
integral. An isomorphism over `S` of the local rings of `X` at `x` and of `Y` at `y` extends to an
open immersion to `X` of an open neighbourhood of `y`. -/
theorem exists_isOpenImmersion_of_stalk_iso {S X Y : Scheme} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsLocallyNoetherian S] [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] [IsIntegral Y]
    (x : X) (y : Y) (e : X.presheaf.stalk x ≅ Y.presheaf.stalk y)
    (he : Spec.map e.hom ≫ X.fromSpecStalk x ≫ sX = Y.fromSpecStalk y ≫ sY) :
    ∃ (U : Y.Opens) (hy : y ∈ U) (f : U.toScheme ⟶ X), IsOpenImmersion f ∧
      f ⟨y, hy⟩ = x ∧ Spec.map e.hom ≫ X.fromSpecStalk x = U.fromSpecStalkOfMem y hy ≫ f := by
  obtain ⟨U, hy, f, hf, hfS⟩ := spread_out_of_isGermInjective' sY sX
    (Spec.map e.hom ≫ X.fromSpecStalk x) (by rw [Category.assoc]; exact he)
  have hY : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have hfx : f ⟨y, hy⟩ = x := by
    have h1 : U.fromSpecStalkOfMem y hy (IsLocalRing.closedPoint (Y.presheaf.stalk y)) =
        ⟨y, hy⟩ := by
      apply U.ι.isOpenEmbedding.injective
      have h2 := congrArg (fun k : Spec (Y.presheaf.stalk y) ⟶ Y =>
        k (IsLocalRing.closedPoint (Y.presheaf.stalk y))) (U.fromSpecStalkOfMem_ι y hy)
      exact h2.trans Scheme.fromSpecStalk_closedPoint
    have h3 := congrArg (fun k : Spec (Y.presheaf.stalk y) ⟶ X =>
      k (IsLocalRing.closedPoint (Y.presheaf.stalk y))) hf
    have h4 : Spec.map e.hom (IsLocalRing.closedPoint (Y.presheaf.stalk y)) =
        IsLocalRing.closedPoint (X.presheaf.stalk x) := by
      have h5 : IsLocalHom e.hom.hom := inferInstance
      exact IsLocalRing.comap_closedPoint e.hom.hom
    have h6 : X.fromSpecStalk x (Spec.map e.hom (IsLocalRing.closedPoint (Y.presheaf.stalk y))) =
        f (U.fromSpecStalkOfMem y hy (IsLocalRing.closedPoint (Y.presheaf.stalk y))) := h3
    rw [h1, h4, Scheme.fromSpecStalk_closedPoint] at h6
    exact h6.symm
  have hfS' : LocallyOfFiniteType (f ≫ sX) := by rw [hfS]; infer_instance
  have hfft : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sX
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have hffp : LocallyOfFinitePresentation f := inferInstance
  have hiso : IsIso (f.stalkMap ⟨y, hy⟩) := by
    subst hfx
    exact isIso_stalkMap_of_specMap_comp_eq f ⟨y, hy⟩ e (hf.trans (Category.assoc _ _ _))
  obtain ⟨W, hyW, hW⟩ :=
    Stacks.AlgebraicGeometry.exists_isOpenImmersion_of_isIso_stalkMap f ⟨y, hy⟩ hiso
  let V : Y.Opens := U.ι ''ᵁ W
  have hyV : y ∈ V := ⟨⟨y, hy⟩, hyW, rfl⟩
  have hrange : Set.range V.ι ⊆ Set.range (W.ι ≫ U.ι) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  let l : V.toScheme ⟶ W.toScheme := IsOpenImmersion.lift (W.ι ≫ U.ι) V.ι hrange
  have hl : l ≫ W.ι ≫ U.ι = V.ι := IsOpenImmersion.lift_fac _ _ _
  have hlo : IsOpenImmersion l := by
    have h1 : IsOpenImmersion (l ≫ W.ι ≫ U.ι) := by rw [hl]; infer_instance
    exact IsOpenImmersion.of_comp l (W.ι ≫ U.ι)
  refine ⟨V, hyV, l ≫ W.ι ≫ f, inferInstance, ?_, ?_⟩
  · have h3 : (l ≫ W.ι) ⟨y, hyV⟩ = ⟨y, hy⟩ := U.ι.isOpenEmbedding.injective
      (congrArg (fun k : V.toScheme ⟶ Y => k ⟨y, hyV⟩) hl)
    exact (congrArg f h3).trans hfx
  have h2 : V.fromSpecStalkOfMem y hyV ≫ l ≫ W.ι = U.fromSpecStalkOfMem y hy := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hl, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  rw [hf, ← h2, Category.assoc, Category.assoc]

end HodgeAtoms
