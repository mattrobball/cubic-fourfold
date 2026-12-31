module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Affine charts of the normal cone

For a closed immersion `i : U ↪ P` and an affine open `O` of `P`, the part of the normal cone of
`i` over `i ⁻¹ O` is the spectrum of the associated graded ring of the ideal of `i` on `O`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

/-- **Affine charts of the normal cone.** Let `i : U ↪ P` be a closed immersion, `O` an affine
open of `P` and `σ : Γ(U, i ⁻¹ O) → gr` a ring map to the associated graded ring of the ideal of
`i` on `O` extending the structure map of `Γ(P, O)`. Then the glued graded chart over `O` lifts
to the normal cone of `i`, and the lift exhibits `Spec gr` as the part of the cone over
`i ⁻¹ O`. -/
theorem exists_normalCone_chart {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (O : P.affineOpens) (hV : IsAffineOpen (i ⁻¹ᵁ O.1))
    (σ : Γ(U, i ⁻¹ᵁ O.1) →+* (i.ker.ideal O).AssociatedGraded)
    (hσ : σ.comp (i.app O.1).hom = algebraMap Γ(P, O.1) (i.ker.ideal O).AssociatedGraded) :
    ∃ κ : Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded) ⟶ i.normalCone,
      κ ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
          pullback.fst (GradedChart i).toBase i = (GradedChart i).cover.f O ∧
        IsPullback κ (Spec.map (CommRingCat.ofHom σ)) i.normalConeToBase hV.fromSpec := by
  set c : i.normalCone ⟶ (GradedChart i).glued :=
    (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫ pullback.fst (GradedChart i).toBase i
    with hc
  have hcone : IsPullback c i.normalConeToBase (GradedChart i).toBase i := by
    have w : (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
        pullback.snd (GradedChart i).toBase i = i.normalConeToBase :=
      Over.w (HodgeAtoms.normalConeAmbientGluingIso i).hom
    let e : i.normalCone ≅ pullback (GradedChart i).toBase i :=
      (Over.forget _).mapIso (HodgeAtoms.normalConeAmbientGluingIso i)
    refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl w
    rw [hc, Category.assoc, pullback.condition, ← Category.assoc, w]
  set a : CommRingCat.of Γ(P, O.1) ⟶ CommRingCat.of (i.ker.ideal O).AssociatedGraded :=
    CommRingCat.ofHom (algebraMap Γ(P, O.1) (i.ker.ideal O).AssociatedGraded) with ha
  have hcover : IsPullback ((GradedChart i).cover.f O) (Spec.map a) (GradedChart i).toBase
      O.2.fromSpec := by
    have h := (Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
      (gradedStructureMap_coequifibered i.ker) (O : P.AffineZariskiSite)).flip
    refine h.of_iso (Iso.refl _) (Iso.refl _) O.2.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) O.2.isoSpec.inv_hom_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans O.2.isoSpec_hom_fromSpec.symm
  set m : CommRingCat.of Γ(P, O.1) ⟶ CommRingCat.of Γ(U, i ⁻¹ᵁ O.1) := i.app O.1 with hm
  have hms : m ≫ CommRingCat.ofHom σ = a := by
    apply CommRingCat.hom_ext
    exact hσ
  haveI : IsClosedImmersion (Spec.map m) :=
    IsClosedImmersion.spec_of_surjective m (i.app_surjective O.1 O.2)
  have hmfrom : Spec.map m ≫ O.2.fromSpec = hV.fromSpec ≫ i := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec i O.2 hV le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at h
  have hid : IsPullback (𝟙 (Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded)))
      (Spec.map (CommRingCat.ofHom σ)) (Spec.map a) (Spec.map m) := by
    refine IsPullback.of_horiz_isIso_mono ⟨?_⟩
    rw [Category.id_comp, ← Spec.map_comp, hms]
  have hbig := hid.paste_horiz hcover
  rw [hmfrom] at hbig
  replace hbig : IsPullback ((GradedChart i).cover.f O) (Spec.map (CommRingCat.ofHom σ))
      (GradedChart i).toBase (hV.fromSpec ≫ i) := by
    exact Eq.mp (congrArg (fun z => IsPullback z (Spec.map (CommRingCat.ofHom σ))
      (GradedChart i).toBase (hV.fromSpec ≫ i))
      (Category.id_comp ((GradedChart i).cover.f O))) hbig
  have hw : (GradedChart i).cover.f O ≫ (GradedChart i).toBase =
      (Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec) ≫ i := by
    exact hbig.w.trans (Category.assoc _ _ _).symm
  set κ := hcone.lift ((GradedChart i).cover.f O) (Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec)
    hw with hκ
  have hκc : κ ≫ c = (GradedChart i).cover.f O := hcone.lift_fst _ _ _
  refine ⟨κ, hκc, ?_⟩
  refine IsPullback.of_right (h₁₂ := c) (h₂₂ := i) ?_ (hcone.lift_snd _ _ _) hcone
  exact hκc.symm ▸ hbig

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
