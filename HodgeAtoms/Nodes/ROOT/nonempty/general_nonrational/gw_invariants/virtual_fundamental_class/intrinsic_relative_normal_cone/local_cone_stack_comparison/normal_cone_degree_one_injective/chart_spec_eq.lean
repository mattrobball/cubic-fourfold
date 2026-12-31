module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal_public.gradedStructureMap_coequifibered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.associated_graded_degree_one_ext
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Chart maps are determined by their base and degree-one pullbacks. -/
@[blueprint "chart_spec_eq"]
theorem chartSpecEq
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] {X : Scheme.{u}} (W : P.affineOpens)
    (χ₁ χ₂ : X ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
    (hBase : (χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫ W.1.ι =
      (χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫ W.1.ι)
    (hDeg1 : ∀ x : ↥(i.ker.ideal W ^ 1),
      (χ₁.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) =
      (χ₂.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))) :
    χ₁ = χ₂ := by
  have hβ : χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).natTrans.app W =
      χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).natTrans.app W :=
    (cancel_mono W.1.ι).mp hBase
  have hs : (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).natTrans.app W =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W.1)
        (i.ker.ideal W).AssociatedGraded)) ≫ W.property.isoSpec.inv := by
    rfl
  have hDeg0 : ∀ x : ↥(i.ker.ideal W ^ 0),
      (((Scheme.ΓSpecIso _).inv ≫ χ₁.appTop).hom
          (Ideal.AssociatedGraded.mk _ 0 x)) =
        (((Scheme.ΓSpecIso _).inv ≫ χ₂.appTop).hom
          (Ideal.AssociatedGraded.mk _ 0 x)) := by
    intro x
    rw [Ideal.AssociatedGraded.mk_zero]
    have hcancel : W.property.isoSpec.inv.appTop
        (W.property.isoSpec.hom.appTop
          ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))) =
        (Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      simp
    have hSpec : (Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W.1)
          (i.ker.ideal W).AssociatedGraded))).appTop
          ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1))) =
        (Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv
          (algebraMap Γ(P, W.1) (i.ker.ideal W).AssociatedGraded (x : Γ(P, W.1))) := by
      have hn := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (R := Γ(P, W.1))
          (S := CommRingCat.of (i.ker.ideal W).AssociatedGraded)
          (CommRingCat.ofHom (algebraMap Γ(P, W.1) (i.ker.ideal W).AssociatedGraded)))
        ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply] at hn
      have h3 := congrArg (fun y => (Scheme.ΓSpecIso
        (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv y) hn
      rw [Iso.hom_inv_id_apply] at h3
      exact h3
    have key : ∀ χ : X ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded),
        χ.appTop ((Scheme.ΓSpecIso _).inv (algebraMap Γ(P, W.1)
          (i.ker.ideal W).AssociatedGraded (x : Γ(P, W.1)))) =
        (χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).natTrans.app W).appTop
          (W.property.isoSpec.hom.appTop
            ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))) := by
      intro χ
      have e2 : (χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).natTrans.app W).appTop
            (W.property.isoSpec.hom.appTop
              ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))) =
          χ.appTop ((Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W.1)
            (i.ker.ideal W).AssociatedGraded))).appTop
            ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))) := by
        rw [hs]
        show χ.appTop ((Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W.1)
              (i.ker.ideal W).AssociatedGraded))).appTop
            (W.property.isoSpec.inv.appTop (W.property.isoSpec.hom.appTop
              ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))))) = _
        rw [hcancel]
      rw [e2, hSpec]
    calc ((Scheme.ΓSpecIso _).inv ≫ χ₁.appTop).hom
            (algebraMap Γ(P, W.1) (i.ker.ideal W).AssociatedGraded (x : Γ(P, W.1)))
        = χ₁.appTop ((Scheme.ΓSpecIso _).inv (algebraMap Γ(P, W.1)
            (i.ker.ideal W).AssociatedGraded (x : Γ(P, W.1)))) := rfl
      _ = (χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).natTrans.app W).appTop
            (W.property.isoSpec.hom.appTop
              ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))) := key χ₁
      _ = (χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).natTrans.app W).appTop
            (W.property.isoSpec.hom.appTop
              ((Scheme.ΓSpecIso Γ(P, W.1)).inv (x : Γ(P, W.1)))) := by rw [hβ]
      _ = χ₂.appTop ((Scheme.ΓSpecIso _).inv (algebraMap Γ(P, W.1)
            (i.ker.ideal W).AssociatedGraded (x : Γ(P, W.1)))) := (key χ₂).symm
      _ = ((Scheme.ΓSpecIso _).inv ≫ χ₂.appTop).hom
            (algebraMap Γ(P, W.1) (i.ker.ideal W).AssociatedGraded
              (x : Γ(P, W.1))) := rfl
  have hDeg1' : ∀ x : ↥(i.ker.ideal W ^ 1),
      (((Scheme.ΓSpecIso _).inv ≫ χ₁.appTop).hom
          (Ideal.AssociatedGraded.mk _ 1 x)) =
        (((Scheme.ΓSpecIso _).inv ≫ χ₂.appTop).hom
          (Ideal.AssociatedGraded.mk _ 1 x)) := by
    intro x
    exact hDeg1 x
  have hφ := HodgeAtoms.Stack.associatedGradedDegreeOneExt (i.ker.ideal W) hDeg0 hDeg1'
  exact AlgebraicGeometry.ext_to_Spec (CommRingCat.hom_ext hφ)

end HodgeAtoms.Stack
