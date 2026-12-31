module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- On an affine ambient scheme a prescribed family of values on ideal
sections comes from a cone point exactly when it comes from the graded ring. -/
theorem regularSpecialization_gradedPoints {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z) (m : ↥((IT j) ^ 1) → Γ(T.left, ⊤)) :
    let sec := fun x : ↥((IT j) ^ 1) => j.ker.sectionMk (x : Γ(Q, ⊤))
      ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
        ((pow_one (IT j)).le x.property))
    (∃ c : T ⟶ Over.mk j.normalConeToBase, ∀ x,
      normalConeSectionValue j T c (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (sec x))) = m x) ↔
    ∃ ρ : (IT j).AssociatedGraded →+* Γ(T.left, ⊤),
      (∀ b : Γ(Q, ⊤), ρ (algebraMap _ _ b) = (T.hom ≫ j).appTop b) ∧
      ∀ x, ρ (Ideal.AssociatedGraded.mk _ 1 x) = m x := by
  intro sec
  let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered j.ker)
  let W : Q.AffineZariskiSite := ⟨⊤, isAffineOpen_top Q⟩
  let e := HodgeAtoms.normalConeAmbientGluingIso j
  have eval : ∀ (c : T ⟶ Over.mk j.normalConeToBase)
      (χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded)),
      c.left ≫ e.hom.left ≫ pullback.fst D.toBase j = χ ≫ D.cover.f W →
      ∀ x, normalConeSectionValue j T c (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (sec x))) =
        χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
    intro c χ hc x
    have h := (isNormalConeDegreeOneEmbedding_canonical j).chart_eval T c
      ⟨⊤, isAffineOpen_top Q⟩ χ hc x
    dsimp only at h
    rw [normalConeCanonicalDegreeOne_app, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [normalConeSectionValue_def, conePointSectionValue_eq]
    rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply] at h
    let v := relativeSpecSymmetricAlgebraPullbackHomEquiv j.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ Z).map j.normalConeToNormalSheafOver)
    let w := Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
      (j.pullbackSections j.ker.sheaf ⊤ (sec x))
    exact (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply T.hom v ⊤ w).symm.trans
      (h.trans (ConcreteCategory.congr_hom (T.left.presheaf.map_id (op ⊤)) _))
  have base
      (χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded)) (b : Γ(Q, ⊤)) :
      ((χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩) ≫
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase).appTop b =
        χ.appTop ((Scheme.ΓSpecIso _).inv
          (algebraMap Γ(Q, ⊤) (IT j).AssociatedGraded b)) := by
    let α : Γ(Q, ⊤) ⟶ CommRingCat.of (IT j).AssociatedGraded :=
      CommRingCat.ofHom (algebraMap Γ(Q, ⊤) (IT j).AssociatedGraded)
    have h1 : (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩ ≫
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase = Spec.map α ≫ Q.isoSpec.inv := by
      rw [← IsAffineOpen.fromSpec_top]
      exact Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase
        (gradedStructureMap_coequifibered j.ker) ⟨⊤, isAffineOpen_top Q⟩
    have h5 : (Spec.map α ≫ Q.isoSpec.inv).appTop = α ≫ (Scheme.ΓSpecIso _).inv := by
      rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop]
      exact (Scheme.ΓSpecIso_inv_naturality α).symm
    have h3 := (Category.assoc _ _ _).trans (congrArg (fun f => χ ≫ f) h1)
    refine (congrArg (fun f => f.appTop b) h3).trans ?_
    have h6 : (χ ≫ Spec.map α ≫ Q.isoSpec.inv).appTop =
        (α ≫ (Scheme.ΓSpecIso _).inv) ≫ χ.appTop := by
      rw [Scheme.Hom.comp_appTop, h5]
    exact ConcreteCategory.congr_hom h6 b

  constructor
  · rintro ⟨c, hc⟩
    have hiso : IsIso (D.cover.f W) := by
      have h : IsIso (⊤ : Q.Opens).ι := by
        rw [← Scheme.topIso_hom]
        infer_instance
      exact (Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
        (gradedStructureMap_coequifibered j.ker) ⟨⊤, isAffineOpen_top Q⟩).isIso_snd_of_isIso
    let χ := c.left ≫ e.hom.left ≫ pullback.fst D.toBase j ≫ inv (D.cover.f W)
    have hχ : c.left ≫ e.hom.left ≫ pullback.fst D.toBase j = χ ≫ D.cover.f W := by simp only [χ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hb : (χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩) ≫
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase = T.hom ≫ j := by
      have h1 : (HodgeAtoms.normalConeAmbientGluingIso j).hom.left ≫ pullback.snd _ j =
        j.normalConeToBase := Over.w (HodgeAtoms.normalConeAmbientGluingIso j).hom
      have h2 : c.left ≫ j.normalConeToBase = T.hom := Over.w c
      refine (congrArg (· ≫ _) hχ.symm).trans ?_
      have h3 : ((HodgeAtoms.normalConeAmbientGluingIso j).hom.left ≫ pullback.fst _ j) ≫
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered j.ker)).toBase = j.normalConeToBase ≫ j :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) h1)))
      exact (Category.assoc _ _ _).trans ((congrArg (c.left ≫ ·) h3).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) h2)))
    refine ⟨((Scheme.ΓSpecIso _).inv ≫ χ.appTop).hom, fun b => ?_, fun x => ?_⟩
    · refine (base χ b).symm.trans ?_
      exact congrArg (fun f => f.appTop b) hb
    · exact (eval c χ hχ x).symm.trans (hc x)
  · rintro ⟨ρ, hρ, hm⟩
    let χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded) :=
      T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)
    have hχρ : ∀ y, χ.appTop ((Scheme.ΓSpecIso _).inv y) = ρ y := by
      intro y
      have h : (Scheme.ΓSpecIso _).inv ≫ χ.appTop = CommRingCat.ofHom ρ := by
        rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
          Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
      exact ConcreteCategory.congr_hom h y
    have hχ : (χ ≫ D.cover.f W) ≫ D.toBase = T.hom ≫ j := by
      apply ext_of_isAffine
      ext b
      exact (base χ b).trans ((hχρ _).trans (hρ b))
    let c₀ : T ⟶ Over.mk (pullback.snd D.toBase j) :=
      Over.homMk (pullback.lift (χ ≫ D.cover.f W) T.hom hχ) (pullback.lift_snd _ _ _)
    have hc : (c₀ ≫ e.inv) ≫ e.hom = c₀ :=
      (Category.assoc _ _ _).trans ((congrArg (c₀ ≫ ·) e.inv_hom_id).trans (Category.comp_id _))
    have hc' : (c₀ ≫ e.inv).left ≫ e.hom.left ≫ pullback.fst D.toBase j = χ ≫ D.cover.f W :=
      (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f.left ≫ pullback.fst D.toBase j)
        hc).trans (pullback.lift_fst _ _ _))
    refine ⟨c₀ ≫ e.inv, fun x => ?_⟩
    exact (eval _ χ hc' x).trans ((hχρ _).trans (hm x))

end HodgeAtoms.Stack
