module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.universal_curve_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cartesian_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection_base_change

/-! # The tautological curve presents stable maps with a point of their curve -/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "ℂS" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Fam" n => (Over.forget ℂS).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)

private theorem families_isGroupoid (n : ℕ) (U : LocallyDiscrete (Over ℂS)ᵒᵖ) :
    IsGroupoid ((Fam n).obj U) := by
  change IsGroupoid (ObjectProperty.FullSubcategory
    (fun X : Core (MarkedCurveFamily U.as.unop.left n) => X.of.GenusZero))
  exact isGroupoid_of_reflects_iso (ObjectProperty.ι _)

/-- The total space functor on an arrow over the identity. -/
private theorem sliceFamiliesTotal_vertical (n : ℕ) (B : Over ℂS)
    {x y : (Fam n).obj ⟨op B⟩} (φ : x ⟶ y) :
    (sliceFamiliesTotal ℂS n).map ((Pseudofunctor.CoGrothendieck.ι (Fam n) B).map φ) =
      φ.hom.iso.hom.1.left.hom := by
  have h : (sliceFamiliesTotal ℂS n).map ((Pseudofunctor.CoGrothendieck.ι (Fam n) B).map φ) =
      φ.hom.iso.hom.1.left.hom ≫
        (sliceFamiliesTotal ℂS n).map (𝟙 (⟨B, y⟩ : (Fam n).CoGrothendieck)) :=
    Category.assoc _ _ _
  exact h.trans ((congrArg (_ ≫ ·) ((sliceFamiliesTotal ℂS n).map_id _)).trans (Category.comp_id _))

/-- A section carried along an isomorphism of families over the identity. -/
private theorem section_of_vertical (n : ℕ) (B : Over ℂS) {x y : (Fam n).obj ⟨op B⟩} (φ : x ≅ y)
    (s m : yoneda.obj B.left ⟶ x.obj.of.space.left.obj)
    (s' : yoneda.obj B.left ⟶ y.obj.of.space.left.obj)
    (h : s ≫ (sliceFamiliesTotal ℂS n).map
        ((Pseudofunctor.CoGrothendieck.ι (Fam n) B).map φ.hom) =
      yoneda.map ((sliceFamiliesBase ℂS n).map
        ((Pseudofunctor.CoGrothendieck.ι (Fam n) B).map φ.hom)) ≫ s')
    (hm : s' ≫ φ.inv.hom.iso.hom.1.left.hom = m) : s = m := by
  have h' : s ≫ φ.hom.hom.iso.hom.1.left.hom = s' :=
    (congrArg (s ≫ ·) (sliceFamiliesTotal_vertical n B φ.hom)).symm.trans
      (h.trans ((congrArg (· ≫ s') (yoneda.map_id _)).trans (Category.id_comp _)))
  have hi : φ.hom.hom.iso.hom.1.left.hom ≫ φ.inv.hom.iso.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom.iso.hom.1.left.hom) φ.hom_inv_id
  rw [← hm, ← h', Category.assoc, hi, Category.comp_id]

/-- The tautological curve presents the stable maps with a section of their curve, and the
universal sections give the markings. -/
theorem exists_tautologicalCurve_sectionFamily (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let q := Pseudofunctor.CoGrothendieck.map (degreeForgetfulMorphism Y n β)
    ∃ F : SectionFamily (Pseudofunctor.CoGrothendieck.map (tautologicalCurve Y n β).2)
        (q ⋙ sliceFamiliesBase (Spec (.of ℂ)) n) (q ⋙ sliceFamiliesTotal (Spec (.of ℂ)) n)
        (Functor.whiskerLeft q (sliceFamiliesTotalBase (Spec (.of ℂ)) n)),
      ∀ i, ∃ κ : Pseudofunctor.CoGrothendieck.map (universalSections Y n β i) ⋙
          Pseudofunctor.CoGrothendieck.map (tautologicalCurve Y n β).2 ⟶ 𝟭 _,
        (∀ z, (κ.app z).base = 𝟙 z.base) ∧
        ∀ z, F.sec ((Pseudofunctor.CoGrothendieck.map (universalSections Y n β i)).obj z) ≫
            (q ⋙ sliceFamiliesTotal (Spec (.of ℂ)) n).map (κ.app z) =
          yoneda.map ((q ⋙ sliceFamiliesBase (Spec (.of ℂ)) n).map (κ.app z)) ≫
            (familiesTotalMarking n i).app ((coGrothendieckPrecomp (Over.forget (Spec (.of ℂ)))
              (markedCurveFamilies.{0} n)).obj (q.obj z)) := by
  let α := degreeForgetfulMorphism Y n β
  let ρ := sliceUniversalProjection ℂS n
  have hg := families_isGroupoid n
  obtain ⟨γ, hγ, inj, full, ess⟩ := coGrothendieck_twoFiberProduct_withCell.{1, 0, 0, 1} α ρ
  obtain ⟨F₀, hF₀⟩ := exists_universalCurve_sectionFamily ℂS n
  obtain ⟨F, hF⟩ := F₀.exists_pullback (Pseudofunctor.CoGrothendieck.map α)
    (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd α ρ)) γ inj full ess
    (exists_coGrothendieck_map_lift α)
  refine ⟨F, fun i => ?_⟩
  have hid : Pseudofunctor.CoGrothendieck.map (universalSections Y n β i) ⋙
      Pseudofunctor.CoGrothendieck.map (tautologicalCurve Y n β).2 = 𝟭 _ :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq _ _).symm.trans
      ((congrArg Pseudofunctor.CoGrothendieck.map (universalSections_comp_proj Y n β i)).trans
        (Pseudofunctor.CoGrothendieck.map_id_eq _))
  refine ⟨eqToHom hid, fun z => ?_, fun z => ?_⟩
  · rw [eqToHom_app]
    exact (coGrothendieck_eqToHom_base (Functor.congr_obj hid z)).trans (eqToHom_refl _ _)
  · let v := (Pseudofunctor.CoGrothendieck.map (universalSections Y n β i)).obj z
    have hm := congrArg yoneda.map (universalSections_extraSection_eq_marking Y n β i z.base z.fiber)
    rw [yoneda.map_preimage] at hm
    have h := hF v
    rw [hγ, hF₀] at h
    let x := (coGrothendieckPrecomp (Over.forget ℂS) (markedCurveFamilies.{0} n)).obj
      ((Pseudofunctor.CoGrothendieck.map α).obj
        ((Pseudofunctor.CoGrothendieck.map (tautologicalCurve Y n β).2).obj v))
    have key : F.sec v = (familiesTotalMarking n i).app x :=
      (section_of_vertical n z.base v.fiber.iso _ _ _ h hm).trans
        (familiesTotalMarking_app n i x).symm
    exact (congrArg (· ≫ _) key).trans ((familiesTotalMarking n i).naturality _).symm

end HodgeAtoms.Stack
