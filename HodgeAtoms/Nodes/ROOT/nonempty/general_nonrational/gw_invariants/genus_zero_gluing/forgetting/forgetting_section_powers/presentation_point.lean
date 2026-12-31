module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.projection_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.lift_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.lift_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a lifted triple `(x, eu, φ)` satisfying the projection comparison equation along
a scheme morphism `f : V ⟶ T` yields a lifted triple over `V` satisfying the pulled-back
projection comparison equation. Stated abstractly over `(U₀, M₀, U, q, eU, π0)` to avoid unfolding
concrete moduli pseudofunctors. -/
theorem sliceProjection_lift_pullback
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : U₀ ⟶ M₀.comp catULift.{1})
    (eU : sliceExtension U₀ ⟶ U.comp catULift.{1})
    (π0 : U ⟶ sliceExtension M₀)
    (projIso : ∀ (T : Over S) (x : U₀.obj ⟨op T⟩),
      @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
        ((π0.app ⟨op T.left⟩).toFunctor.obj
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T.left⟩).toFunctor.obj
            ((inclFibre (F := U₀) T.left T.hom).obj x))))
        ((inclFibre (F := M₀) T.left T.hom).obj
          (ULiftHom.objDown.{1,1} ((q.app ⟨op T⟩).toFunctor.obj x))))
    (hbc : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S) (x : U₀.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      let x' := (U₀.map fOver.op.toLoc).toFunctor.obj x
      let z := (inclFibre (F := U₀) T g).obj x
      (π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
        (π0.app ⟨op V⟩).toFunctor.map
          ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
        (π0.naturality f.op.toLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.map (projIso (Over.mk g) x).hom =
        (projIso (Over.mk (f ≫ g)) x').hom ≫
          (inclFibre (F := M₀) V (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x).down ≫
          eqToHom (inclFibre_pull_eq_down M₀ f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S)
    (η : M₀.obj ⟨op (Over.mk g)⟩) (u : U.obj ⟨op T⟩)
    (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u)
    (x : U₀.obj ⟨op (Over.mk g)⟩)
    (eu : (eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := U₀) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
    (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _
      (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) η)
    (hcomm : (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
      (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let x' := (U₀.map fOver.op.toLoc).toFunctor.obj x
    let η' := (M₀.map fOver.op.toLoc).toFunctor.obj η
    let u' := (U.map f.op.toLoc).toFunctor.obj u
    let α' : (inclFibre (F := M₀) V (f ≫ g)).obj η' ≅ (π0.app ⟨op V⟩).toFunctor.obj u' :=
      eqToIso (inclFibre_pull_eq M₀ f g η) ≪≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.mapIso α ≪≫
        (Cat.Hom.toNatIso (π0.naturality f.op.toLoc)).symm.app u
    let eu' : (eU.app ⟨op V⟩).toFunctor.obj ((inclFibre (F := U₀) V (f ≫ g)).obj x') ≅
        ULiftHom.objUp.{1,1} u' :=
      (eU.app ⟨op V⟩).toFunctor.mapIso (eqToIso (inclFibre_pull_eq U₀ f g x)) ≪≫
        (Cat.Hom.toNatIso (eU.naturality f.op.toLoc)).app ((inclFibre (F := U₀) T g).obj x) ≪≫
        ((U.comp catULift.{1}).map f.op.toLoc).toFunctor.mapIso eu
    let φ' : @Iso (M₀.obj ⟨op (Over.mk (f ≫ g))⟩) _
        (ULiftHom.objDown.{1,1} ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj x')) η' :=
      ULiftHom.down.mapIso ((Cat.Hom.toNatIso (q.naturality fOver.op.toLoc)).app x) ≪≫
        (M₀.map fOver.op.toLoc).toFunctor.mapIso φ
    (π0.app ⟨op V⟩).toFunctor.map eu'.hom.down ≫ α'.inv =
      (projIso (Over.mk (f ≫ g)) x').hom ≫ (inclFibre (F := M₀) V (f ≫ g)).map φ'.hom := by
  intro fOver x' η' u' α' eu' φ'
  let z := (inclFibre (F := U₀) T g).obj x
  apply (cancel_mono (eqToHom (inclFibre_pull_eq M₀ f g η))).mp
  have hdownU : ∀ {a b c : ULiftHom.{1} (U.obj ⟨op V⟩)} (k₁ : a ⟶ b) (k₂ : b ⟶ c),
      (k₁ ≫ k₂).down = k₁.down ≫ k₂.down := fun _ _ => rfl
  have heu_hom : (π0.app ⟨op V⟩).toFunctor.map eu'.hom.down =
      (π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((U.map f.op.toLoc).toFunctor.map eu.hom.down) := by
    have h1 : eu'.hom =
        (eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x)) ≫
          (eU.naturality f.op.toLoc).hom.toNatTrans.app z ≫
          ((U.comp catULift.{1}).map f.op.toLoc).toFunctor.map eu.hom := by
      simp only [eu', Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
      rfl
    have hmapU : (((U.comp catULift.{1}).map f.op.toLoc).toFunctor.map eu.hom).down =
        (U.map f.op.toLoc).toFunctor.map eu.hom.down :=
      congrArg ULift.down (catULift_map_map.{1} (U.map f.op.toLoc) eu.hom)
    rw [h1, hdownU, hdownU, hmapU, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hα_inv : α'.inv ≫ eqToHom (inclFibre_pull_eq M₀ f g η) =
      (π0.naturality f.op.toLoc).hom.toNatTrans.app u ≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.map α.inv := by
    simp only [α', Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, eqToIso.inv,
      Category.assoc]
    rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  have hπ0_nat : (π0.app ⟨op V⟩).toFunctor.map ((U.map f.op.toLoc).toFunctor.map eu.hom.down) ≫
      (π0.naturality f.op.toLoc).hom.toNatTrans.app u =
      (π0.naturality f.op.toLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.map
          ((π0.app ⟨op T⟩).toFunctor.map eu.hom.down) :=
    (π0.naturality f.op.toLoc).hom.toNatTrans.naturality eu.hom.down
  have hpull_φ : eqToHom (inclFibre_pull_eq_down M₀ f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ≫
      ((sliceExtension M₀).map f.op.toLoc).toFunctor.map ((inclFibre (F := M₀) T g).map φ.hom) =
      (inclFibre (F := M₀) V (f ≫ g)).map ((M₀.map fOver.op.toLoc).toFunctor.map φ.hom) ≫
        eqToHom (inclFibre_pull_eq M₀ f g η) := by
    have h := isoP_hom_inducedPull_inclMap (F := M₀) fOver φ.hom
    rw [isoP_hom (F := M₀) fOver _, isoP_hom (F := M₀) fOver _] at h
    exact h
  have hφ_hom : (inclFibre (F := M₀) V (f ≫ g)).map φ'.hom =
      (inclFibre (F := M₀) V (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x).down ≫
        (inclFibre (F := M₀) V (f ≫ g)).map ((M₀.map fOver.op.toLoc).toFunctor.map φ.hom) := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  rw [Category.assoc, hα_inv, heu_hom]
  calc
    ((π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((U.map f.op.toLoc).toFunctor.map eu.hom.down)) ≫
      (π0.naturality f.op.toLoc).hom.toNatTrans.app u ≫
      ((sliceExtension M₀).map f.op.toLoc).toFunctor.map α.inv
      = (π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
        ((π0.app ⟨op V⟩).toFunctor.map ((U.map f.op.toLoc).toFunctor.map eu.hom.down) ≫
          (π0.naturality f.op.toLoc).hom.toNatTrans.app u) ≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.map α.inv := by
        simp only [Category.assoc]
    _ = (π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
        (π0.naturality f.op.toLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
        (((sliceExtension M₀).map f.op.toLoc).toFunctor.map
          ((π0.app ⟨op T⟩).toFunctor.map eu.hom.down) ≫
          ((sliceExtension M₀).map f.op.toLoc).toFunctor.map α.inv) := by
        rw [hπ0_nat]; simp only [Category.assoc]
    _ = ((π0.app ⟨op V⟩).toFunctor.map
          ((eU.app ⟨op V⟩).toFunctor.map (eqToHom (inclFibre_pull_eq U₀ f g x))).down ≫
        (π0.app ⟨op V⟩).toFunctor.map ((eU.naturality f.op.toLoc).hom.toNatTrans.app z).down ≫
        (π0.naturality f.op.toLoc).hom.toNatTrans.app
          (ULiftHom.objDown.{1,1} ((eU.app ⟨op T⟩).toFunctor.obj z)) ≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.map (projIso (Over.mk g) x).hom) ≫
        ((sliceExtension M₀).map f.op.toLoc).toFunctor.map ((inclFibre (F := M₀) T g).map φ.hom) := by
        rw [← CategoryTheory.Functor.map_comp, hcomm, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
    _ = ((projIso (Over.mk (f ≫ g)) x').hom ≫
          (inclFibre (F := M₀) V (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x).down) ≫
        (eqToHom (inclFibre_pull_eq_down M₀ f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ≫
          ((sliceExtension M₀).map f.op.toLoc).toFunctor.map ((inclFibre (F := M₀) T g).map φ.hom)) := by
        rw [hbc f g x]; simp only [Category.assoc]; rfl
    _ = ((projIso (Over.mk (f ≫ g)) x').hom ≫ (inclFibre (F := M₀) V (f ≫ g)).map φ'.hom) ≫
        eqToHom (inclFibre_pull_eq M₀ f g η) := by
        rw [hpull_φ, hφ_hom]; simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Base-change compatibility of the scheme-level section associated to a presented point of the
tautological curve, given a pulled-back lifted triple `(x', eu', φ')`. -/
theorem markedCotangent_point_pullback
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      p.U.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((p.eU.app ⟨op T.left⟩).toFunctor.map
            ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫ (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (u' : p.U.toSchPseudofunctor.obj ⟨op V⟩)
    (α' : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      (inclFibre (F := M₀) V (f ≫ g)).obj ((M₀.map fOver.op.toLoc).toFunctor.obj η) ≅
        (π0.app ⟨op V⟩).toFunctor.obj u')
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (φ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x.fst) η)
    (xV : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk (f ≫ g))⟩)
    (euV : (p.eU.app ⟨op V⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) V (f ≫ g)).obj xV) ≅
        ULiftHom.objUp.{1,1} u')
    (φV : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      @Iso (M₀.obj ⟨op (Over.mk (f ≫ g))⟩) _ (ULiftHom.objDown.{1,1} xV.fst)
        ((M₀.map fOver.op.toLoc).toFunctor.obj η))
    (hcommV : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (π0.app ⟨op V⟩).toFunctor.map euV.hom.down ≫ α'.inv =
        (projIso (Over.mk (f ≫ g)) xV).hom ≫ (inclFibre (F := M₀) V (f ≫ g)).map φV.hom)
    (eu' : let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      (p.eU.app ⟨op V⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) V (f ≫ g)).obj
          (((tautologicalCurve Y n β).1.map fOver.op.toLoc).toFunctor.obj x)) ≅
        ULiftHom.objUp.{1,1} u')
    (φ' : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      @Iso (M₀.obj ⟨op (Over.mk (f ≫ g))⟩) _
        (ULiftHom.objDown.{1,1}
          (((tautologicalCurve Y n β).1.map fOver.op.toLoc).toFunctor.obj x).fst)
        ((M₀.map fOver.op.toLoc).toFunctor.obj η))
    (hcomm' : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      (π0.app ⟨op V⟩).toFunctor.map eu'.hom.down ≫ α'.inv =
        (projIso (Over.mk (f ≫ g))
          (((tautologicalCurve Y n β).1.map fOver.op.toLoc).toFunctor.obj x)).hom ≫
          (inclFibre (F := M₀) V (f ≫ g)).map φ'.hom)
    (hφ'_eq : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      φ'.hom.hom.iso.hom.hom.curve.hom =
        ((M₀.map fOver.op.toLoc).toFunctor.map φ.hom).hom.iso.hom.hom.curve.hom) :
    letI := degreeStableMapProperty_isClosed Y n β
    (yoneda.preimage (xV.snd.val.section_.hom ≫ xV.iso.inv.hom.iso.hom.1.left.hom) ≫
        φV.hom.hom.iso.hom.hom.curve.hom) ≫ pullback.fst η.obj.of.obj.curve.toBase f =
      f ≫ (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.hom.hom.iso.hom.hom.curve.hom) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  let η' := (M₀.map fOver.op.toLoc).toFunctor.obj η
  let x' := ((tautologicalCurve Y n β).1.map fOver.op.toLoc).toFunctor.obj x
  have huniq := markedCotangent_lift_unique p π0 projIso hnat V (f ≫ g) η' u' α'
    xV euV φV hcommV x' eu' φ' hcomm'
  rw [huniq]
  have hφ'_curve : φ'.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst η.obj.of.obj.curve.toBase f =
      pullback.fst x.fst.obj.of.obj.curve.toBase f ≫ φ.hom.hom.iso.hom.hom.curve.hom := by
    have h2 : ((M₀.map fOver.op.toLoc).toFunctor.map φ.hom).hom.iso.hom.hom.curve.hom =
        (PointedPrestableFamily.pullbackMap f φ.hom.hom.iso.hom.hom.curve).hom :=
      congrArg PointedPrestableFamily.Hom.hom
        (PrestableMap.pullbackMap_curve f φ.hom.hom.iso.hom.hom)
    rw [hφ'_eq, h2, PointedPrestableFamily.pullbackMap_hom]
    exact pullback.lift_fst _ _ _
  rw [Category.assoc, hφ'_curve, ← Category.assoc]
  have hsec_map : yoneda.preimage (x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom) ≫
      pullback.fst x.fst.obj.of.obj.curve.toBase f =
      f ≫ yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) :=
    section_map Y n β fOver x
  rw [hsec_map, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Unique arrow lifting in `p.U` from a section-preserving morphism of stable maps. -/
theorem markedCotangent_point_arrows
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      p.U.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((p.eU.app ⟨op T.left⟩).toFunctor.map
            ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫ (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η₁ η₂ : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (θ : η₁ ⟶ η₂)
    (u₁ u₂ : p.U.toSchPseudofunctor.obj ⟨op T⟩)
    (α₁ : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
    (α₂ : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂)
    (x₁ : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu₁ : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₁) ≅ ULiftHom.objUp.{1,1} u₁)
    (φ₁ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x₁.fst) η₁)
    (hcomm₁ : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down ≫ α₁.inv =
        (projIso (Over.mk g) x₁).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ₁.hom)
    (x₂ : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu₂ : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₂) ≅ ULiftHom.objUp.{1,1} u₂)
    (φ₂ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x₂.fst) η₂)
    (hcomm₂ : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu₂.hom.down ≫ α₂.inv =
        (projIso (Over.mk g) x₂).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ₂.hom)
    (hpt_eq : letI := degreeStableMapProperty_isClosed Y n β
      (yoneda.preimage (x₁.snd.val.section_.hom ≫ x₁.iso.inv.hom.iso.hom.1.left.hom) ≫
          φ₁.hom.hom.iso.hom.hom.curve.hom) ≫ θ.hom.iso.hom.hom.curve.hom =
        yoneda.preimage (x₂.snd.val.section_.hom ≫ x₂.iso.inv.hom.iso.hom.1.left.hom) ≫
          φ₂.hom.hom.iso.hom.hom.curve.hom) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃! ψ : u₁ ⟶ u₂,
      (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀
  have : (p.eU.app ⟨op T⟩).toFunctor.IsEquivalence := p.eU_isEquivalence T
  have : (inclFibre (F := (tautologicalCurve Y n β).1) T g).Full := inclFibre_full T g
  have : (inclFibre (F := (tautologicalCurve Y n β).1) T g).Faithful := inclFibre_faithful T g
  have : (inclFibre (F := M₀) T g).Full := inclFibre_full T g
  have : (inclFibre (F := M₀) T g).Faithful := inclFibre_faithful T g
  let θx : x₁.fst ⟶ x₂.fst := ULift.up (φ₁.hom ≫ θ ≫ φ₂.inv)
  have hsec_eq :
      yoneda.preimage (x₁.snd.val.section_.hom ≫ x₁.iso.inv.hom.iso.hom.1.left.hom) ≫
        θx.down.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (x₂.snd.val.section_.hom ≫ x₂.iso.inv.hom.iso.hom.1.left.hom) := by
    have hcurve : θx.down.hom.iso.hom.hom.curve.hom =
        φ₁.hom.hom.iso.hom.hom.curve.hom ≫ θ.hom.iso.hom.hom.curve.hom ≫
          φ₂.inv.hom.iso.hom.hom.curve.hom := rfl
    have hφ2id : φ₂.hom.hom.iso.hom.hom.curve.hom ≫ φ₂.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ :=
      congrArg (fun k => k.hom.iso.hom.hom.curve.hom) φ₂.hom_inv_id
    rw [hcurve, ← Category.assoc, ← Category.assoc, hpt_eq, Category.assoc, hφ2id]
    exact Category.comp_id _
  obtain ⟨γ, hγ_fst⟩ := exists_hom_of_section Y n β (Over.mk g) θx hsec_eq
  let ψ : u₁ ⟶ u₂ :=
    (eu₁.inv ≫ (p.eU.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ) ≫ eu₂.hom).down
  have hdownU : ∀ {a b c : ULiftHom.{1} (p.U.toSchPseudofunctor.obj ⟨op T⟩)}
      (k₁ : a ⟶ b) (k₂ : b ⟶ c), (k₁ ≫ k₂).down = k₁.down ≫ k₂.down := fun _ _ => rfl
  have hψ_spec : (inclFibre (F := M₀) T g).map θ ≫ α₂.hom =
      α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ := by
    have h1 : (π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down ≫
        (π0.app ⟨op T⟩).toFunctor.map ψ ≫ α₂.inv =
        (π0.app ⟨op T⟩).toFunctor.map
          ((p.eU.app ⟨op T⟩).toFunctor.map
            ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ)).down ≫
        (π0.app ⟨op T⟩).toFunctor.map eu₂.hom.down ≫ α₂.inv := by
      dsimp only [ψ]
      rw [hdownU, hdownU, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        ← Category.assoc, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp,
        show eu₁.hom.down ≫ eu₁.inv.down = 𝟙 _ from congrArg ULift.down eu₁.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    have h2 : (π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down ≫
        (π0.app ⟨op T⟩).toFunctor.map ψ ≫ α₂.inv =
        (π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down ≫ α₁.inv ≫ (inclFibre (F := M₀) T g).map θ := by
      have hnatγ := hnat (Over.mk g) γ
      dsimp only [Over.mk_left, Over.mk_hom] at hnatγ
      rw [h1, hcomm₂, ← Category.assoc, hnatγ, Category.assoc,
        ← CategoryTheory.Functor.map_comp]
      have hcomp : γ.fst.down ≫ φ₂.hom = φ₁.hom ≫ θ := by
        rw [hγ_fst]; simp only [θx, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hcomp, CategoryTheory.Functor.map_comp, ← Category.assoc, ← hcomm₁, Category.assoc]
    have : IsGroupoid (p.U.toSchPseudofunctor.obj ⟨op T⟩) := p.U.isGroupoid T
    have : IsIso ((π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down) :=
      CategoryTheory.Functor.map_isIso _ _
    have h3 := (cancel_epi ((π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down)).mp h2
    calc (inclFibre (F := M₀) T g).map θ ≫ α₂.hom
      _ = α₁.hom ≫ (α₁.inv ≫ (inclFibre (F := M₀) T g).map θ) ≫ α₂.hom := by
          simp only [Iso.hom_inv_id_assoc, Category.assoc]
      _ = α₁.hom ≫ ((π0.app ⟨op T⟩).toFunctor.map ψ ≫ α₂.inv) ≫ α₂.hom := by rw [← h3]
      _ = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨ψ, hψ_spec, ?_⟩
  intro ψ' hψ'
  let eψ' : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₁) ⟶
      (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₂) :=
    eu₁.hom ≫ ULift.up ψ' ≫ eu₂.inv
  let γ' : x₁ ⟶ x₂ :=
    (inclFibre (F := (tautologicalCurve Y n β).1) T g).preimage
      ((p.eU.app ⟨op T⟩).toFunctor.preimage eψ')
  have hγ'_eU : (p.eU.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ') = eψ' := by
    rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
  have hγ'_fst : γ'.fst = θx := by
    apply ULift.ext
    apply (inclFibre (F := M₀) T g).map_injective
    apply (cancel_epi (projIso (Over.mk g) x₁).hom).mp
    apply (cancel_mono ((inclFibre (F := M₀) T g).map φ₂.hom)).mp
    rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
    have hR : θx.down ≫ φ₂.hom = φ₁.hom ≫ θ := by
      simp only [θx, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hR]
    conv_rhs => rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hcomm₁]
    have hnatγ' := hnat (Over.mk g) γ'
    dsimp only [Over.mk_left, Over.mk_hom] at hnatγ'
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hnatγ',
      Category.assoc, ← hcomm₂, hγ'_eU]
    change (π0.app ⟨op T⟩).toFunctor.map (eu₁.hom ≫ ULift.up ψ' ≫ eu₂.inv).down ≫
      (π0.app ⟨op T⟩).toFunctor.map eu₂.hom.down ≫ α₂.inv = _
    rw [hdownU, hdownU, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, ← Category.assoc ((π0.app ⟨op T⟩).toFunctor.map eu₂.inv.down),
      ← CategoryTheory.Functor.map_comp,
      show eu₂.inv.down ≫ eu₂.hom.down = 𝟙 _ from congrArg ULift.down eu₂.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    have hψ'α : (π0.app ⟨op T⟩).toFunctor.map ψ' ≫ α₂.inv =
        α₁.inv ≫ (inclFibre (F := M₀) T g).map θ := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hψ']
    rw [hψ'α, Category.assoc]
  have hγγ' : γ' = γ := hom_eq_of_fst_eq Y n β (Over.mk g) γ' γ (hγ'_fst.trans hγ_fst.symm)
  have heq_eU : eψ' = (p.eU.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ) := by
    rw [← hγγ', hγ'_eU]
  have heq_up : ULift.up ψ' = eu₁.inv ≫ (p.eU.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ) ≫ eu₂.hom := by
    rw [← heq_eU]
    simp only [eψ', Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg ULift.down heq_up

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At the `b`-th marked section of a presentation, any lift yields the `b`-th marking of `η`. -/
theorem markedCotangent_point_mark
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      p.U.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((p.eU.app ⟨op T.left⟩).toFunctor.map
            ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫ (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (b : Fin n)
    (α : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η ≅
        (π0.app ⟨op T⟩).toFunctor.obj
          (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)))
    (xL : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (euL : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj xL) ≅
        ULiftHom.objUp.{1,1} (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)))
    (φL : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} xL.fst) η)
    (hcommL : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map euL.hom.down ≫ α.inv =
        (projIso (Over.mk g) xL).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φL.hom) :
    letI := degreeStableMapProperty_isClosed Y n β
    yoneda.preimage (xL.snd.val.section_.hom ≫ xL.iso.inv.hom.iso.hom.1.left.hom) ≫
        φL.hom.hom.iso.hom.hom.curve.hom =
      η.obj.of.obj.curve.marking b := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let u_b := ((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)
  have hmark_aux : ∀ (x_b : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
      (eu_b : (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x_b) ≅ ULiftHom.objUp.{1,1} u_b),
      yoneda.preimage (x_b.snd.val.section_.hom ≫ x_b.iso.inv.hom.iso.hom.1.left.hom) =
        x_b.fst.obj.of.obj.curve.marking b →
      yoneda.preimage (xL.snd.val.section_.hom ≫ xL.iso.inv.hom.iso.hom.1.left.hom) ≫
        φL.hom.hom.iso.hom.hom.curve.hom = η.obj.of.obj.curve.marking b := by
    intro x_b eu_b hraw
    let eu_bDown : @Iso (p.U.toSchPseudofunctor.obj ⟨op T⟩) _
        (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x_b))) u_b :=
      { hom := eu_b.hom.down
        inv := eu_b.inv.down
        hom_inv_id := congrArg ULift.down eu_b.hom_inv_id
        inv_hom_id := congrArg ULift.down eu_b.inv_hom_id }
    let compIso : (inclFibre (F := M₀) T g).obj (ULiftHom.objDown.{1,1} x_b.fst) ≅
        (inclFibre (F := M₀) T g).obj η :=
      (projIso (Over.mk g) x_b).symm ≪≫
        (π0.app ⟨op T⟩).toFunctor.mapIso eu_bDown ≪≫ α.symm
    have : (inclFibre (F := M₀) T g).Full := inclFibre_full T g
    have : (inclFibre (F := M₀) T g).Faithful := inclFibre_faithful T g
    let φ_b : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _ (ULiftHom.objDown.{1,1} x_b.fst) η :=
      (Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := M₀) T g)).preimageIso compIso
    have hcomm_b : (π0.app ⟨op T⟩).toFunctor.map eu_b.hom.down ≫ α.inv =
        (projIso (Over.mk g) x_b).hom ≫ (inclFibre (F := M₀) T g).map φ_b.hom := by
      have hφ : (inclFibre (F := M₀) T g).map φ_b.hom = compIso.hom :=
        CategoryTheory.Functor.map_preimage (inclFibre (F := M₀) T g) compIso.hom
      rw [hφ]
      simp only [compIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        Iso.hom_inv_id_assoc]
      rfl
    have huniq := markedCotangent_lift_unique p π0 projIso hnat T g η u_b α
      xL euL φL hcommL x_b eu_b φ_b hcomm_b
    rw [huniq, hraw]
    exact φ_b.hom.hom.iso.hom.hom.curve.marking_comp_hom b
  obtain ⟨eu_b⟩ := markedCotangent_lift_mark p T g η b
  exact hmark_aux
    (((universalSections Y n β b).app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} η))
    eu_b
    (universalSections_extraSection_eq_marking Y n β b (Over.mk g) (ULiftHom.objUp.{1,1} η))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For a marked cotangent presentation `p` of the tautological curve, there is a projection `π0`
(tightly equal to `p.π`) and a canonical section map `pt` associating to every presented point `u`
over a stable map `η` (with comparison `α`) a scheme-level section of `η`'s curve, compatible
with morphisms, base change, and markings, with unique arrow lifting and surjectivity on sections. -/
theorem exists_markedCotangent_point
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ (π0 : p.U.toSchPseudofunctor ⟶ sliceExtension M₀),
      HEq π0 p.π ∧
      ∃ pt : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
          (u : p.U.toSchPseudofunctor.obj ⟨op T⟩),
          ((inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) →
          (T ⟶ η.obj.of.obj.curve.total),
        (∀ T g η u α, pt T g η u α ≫ η.obj.of.obj.curve.toBase = 𝟙 T) ∧
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : p.U.toSchPseudofunctor.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
          (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ →
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂) ∧
        (∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ Spec (.of ℂ))
          (η : M₀.obj ⟨op (Over.mk g)⟩) (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
          (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
          let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
          let η' : M₀.obj ⟨op (Over.mk (f ≫ g))⟩ := (M₀.map fOver.op.toLoc).toFunctor.obj η
          let u' : p.U.toSchPseudofunctor.obj ⟨op V⟩ :=
            (p.U.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj u
          let α' : (inclFibre (F := M₀) V (f ≫ g)).obj η' ≅ (π0.app ⟨op V⟩).toFunctor.obj u' :=
            eqToIso (inclFibre_pull_eq M₀ f g η) ≪≫
              ((sliceExtension M₀).map f.op.toLoc).toFunctor.mapIso α ≪≫
              (Cat.Hom.toNatIso (π0.naturality f.op.toLoc)).symm.app u
          pt V (f ≫ g) η' u' α' ≫ pullback.fst η.obj.of.obj.curve.toBase f = f ≫ pt T g η u α) ∧
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (b : Fin n)
          (α : (inclFibre (F := M₀) T g).obj η ≅
            (π0.app ⟨op T⟩).toFunctor.obj
              (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η))),
          pt T g η (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)) α =
            η.obj.of.obj.curve.marking b) ∧
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : p.U.toSchPseudofunctor.obj ⟨op T⟩)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂ →
          ∃! ψ : u₁ ⟶ u₂,
            (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ) ∧
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (z : T ⟶ η.obj.of.obj.curve.total),
          z ≫ η.obj.of.obj.curve.toBase = 𝟙 T →
          ∃ (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
            (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
            pt T g η u α = z) ∧
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
          (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
          (_ : (p.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
            ULiftHom.objUp.{1,1} u)
          (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _ (ULiftHom.objDown.{1,1} x.fst) η),
          ∃ α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u,
            pt T g η u α = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
              φ.hom.hom.iso.hom.hom.curve.hom) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀
  obtain ⟨π0, hπ0heq, hπ0iso⟩ := p.exists_projection_iso
  obtain ⟨eM, heM_nat⟩ := p.exists_jM_iso_liftStrongTrans
  obtain ⟨projIso, hnat, hbc⟩ := @sliceProjection_iso_baseChange (Spec (.of ℂ))
    (tautologicalCurve Y n β).1 M₀ p.U.toSchPseudofunctor (tautologicalCurve Y n β).2
    p.iU p.iM p.jM p.eU π0 p.isSliceInclusion_iU p.isSliceInclusion_iM
    (Classical.choice hπ0iso) eM heM_nat
  let rawSec (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
      T.left ⟶ x.fst.obj.of.obj.curve.total :=
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
  let liftOf (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    markedCotangent_lift_over p π0 projIso T g η u α
  let xL (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    (liftOf T g η u α).choose
  let euL (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    (liftOf T g η u α).choose_spec.choose
  let φL (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    (liftOf T g η u α).choose_spec.choose_spec.choose
  have hcommL : ∀ T g η u α,
      (π0.app ⟨op T⟩).toFunctor.map (euL T g η u α).hom.down ≫ α.inv =
        (projIso (Over.mk g) (xL T g η u α)).hom ≫
          (inclFibre (F := M₀) T g).map (φL T g η u α).hom := fun T g η u α =>
    (liftOf T g η u α).choose_spec.choose_spec.choose_spec
  let pt (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :
      T ⟶ η.obj.of.obj.curve.total :=
    rawSec (Over.mk g) (xL T g η u α) ≫ (φL T g η u α).hom.hom.iso.hom.hom.curve.hom
  have hpt_of_lift : ∀ T g η u α
      (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
      (eu : (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
      (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _ (ULiftHom.objDown.{1,1} x.fst) η),
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
        (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom →
      pt T g η u α = rawSec (Over.mk g) x ≫ φ.hom.hom.iso.hom.hom.curve.hom := by
    intro T g η u α x eu φ hcomm
    exact markedCotangent_lift_unique p π0 projIso hnat T g η u α
      (xL T g η u α) (euL T g η u α) (φL T g η u α) (hcommL T g η u α)
      x eu φ hcomm
  refine ⟨π0, hπ0heq, pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Section property
    intro T g η u α
    dsimp only [pt]
    rw [Category.assoc, (φL T g η u α).hom.hom.iso.hom.hom.curve.hom_comp_toBase]
    exact section_comp_toBase Y n β (Over.mk g) (xL T g η u α)
  · -- (2) Morphism compatibility
    intro T g η₁ η₂ θ u₁ u₂ ψ α₁ α₂ hsq
    have : IsGroupoid (M₀.obj ⟨op (Over.mk g)⟩) :=
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β (op (Over.mk g))
    have : IsGroupoid (p.U.toSchPseudofunctor.obj ⟨op T⟩) := p.U.isGroupoid T
    have : IsIso θ := IsGroupoid.all_isIso θ
    have : IsIso ψ := IsGroupoid.all_isIso ψ
    let eu' := euL T g η₁ u₁ α₁ ≪≫ ULiftHom.up.mapIso (asIso ψ)
    let φ' := φL T g η₁ u₁ α₁ ≪≫ asIso θ
    have hcomm' : (π0.app ⟨op T⟩).toFunctor.map eu'.hom.down ≫ α₂.inv =
        (projIso (Over.mk g) (xL T g η₁ u₁ α₁)).hom ≫ (inclFibre (F := M₀) T g).map φ'.hom := by
      have hψα : (π0.app ⟨op T⟩).toFunctor.map ψ ≫ α₂.inv =
          α₁.inv ≫ (inclFibre (F := M₀) T g).map θ := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hsq]
      have heu' : eu'.hom.down = (euL T g η₁ u₁ α₁).hom.down ≫ ψ := rfl
      rw [heu', CategoryTheory.Functor.map_comp, Category.assoc, hψα, ← Category.assoc,
        hcommL T g η₁ u₁ α₁, Category.assoc, ← CategoryTheory.Functor.map_comp]
      rfl
    have h2 := hpt_of_lift T g η₂ u₂ α₂ (xL T g η₁ u₁ α₁) eu' φ' hcomm'
    rw [h2]
    have hcurve : φ'.hom.hom.iso.hom.hom.curve.hom =
        (φL T g η₁ u₁ α₁).hom.hom.iso.hom.hom.curve.hom ≫ θ.hom.iso.hom.hom.curve.hom := rfl
    rw [hcurve, ← Category.assoc]
  · -- (3) Pullback compatibility
    intro V T f g η u α fOver η' u' α'
    have hpull_one : ∀ (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
        (eu : (p.eU.app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
        (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} (((tautologicalCurve Y n β).2.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) η)
        (hcomm : (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
          (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom),
        pt V (f ≫ g) η' u' α' ≫ pullback.fst η.obj.of.obj.curve.toBase f =
          f ≫ (rawSec (Over.mk g) x ≫ φ.hom.hom.iso.hom.hom.curve.hom) := by
      intro x eu φ hcomm
      have hcomm' := @sliceProjection_lift_pullback (Spec (.of ℂ)) (tautologicalCurve Y n β).1 M₀
        p.U.toSchPseudofunctor (tautologicalCurve Y n β).2 p.eU π0 projIso hbc
        V T f g η u α x eu φ hcomm
      exact markedCotangent_point_pullback p π0 projIso hnat f g η u' α' x φ
        (xL V (f ≫ g) η' u' α') (euL V (f ≫ g) η' u' α') (φL V (f ≫ g) η' u' α')
        (hcommL V (f ≫ g) η' u' α') _ _ hcomm' (Category.id_comp _)
    exact hpull_one (xL T g η u α) (euL T g η u α) (φL T g η u α) (hcommL T g η u α)
  · -- (4) Marking property
    intro T g η b α
    exact markedCotangent_point_mark p π0 projIso hnat T g η b α
      (xL T g η _ α) (euL T g η _ α) (φL T g η _ α) (hcommL T g η _ α)
  · -- (5) Unique lift of arrows
    intro T g η₁ η₂ θ u₁ u₂ α₁ α₂ hpt_eq
    exact markedCotangent_point_arrows p π0 projIso hnat T g η₁ η₂ θ u₁ u₂ α₁ α₂
      (xL T g η₁ u₁ α₁) (euL T g η₁ u₁ α₁) (φL T g η₁ u₁ α₁) (hcommL T g η₁ u₁ α₁)
      (xL T g η₂ u₂ α₂) (euL T g η₂ u₂ α₂) (φL T g η₂ u₂ α₂) (hcommL T g η₂ u₂ α₂) hpt_eq
  · -- (6) Surjectivity on sections
    intro T g η z hz
    obtain ⟨x, e, hx⟩ := exists_obj_of_section Y n β (Over.mk g) (ULiftHom.objUp.{1,1} η) z hz
    let u : p.U.toSchPseudofunctor.obj ⟨op T⟩ :=
      ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x))
    let φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _ (ULiftHom.objDown.{1,1} x.fst) η :=
      { hom := e.hom.down
        inv := e.inv.down
        hom_inv_id := congrArg ULift.down e.hom_inv_id
        inv_hom_id := congrArg ULift.down e.inv_hom_id }
    let α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u :=
      ((projIso (Over.mk g) x) ≪≫ (inclFibre (F := M₀) T g).mapIso φ).symm
    have hcomm_z : (π0.app ⟨op T⟩).toFunctor.map (Iso.refl (ULiftHom.objUp.{1,1} u)).hom.down ≫
        α.inv = (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom := by
      change (π0.app ⟨op T⟩).toFunctor.map (𝟙 u) ≫ _ = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    refine ⟨u, α, ?_⟩
    rw [hpt_of_lift T g η u α x (Iso.refl _) φ hcomm_z]
    exact hx
  · -- (7) The point of an object of the tautological curve
    intro T g η u x eu φ
    have cancel {C : Type 1} [Category.{0} C] {a b c : C} (e : a ≅ b) (q : a ≅ c) :
        e.hom ≫ (e.symm ≪≫ q).symm.inv = q.hom := e.hom_inv_id_assoc q.hom
    let euD : @Iso (p.U.toSchPseudofunctor.obj ⟨op T⟩) _ (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x))) u :=
      { hom := eu.hom.down
        inv := eu.inv.down
        hom_inv_id := congrArg ULift.down eu.hom_inv_id
        inv_hom_id := congrArg ULift.down eu.inv_hom_id }
    let q : @Iso ((sliceExtension M₀).obj ⟨op T⟩) _ ((π0.app ⟨op T⟩).toFunctor.obj (ULiftHom.objDown.{1,1}
        ((p.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x))))
        ((inclFibre (F := M₀) T g).obj η) :=
      projIso (Over.mk g) x ≪≫ (inclFibre (F := M₀) T g).mapIso φ
    let e : @Iso ((sliceExtension M₀).obj ⟨op T⟩) _ _ _ := (π0.app ⟨op T⟩).toFunctor.mapIso euD
    let α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u := (e.symm ≪≫ q).symm
    have hcomm_x := cancel e q
    exact ⟨α, hpt_of_lift T g η u α x eu φ hcomm_x⟩

end HodgeAtoms.Stack
