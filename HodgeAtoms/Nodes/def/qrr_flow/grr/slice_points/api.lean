module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.projection_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.lifted_square
import HodgeAtoms.Nodes.«def».qrr_flow.grr.curve_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_point
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- Transport the sections from the slice through a projection comparison.
The target value is recorded together with the lifting laws. -/
theorem qrrFlowGRRSliceSections
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (X : StackInGroupoids.{0}) (F : StackInGroupoids.Hom X (schemeStack Y.scheme)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∀
    (iU : (tautologicalCurve Y n β).1 ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension (tautologicalCurve Y n β).1))
    (iM : M₀ ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension M₀))
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (E : sliceExtension (tautologicalCurve Y n β).1 ⟶ X.toSchPseudofunctor.comp catULift.{1})
    (π0 : X.toSchPseudofunctor ⟶ sliceExtension M₀)
    (_hiU_all : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (_hiM_all : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (_hπ : (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft E) ≫
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π0) ≅
      (tautologicalCurve Y n β).2 ≫ jM)
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (_heM_nat : ∀ {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})).map f)
    (_he : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (_ht : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
      (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩),
      ((F.app ⟨op T⟩).toFunctor.obj ((E.app ⟨op T⟩).toFunctor.obj
        ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))).down.as =
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g),
      ∃ pt : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
          (u : X.toSchPseudofunctor.obj ⟨op T⟩),
          ((inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) →
          (T ⟶ η.obj.of.obj.curve.total),
        (∀ T g η u α, pt T g η u α ≫ η.obj.of.obj.curve.toBase = 𝟙 T) ∧
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : X.toSchPseudofunctor.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
          (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ →
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂) ∧
        (∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ Spec (.of ℂ))
          (η : M₀.obj ⟨op (Over.mk g)⟩) (u : X.toSchPseudofunctor.obj ⟨op T⟩)
          (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
          let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
          let η' : M₀.obj ⟨op (Over.mk (f ≫ g))⟩ := (M₀.map fOver.op.toLoc).toFunctor.obj η
          let u' : X.toSchPseudofunctor.obj ⟨op V⟩ :=
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj u
          let α' : (inclFibre (F := M₀) V (f ≫ g)).obj η' ≅ (π0.app ⟨op V⟩).toFunctor.obj u' :=
            eqToIso (inclFibre_pull_eq M₀ f g η) ≪≫
              ((sliceExtension M₀).map f.op.toLoc).toFunctor.mapIso α ≪≫
              (Cat.Hom.toNatIso (π0.naturality f.op.toLoc)).symm.app u
          pt V (f ≫ g) η' u' α' ≫ pullback.fst η.obj.of.obj.curve.toBase f = f ≫ pt T g η u α) ∧
        (∀ T g η u α, ((F.app ⟨op T⟩).toFunctor.obj u).down.as =
          pt T g η u α ≫ η.obj.of.obj.map ≫ pullback.fst Y.structureMap g) ∧
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : X.toSchPseudofunctor.obj ⟨op T⟩)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂ →
          ∃! ψ : u₁ ⟶ u₂,
            (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ) ∧
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (z : T ⟶ η.obj.of.obj.curve.total),
          z ≫ η.obj.of.obj.curve.toBase = 𝟙 T →
          ∃ (u : X.toSchPseudofunctor.obj ⟨op T⟩)
            (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
            pt T g η u α = z) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀ iU iM j E π0 hiU hiM sq eM heM_nat he ht
  obtain ⟨projIso, hnat, hbc⟩ := @sliceProjection_iso_baseChange (Spec (.of ℂ))
    (tautologicalCurve Y n β).1 M₀ X.toSchPseudofunctor (tautologicalCurve Y n β).2
    iU iM j E π0 hiU hiM sq eM heM_nat
  let rawSec (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
      T.left ⟶ x.fst.obj.of.obj.curve.total :=
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
  let liftOf (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : X.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    qrrFlowGRRLiftOver X E he iU hiU π0 projIso T g η u α
  let xL (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : X.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    (liftOf T g η u α).choose
  let euL (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : X.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    (liftOf T g η u α).choose_spec.choose
  let φL (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : X.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :=
    (liftOf T g η u α).choose_spec.choose_spec.choose
  have hcommL : ∀ T g η u α,
      (π0.app ⟨op T⟩).toFunctor.map (euL T g η u α).hom.down ≫ α.inv =
        (projIso (Over.mk g) (xL T g η u α)).hom ≫
          (inclFibre (F := M₀) T g).map (φL T g η u α).hom := fun T g η u α =>
    (liftOf T g η u α).choose_spec.choose_spec.choose_spec
  let pt (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
      (u : X.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) :
      T ⟶ η.obj.of.obj.curve.total :=
    rawSec (Over.mk g) (xL T g η u α) ≫ (φL T g η u α).hom.hom.iso.hom.hom.curve.hom
  have hpt_of_lift : ∀ T g η u α
      (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
      (eu : (E.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
      (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _ (ULiftHom.objDown.{1,1} x.fst) η),
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
        (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom →
      pt T g η u α = rawSec (Over.mk g) x ≫ φ.hom.hom.iso.hom.hom.curve.hom := by
    intro T g η u α x eu φ hcomm
    exact qrrFlowGRRLiftUnique X E he π0 projIso hnat T g η u α
      (xL T g η u α) (euL T g η u α) (φL T g η u α) (hcommL T g η u α)
      x eu φ hcomm
  refine ⟨pt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Section property
    intro T g η u α
    dsimp only [pt]
    rw [Category.assoc, (φL T g η u α).hom.hom.iso.hom.hom.curve.hom_comp_toBase]
    exact section_comp_toBase Y n β (Over.mk g) (xL T g η u α)
  · -- (2) Morphism compatibility
    intro T g η₁ η₂ θ u₁ u₂ ψ α₁ α₂ hsq
    have : IsGroupoid (M₀.obj ⟨op (Over.mk g)⟩) :=
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β (op (Over.mk g))
    have : IsGroupoid (X.toSchPseudofunctor.obj ⟨op T⟩) := X.isGroupoid T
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
        (eu : (E.app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
        (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} (((tautologicalCurve Y n β).2.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) η)
        (hcomm : (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
          (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom),
        pt V (f ≫ g) η' u' α' ≫ pullback.fst η.obj.of.obj.curve.toBase f =
          f ≫ (rawSec (Over.mk g) x ≫ φ.hom.hom.iso.hom.hom.curve.hom) := by
      intro x eu φ hcomm
      have hcomm' := @sliceProjection_lift_pullback (Spec (.of ℂ)) (tautologicalCurve Y n β).1 M₀
        X.toSchPseudofunctor (tautologicalCurve Y n β).2 E π0 projIso hbc
        V T f g η u α x eu φ hcomm
      exact qrrFlowGRRPointPullback X E he π0 projIso hnat f g η u' α' x φ
        (xL V (f ≫ g) η' u' α') (euL V (f ≫ g) η' u' α') (φL V (f ≫ g) η' u' α')
        (hcommL V (f ≫ g) η' u' α') _ _ hcomm' (Category.id_comp _)
    exact hpull_one (xL T g η u α) (euL T g η u α) (φL T g η u α) (hcommL T g η u α)
  · intro T g η u α
    let x := xL T g η u α
    let φ := φL T g η u α
    let eu := euL T g η u α
    have hv := ht T g x
    have hx : (iU.app ⟨op (Over.mk g)⟩).toFunctor =
        inclFibre (F := (tautologicalCurve Y n β).1) T g := hiU.1 (Over.mk g)
    rw [hx] at hv
    have hu := eq_of_hom_schemeFibre ((F.app ⟨op T⟩).toFunctor.map eu.hom.down)
    refine (congrArg (fun z => z.down.as) hu.symm).trans (hv.trans ?_)
    change _ = (rawSec (Over.mk g) x ≫ φ.hom.hom.iso.hom.hom.curve.hom) ≫
      η.obj.of.obj.map ≫ pullback.fst Y.structureMap g
    rw [Category.assoc, ← Category.assoc φ.hom.hom.iso.hom.hom.curve.hom,
      φ.hom.hom.iso.hom.hom.hom_comp_map]
    rfl
  · -- (5) Unique lift of arrows
    intro T g η₁ η₂ θ u₁ u₂ α₁ α₂ hpt_eq
    exact qrrFlowGRRPointArrows X E he π0 projIso hnat T g η₁ η₂ θ u₁ u₂ α₁ α₂
      (xL T g η₁ u₁ α₁) (euL T g η₁ u₁ α₁) (φL T g η₁ u₁ α₁) (hcommL T g η₁ u₁ α₁)
      (xL T g η₂ u₂ α₂) (euL T g η₂ u₂ α₂) (φL T g η₂ u₂ α₂) (hcommL T g η₂ u₂ α₂) hpt_eq
  · -- (6) Surjectivity on sections
    intro T g η z hz
    obtain ⟨x, e, hx⟩ := exists_obj_of_section Y n β (Over.mk g) (ULiftHom.objUp.{1,1} η) z hz
    let u : X.toSchPseudofunctor.obj ⟨op T⟩ :=
      ULiftHom.objDown.{1,1} ((E.app ⟨op T⟩).toFunctor.obj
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


section
attribute [local irreducible] sliceExtension markedMapPull

/-- A target lift gives the comparison of projections and the value of the
map on the tautological section for the same slice equivalence. -/
theorem qrrFlowGRRTargetOnSlice
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃
    (iU : (tautologicalCurve Y n β).1 ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension (tautologicalCurve Y n β).1))
    (iM : M₀ ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension M₀))
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (E : sliceExtension (tautologicalCurve Y n β).1 ⟶ U.curve.toSchPseudofunctor.comp catULift.{1})
    (π0 : U.curve.toSchPseudofunctor ⟶ sliceExtension M₀)
    (_hiU_all : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (_hiM_all : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (_hπ : (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft E) ≫
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π0) ≅
      (tautologicalCurve Y n β).2 ≫ jM)
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (_heM_nat : ∀ {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1})).map f)
    (_he : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (_ : HEq π0 U.proj),
    ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
      (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩),
      ((U.f.app ⟨op T⟩).toFunctor.obj ((E.app ⟨op T⟩).toFunctor.obj
        ((iU.app ⟨op (Over.mk g)⟩).toFunctor.obj x))).down.as =
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let U₀ := tautologicalCurve Y n β
  obtain ⟨_, iM, _, iU, E, _, hiM, _, hiU, he, hπ, _, ht⟩ := U.isLift
  obtain ⟨_, hX, hIso⟩ := strongTrans_of_eqRec_iso_aux_public hπ
  have hα := strongTrans_of_heq_iso_public
    (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (U₀ := U₀.1) hX hIso
  have hsquare := exists_liftedProjectionSquare (M₀ := M₀) (U₀ := U₀.1)
    (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor) (A := sliceExtension U₀.1)
    (U := U.curve.toSchPseudofunctor) (TauCeti.Stack.twoFiberProduct.fst U.p U.q) U₀.2 iM iU E hα
  let j := hsquare.choose
  have hj := hsquare.choose_spec.1
  let sq := Classical.choice hsquare.choose_spec.2
  obtain ⟨eM,heM_nat⟩ := hj
  let π0 : U.curve.toSchPseudofunctor ⟶ sliceExtension M₀ := U.proj
  refine Exists.intro iU ?_
  refine Exists.intro iM ?_
  refine Exists.intro j ?_
  refine Exists.intro E ?_
  refine Exists.intro π0 ?_
  refine Exists.intro hiU ?_
  refine Exists.intro hiM ?_
  refine Exists.intro sq ?_
  refine Exists.intro eM ?_
  refine Exists.intro heM_nat ?_
  refine Exists.intro he ?_
  refine Exists.intro (HEq.refl U.proj) ?_
  intro T g x
  have hv := onComparison_point_eq Y n β U.p U.q iU E U.f ht ⟨op (Over.mk g)⟩ x
  refine hv.trans ?_
  exact universalTargetCodomainPoint_of_ulift Y (T := ⟨op (Over.mk g)⟩)
    (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
      x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g)

end

/-- Sections associated to points of the absolute universal curve, with
evaluation in the target, unique arrow lifting and compatibility with change of base. -/
theorem qrrFlowGRRSlicePoints
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ (π0 : U.curve.toSchPseudofunctor ⟶ sliceExtension M₀),
      HEq π0 U.proj ∧
      ∃ pt : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
          (u : U.curve.toSchPseudofunctor.obj ⟨op T⟩),
          ((inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) →
          (T ⟶ η.obj.of.obj.curve.total),
        (∀ T g η u α, pt T g η u α ≫ η.obj.of.obj.curve.toBase = 𝟙 T) ∧
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : U.curve.toSchPseudofunctor.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
          (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ →
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂) ∧
        (∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ Spec (.of ℂ))
          (η : M₀.obj ⟨op (Over.mk g)⟩) (u : U.curve.toSchPseudofunctor.obj ⟨op T⟩)
          (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
          let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
          let η' : M₀.obj ⟨op (Over.mk (f ≫ g))⟩ := (M₀.map fOver.op.toLoc).toFunctor.obj η
          let u' : U.curve.toSchPseudofunctor.obj ⟨op V⟩ :=
            (U.curve.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj u
          let α' : (inclFibre (F := M₀) V (f ≫ g)).obj η' ≅ (π0.app ⟨op V⟩).toFunctor.obj u' :=
            eqToIso (inclFibre_pull_eq M₀ f g η) ≪≫
              ((sliceExtension M₀).map f.op.toLoc).toFunctor.mapIso α ≪≫
              (Cat.Hom.toNatIso (π0.naturality f.op.toLoc)).symm.app u
          pt V (f ≫ g) η' u' α' ≫ pullback.fst η.obj.of.obj.curve.toBase f = f ≫ pt T g η u α) ∧
        (∀ T g η u α, ((U.f.app ⟨op T⟩).toFunctor.obj u).down.as =
          pt T g η u α ≫ η.obj.of.obj.map ≫ pullback.fst Y.structureMap g) ∧
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : U.curve.toSchPseudofunctor.obj ⟨op T⟩)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂ →
          ∃! ψ : u₁ ⟶ u₂,
            (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ) ∧
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (z : T ⟶ η.obj.of.obj.curve.total),
          z ≫ η.obj.of.obj.curve.toBase = 𝟙 T →
          ∃ (u : U.curve.toSchPseudofunctor.obj ⟨op T⟩)
            (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
            pt T g η u α = z) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀
  obtain ⟨iU,iM,j,E,π0,hiU,hiM,sq,eM,heM_nat,he,hπ,ht⟩ := qrrFlowGRRTargetOnSlice U
  exact ⟨π0, hπ, qrrFlowGRRSliceSections (Y := Y) (n := n) (β := β) U.curve U.f
    iU iM j E π0 hiU hiM sq eM heM_nat he ht⟩

end HodgeAtoms.Stack
