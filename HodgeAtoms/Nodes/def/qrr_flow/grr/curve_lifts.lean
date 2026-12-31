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
public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/- The lifting arguments of forgetting_section_powers use only the slice
equivalence and its projection. Here we give them for an arbitrary curve
presentation, without a choice of marked cotangent lines. -/

/-- Given a fibrewise slice equivalence `E`, a projection `π0` and fibrewise projection
comparison isomorphisms `projIso` over every test base and tautological-curve object, every object
`u` of the presented curve stack over `T` with an isomorphism `α` from the fibre of a stable map
`η` over `Over.mk g` to `π0 u` lifts to a tautological-curve object `x` over `Over.mk g` with an
isomorphism `eu` to `u` and an isomorphism `φ` of underlying stable maps, compatible with `α` and
`projIso`. -/
theorem qrrFlowGRRLiftOver
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (X : StackInGroupoids.{0})
    (E : sliceExtension (tautologicalCurve Y n β).1 ⟶ X.toSchPseudofunctor.comp catULift.{1})
    (he : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (i : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension (tautologicalCurve Y n β).1))
    (hi : IsSliceInclusion.{1,0,1,1} (tautologicalCurve Y n β).1 i)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      X.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((E.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (u : X.toSchPseudofunctor.obj ⟨op T⟩)
    (α : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η ≅
        (π0.app ⟨op T⟩).toFunctor.obj u) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
      (eu : (E.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
      (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x.fst) η),
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
        (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  have : (E.app ⟨op T⟩).toFunctor.IsEquivalence := he T
  let z0 := Functor.objPreimage (E.app ⟨op T⟩).toFunctor (ULiftHom.objUp.{1,1} u)
  let ez0 : (E.app ⟨op T⟩).toFunctor.obj z0 ≅ ULiftHom.objUp.{1,1} u :=
    Functor.objObjPreimageIso (E.app ⟨op T⟩).toFunctor (ULiftHom.objUp.{1,1} u)
  obtain ⟨g', x', ⟨hx'⟩⟩ :=
    exists_sliceLift_of_isSliceInclusion hi z0
  have hiU : (i.app ⟨op (Over.mk g')⟩).toFunctor =
      inclFibre (F := (tautologicalCurve Y n β).1) T g' :=
    hi.1 (Over.mk g')
  let hx : (inclFibre (F := (tautologicalCurve Y n β).1) T g').obj x' ≅ z0 :=
    eqToIso (congrArg (fun F => F.obj x') hiU.symm) ≪≫ hx'
  let eu' : (E.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g').obj x') ≅
        ULiftHom.objUp.{1,1} u :=
    (E.app ⟨op T⟩).toFunctor.mapIso hx ≪≫ ez0
  let eu'Down : @Iso (X.toSchPseudofunctor.obj ⟨op T⟩) _
      (ULiftHom.objDown.{1,1}
        ((E.app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) T g').obj x')))
      (ULiftHom.objDown.{1,1} (ULiftHom.objUp.{1,1} u)) :=
    { hom := eu'.hom.down
      inv := eu'.inv.down
      hom_inv_id := congrArg ULift.down eu'.hom_inv_id
      inv_hom_id := congrArg ULift.down eu'.inv_hom_id }
  let compIso : (inclFibre (F := M₀) T g').obj (ULiftHom.objDown.{1,1} x'.fst) ≅
      (inclFibre (F := M₀) T g).obj η :=
    (projIso (Over.mk g') x').symm ≪≫
      (π0.app ⟨op T⟩).toFunctor.mapIso eu'Down ≪≫ α.symm
  have hg : g' = g := eq_of_inclFibre_iso compIso
  subst hg
  have : (inclFibre (F := M₀) T g').Full := inclFibre_full T g'
  have : (inclFibre (F := M₀) T g').Faithful := inclFibre_faithful T g'
  let φ : @Iso (M₀.obj ⟨op (Over.mk g')⟩) _
      (ULiftHom.objDown.{1,1} x'.fst) η :=
    (Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := M₀) T g')).preimageIso compIso
  refine ⟨x', eu', φ, ?_⟩
  have hφ : (inclFibre (F := M₀) T g').map φ.hom = compIso.hom :=
    Functor.map_preimage (inclFibre (F := M₀) T g') compIso.hom
  rw [hφ]
  simp only [compIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.hom_inv_id_assoc]
  rfl

/-- Given a fibrewise slice equivalence `E`, a projection `π0`, and a natural family of
projection comparison isomorphisms `projIso`, any two lifts of a fibre object `η` with an
isomorphism `α` to `π0 u` determine the same scheme-level section of the curve of `η`. -/
theorem qrrFlowGRRLiftUnique
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (X : StackInGroupoids.{0})
    (E : sliceExtension (tautologicalCurve Y n β).1 ⟶ X.toSchPseudofunctor.comp catULift.{1})
    (he : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      X.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((E.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
          (π0.app ⟨op T.left⟩).toFunctor.map
            ((E.app ⟨op T.left⟩).toFunctor.map
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
            (projIso T y).hom =
            (projIso T x).hom ≫
              (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (u : X.toSchPseudofunctor.obj ⟨op T⟩)
    (α : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η ≅
        (π0.app ⟨op T⟩).toFunctor.obj u)
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu : (E.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
    (φ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x.fst) η)
    (hcomm : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
        (projIso (Over.mk g) x).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ.hom)
    (x₀ : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu₀ : (E.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₀) ≅ ULiftHom.objUp.{1,1} u)
    (φ₀ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x₀.fst) η)
    (hcomm₀ : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu₀.hom.down ≫ α.inv =
        (projIso (Over.mk g) x₀).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ₀.hom) :
    letI := degreeStableMapProperty_isClosed Y n β
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.hom.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (x₀.snd.val.section_.hom ≫ x₀.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ₀.hom.hom.iso.hom.hom.curve.hom := by
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  haveI : (E.app ⟨op T⟩).toFunctor.IsEquivalence := he T
  haveI : (inclFibre (F := (tautologicalCurve Y n β).1) T g).Full := inclFibre_full T g
  haveI : (inclFibre (F := (tautologicalCurve Y n β).1) T g).Faithful := inclFibre_faithful T g
  haveI : (inclFibre (F := M₀) T g).Full := inclFibre_full T g
  haveI : (inclFibre (F := M₀) T g).Faithful := inclFibre_faithful T g
  let e1 : (E.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₀) ≅
      (E.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) := eu₀ ≪≫ eu.symm
  let ψ1 : (inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₀ ⟶
      (inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x :=
    (E.app ⟨op T⟩).toFunctor.preimage e1.hom
  let ψ : x₀ ⟶ x := (inclFibre (F := (tautologicalCurve Y n β).1) T g).preimage ψ1
  have hψ_eU : (E.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map ψ) = e1.hom := by
    rw [Functor.map_preimage, Functor.map_preimage]
  have hnatψ := hnat (Over.mk g) ψ
  have hfst : ψ.fst.down ≫ φ.hom = φ₀.hom := by
    apply (inclFibre (F := M₀) T g).map_injective
    rw [Functor.map_comp]
    apply (cancel_epi (projIso (Over.mk g) x₀).hom).mp
    erw [← Category.assoc, ← hnatψ, Category.assoc, ← hcomm, hψ_eU]
    change (π0.app ⟨op T⟩).toFunctor.map (eu₀.hom.down ≫ eu.inv.down) ≫
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv = _
    rw [Functor.map_comp]
    rw [Category.assoc]
    rw [← Category.assoc ((π0.app ⟨op T⟩).toFunctor.map eu.inv.down)
      ((π0.app ⟨op T⟩).toFunctor.map eu.hom.down) α.inv]
    have hinv : eu.inv.down ≫ eu.hom.down = 𝟙 _ := congrArg ULift.down eu.inv_hom_id
    rw [← Functor.map_comp, hinv, CategoryTheory.Functor.map_id, Category.id_comp, hcomm₀]
  have hcurve : ψ.fst.down.hom.iso.hom.hom.curve.hom ≫
      φ.hom.hom.iso.hom.hom.curve.hom =
      φ₀.hom.hom.iso.hom.hom.curve.hom := by
    rw [← hfst]; rfl
  have hsec := (tautologicalCurve_section_spec Y n β).2.1 (Over.mk g) x₀ x ψ
  have hsec' : yoneda.preimage (x₀.snd.val.section_.hom ≫
        x₀.iso.inv.hom.iso.hom.1.left.hom) ≫
        ψ.fst.down.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (x.snd.val.section_.hom ≫
        x.iso.inv.hom.iso.hom.1.left.hom) := hsec
  rw [← hsec', Category.assoc, hcurve]

/-- Base-change compatibility of the scheme-level section associated to a presented point of the
tautological curve, given a pulled-back lifted triple `(x', eu', φ')`. -/
theorem qrrFlowGRRPointPullback
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (X : StackInGroupoids.{0})
    (E : sliceExtension (tautologicalCurve Y n β).1 ⟶ X.toSchPseudofunctor.comp catULift.{1})
    (he : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      X.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((E.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((E.app ⟨op T.left⟩).toFunctor.map
            ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫ (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (u' : X.toSchPseudofunctor.obj ⟨op V⟩)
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
    (euV : (E.app ⟨op V⟩).toFunctor.obj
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
      (E.app ⟨op V⟩).toFunctor.obj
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
  have huniq := qrrFlowGRRLiftUnique X E he π0 projIso hnat V (f ≫ g) η' u' α'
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
/-- Unique arrow lifting in `X` from a section-preserving morphism of stable maps. -/
theorem qrrFlowGRRPointArrows
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (X : StackInGroupoids.{0})
    (E : sliceExtension (tautologicalCurve Y n β).1 ⟶ X.toSchPseudofunctor.comp catULift.{1})
    (he : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      X.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((E.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
        (π0.app ⟨op T.left⟩).toFunctor.map
          ((E.app ⟨op T.left⟩).toFunctor.map
            ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
          (projIso T y).hom =
          (projIso T x).hom ≫ (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η₁ η₂ : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (θ : η₁ ⟶ η₂)
    (u₁ u₂ : X.toSchPseudofunctor.obj ⟨op T⟩)
    (α₁ : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
    (α₂ : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂)
    (x₁ : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu₁ : (E.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₁) ≅ ULiftHom.objUp.{1,1} u₁)
    (φ₁ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x₁.fst) η₁)
    (hcomm₁ : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down ≫ α₁.inv =
        (projIso (Over.mk g) x₁).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ₁.hom)
    (x₂ : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu₂ : (E.app ⟨op T⟩).toFunctor.obj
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
  have : (E.app ⟨op T⟩).toFunctor.IsEquivalence := he T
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
    (eu₁.inv ≫ (E.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ) ≫ eu₂.hom).down
  have hdownU : ∀ {a b c : ULiftHom.{1} (X.toSchPseudofunctor.obj ⟨op T⟩)}
      (k₁ : a ⟶ b) (k₂ : b ⟶ c), (k₁ ≫ k₂).down = k₁.down ≫ k₂.down := fun _ _ => rfl
  have hψ_spec : (inclFibre (F := M₀) T g).map θ ≫ α₂.hom =
      α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ := by
    have h1 : (π0.app ⟨op T⟩).toFunctor.map eu₁.hom.down ≫
        (π0.app ⟨op T⟩).toFunctor.map ψ ≫ α₂.inv =
        (π0.app ⟨op T⟩).toFunctor.map
          ((E.app ⟨op T⟩).toFunctor.map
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
    have : IsGroupoid (X.toSchPseudofunctor.obj ⟨op T⟩) := X.isGroupoid T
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
  let eψ' : (E.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₁) ⟶
      (E.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₂) :=
    eu₁.hom ≫ ULift.up ψ' ≫ eu₂.inv
  let γ' : x₁ ⟶ x₂ :=
    (inclFibre (F := (tautologicalCurve Y n β).1) T g).preimage
      ((E.app ⟨op T⟩).toFunctor.preimage eψ')
  have hγ'_eU : (E.app ⟨op T⟩).toFunctor.map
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
  have heq_eU : eψ' = (E.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ) := by
    rw [← hγγ', hγ'_eU]
  have heq_up : ULift.up ψ' = eu₁.inv ≫ (E.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map γ) ≫ eu₂.hom := by
    rw [← heq_eU]
    simp only [eψ', Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg ULift.down heq_up

end HodgeAtoms.Stack
