module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- Given a marked cotangent presentation `p`, a projection `π0` and fibrewise projection
comparison isomorphisms `projIso` over every test base and tautological-curve object, every object
`u` of the presented curve stack over `T` with an isomorphism `α` from the fibre of a stable map
`η` over `Over.mk g` to `π0 u` lifts to a tautological-curve object `x` over `Over.mk g` with an
isomorphism `eu` to `u` and an isomorphism `φ` of underlying stable maps, compatible with `α` and
`projIso`. -/
theorem markedCotangent_lift_over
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
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
    (α : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η ≅
        (π0.app ⟨op T⟩).toFunctor.obj u) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
      (eu : (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
      (φ : @Iso (M₀.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x.fst) η),
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
        (projIso (Over.mk g) x).hom ≫ (inclFibre (F := M₀) T g).map φ.hom := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  have : (p.eU.app ⟨op T⟩).toFunctor.IsEquivalence := p.eU_isEquivalence T
  let z0 := Functor.objPreimage (p.eU.app ⟨op T⟩).toFunctor (ULiftHom.objUp.{1,1} u)
  let ez0 : (p.eU.app ⟨op T⟩).toFunctor.obj z0 ≅ ULiftHom.objUp.{1,1} u :=
    Functor.objObjPreimageIso (p.eU.app ⟨op T⟩).toFunctor (ULiftHom.objUp.{1,1} u)
  obtain ⟨g', x', ⟨hx'⟩⟩ :=
    exists_sliceLift_of_isSliceInclusion p.isSliceInclusion_iU z0
  have hiU : (p.iU.app ⟨op (Over.mk g')⟩).toFunctor =
      inclFibre (F := (tautologicalCurve Y n β).1) T g' :=
    p.isSliceInclusion_iU.1 (Over.mk g')
  let hx : (inclFibre (F := (tautologicalCurve Y n β).1) T g').obj x' ≅ z0 :=
    eqToIso (congrArg (fun F => F.obj x') hiU.symm) ≪≫ hx'
  let eu' : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g').obj x') ≅
        ULiftHom.objUp.{1,1} u :=
    (p.eU.app ⟨op T⟩).toFunctor.mapIso hx ≪≫ ez0
  let eu'Down : @Iso (p.U.toSchPseudofunctor.obj ⟨op T⟩) _
      (ULiftHom.objDown.{1,1}
        ((p.eU.app ⟨op T⟩).toFunctor.obj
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

end HodgeAtoms.Stack
