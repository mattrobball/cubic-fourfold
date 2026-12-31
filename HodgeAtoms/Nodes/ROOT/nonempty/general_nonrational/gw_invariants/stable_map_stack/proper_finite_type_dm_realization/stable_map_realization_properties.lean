module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.stack_valuative_criteria
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.dvr_lifting_iff
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.component_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_algebraic
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Hironaka.AnalyticSpace.KSpace

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Each fibre of the realization is the full groupoid of stable families of the given
class. The geometric stabilizers and valuative criteria apply to this same stack. -/
@[blueprint "stable_map_realization_properties"]
theorem stableMapDMRealization_properties (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapDMRealization Y n β
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    (∀ (T : Scheme.{0}) (g : T ⟶ Base),
      let i := inclFibre (F := K) T g
      Nonempty i.FullyFaithful ∧ ∀ x : X.X.toSchPseudofunctor.obj ⟨op T⟩,
        X.str x = g ↔ ∃ v, i.obj v = x) ∧
    IsAlgebraicStack X.X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
    dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsProperStack X := by
  intro X F both K
  have fibres (T : Scheme.{0}) (g : T ⟶ Base) :
      Nonempty (inclFibre (F := K) T g).FullyFaithful ∧
      ∀ x : X.X.toSchPseudofunctor.obj ⟨op T⟩, X.str x = g ↔
        ∃ v, (inclFibre (F := K) T g).obj v = x := by
    refine ⟨⟨Functor.FullyFaithful.ofFullyFaithful _⟩, ?_⟩
    intro x
    change SliceExtension.g x = g ↔ _
    constructor
    · rintro rfl
      exact ⟨_, SliceExtension.mk_eta x⟩
    · rintro ⟨v, rfl⟩
      rfl
  obtain ⟨hArtin, hft, hΔ⟩ := HilbertGraph.homologicalDegreeComponent_algebraic.{0} Y n β
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
  have hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X :=
    stableMapComponent_deligneMumford.{0} Y n β
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
  have hFin :=
    stableMapComponent_finiteDiagonal.{0} Y n β
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack X := by
    refine ⟨hArtin, ?_⟩
    intro T a b _ R
    obtain ⟨Q, hQ⟩ := hFin T a b
    have hProper : IsProperHom Q.isomToBase := by
      let idT := 𝟙 (yoneda.obj T)
      let f := hQ.rep.snd idT
      have : IsFinite f := hQ.property_snd idT
      have := (hQ.rep.isPullback idT).isIso_fst_of_isIso
      let e := asIso (hQ.rep.fst idT)
      have he : e.hom ≫ Q.isomToBase = yoneda.map f := by
        simpa [e, f, idT] using hQ.rep.w idT
      exact (isProperHom_iff_of_iso e he).1
        ((scheme_agreement f).2.2.2.2.2.2.2.2.2 inferInstance)
    have hComparison : ∃ e : Q.isomSpace ≅ R.isomSpace,
        e.hom ≫ R.isomToBase = Q.isomToBase := by
      have objIso (P P' : SpaceRep a b) (S : Scheme.{0}ᵒᵖ) (x : P.space.obj S) :
          Nonempty (P'.objOf (P'.pointOf (P.objOf x)) ≅ P.objOf x) :=
        (P'.pointOf_eq_iff).1 (P'.pointOf_objOf _)
      let e : Q.space ≅ R.space := NatIso.ofComponents
        (fun S => Equiv.toIso
          { toFun := fun x => R.pointOf (Q.objOf x)
            invFun := fun y => Q.pointOf (R.objOf y)
            left_inv := fun x => ((Q.pointOf_eq_iff).2 (objIso Q R S x)).trans (Q.pointOf_objOf x)
            right_inv := fun y => ((R.pointOf_eq_iff).2 (objIso R Q S y)).trans (R.pointOf_objOf y) })
        (by
          intro S S' v
          ext x
          change R.pointOf (Q.objOf (Q.space.map v x)) = R.space.map v (R.pointOf (Q.objOf x))
          exact ((R.pointOf_eq_iff).2 ⟨(Q.naturality v).app ⟨⟨x⟩⟩⟩).trans
            (R.pointOf_restrict v (Q.objOf x)))
      have hSource : e.hom ≫ R.toSource = Q.toSource := by
        ext S x
        change R.toSource.app S (R.pointOf (Q.objOf x)) = Q.toSource.app S x
        rw [R.toSource_app, Q.toSource_app]
        obtain ⟨i⟩ := objIso Q R S x
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) i.hom.fst
      have hBase : e.hom ≫ R.toBase = Q.toBase := by
        ext S x
        change R.toBase.app S (R.pointOf (Q.objOf x)) = Q.toBase.app S x
        rw [R.toBase_app, Q.toBase_app]
        obtain ⟨i⟩ := objIso Q R S x
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) i.hom.snd
      let d := parallelPairIso Q.toSource Q.toBase R.toSource R.toBase e (Iso.refl _)
        (by simpa using hSource.symm) (by simpa using hBase.symm)
      refine ⟨HasLimit.isoOfNatIso d, ?_⟩
      have hι : (HasLimit.isoOfNatIso d).hom ≫ equalizer.ι R.toSource R.toBase =
          equalizer.ι Q.toSource Q.toBase ≫ e.hom :=
        HasLimit.isoOfNatIso_hom_π d WalkingParallelPair.zero
      rw [R.isomToBase_eq, Q.isomToBase_eq]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ R.toBase) hι).trans
          ((Category.assoc _ _ _).trans (congrArg (equalizer.ι Q.toSource Q.toBase ≫ ·) hBase)))
    obtain ⟨e, he⟩ := hComparison
    exact (isProperHom_iff_of_iso e he).1 hProper
  have hClosed : dmFiniteTypeProperStacks.IsUniversallyClosedStack X := by
    apply (universallyClosed_iff_valuative_existence X hDM hft hΔ).2
    apply (X.dvrLiftingAfterExtension_iff).2
    intro R _ _ _ K₀ _ _ _ sR x hx
    let : Algebra ℂ R := (Spec.preimage sR).hom.toAlgebra
    let sR₀ := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    have hsR : sR₀ = sR := Spec.map_preimage sR
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K₀))
    let sK := j ≫ sR₀
    have hx₀ : X.str x = sK := hx.trans (congrArg (j ≫ ·) hsR.symm)
    obtain ⟨ξ, rfl⟩ := ((fibres _ sK).2 x).1 hx₀
    let stable := stableMapObjectProperty Y.structureMap n
    have : stable.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.structureMap n
    let ζ : stable.Obj ⟨op (Over.mk sK)⟩ := ⟨ξ.obj, ξ.property.stable⟩
    have hReduction := stableMap_stable_reduction Y n R K₀
    rw [stableMapSlicePseudofunctor.eq_def] at hReduction
    obtain ⟨E, ζ', ⟨e⟩⟩ := hReduction ζ
    let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
    let j' := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
    let k := Spec.map (CommRingCat.ofHom (algebraMap K₀ E.extensionField))
    let sR' := r ≫ sR₀
    let sK' := k ≫ sK
    let a : Over.mk sK' ⟶ Over.mk sK := Over.homMk k rfl
    let b : Over.mk sK' ⟶ Over.mk sR' := Over.homMk j' (by
      dsimp [sK', sK, sR', k, j, j', r]
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq])
    change stable.Obj ⟨op (Over.mk sR')⟩ at ζ'
    have eMarked : (F.map b.op.toLoc).toFunctor.obj ζ'.obj ≅
        (F.map a.op.toLoc).toFunctor.obj ξ.obj :=
      (stable.prop ⟨op (Over.mk sK')⟩).ι.mapIso e
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    obtain ⟨hPull, hIso, _, _⟩ :=
      (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 β
    have := hPull
    have := hIso
    have hGeneric : degree.prop ⟨op (Over.mk sK')⟩ ((F.map b.op.toLoc).toFunctor.obj ζ'.obj) :=
      CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso eMarked.symm
        (degree.map_obj ξ.property.degree a.op.toLoc)
    let U := markedMapDescendedDegreeOpen Y.structureMap n (Over.mk sR') ζ'.obj β
    obtain ⟨hClopen, _, _, _, hBaseChange, _⟩ :=
      (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).2.2 (Over.mk sR') ζ'.obj
    let D := Over.mk (U.ι ≫ sR')
    let i : D ⟶ Over.mk sR' := Over.homMk U.ι rfl
    obtain ⟨lift, hLift, _⟩ := ((hBaseChange _ b).2 β).1 hGeneric
    have hι : lift.left ≫ U.ι = b.left :=
      congrArg (fun g : Over.mk sK' ⟶ Over.mk sR' => g.left) hLift
    have hU : U = ⊤ := by
      have : IsClosedImmersion U.ι := (hClopen β).2.1
      have hClosedU : IsClosed (↑U : Set (Over.mk sR').left) := by
        rw [← U.range_ι]
        exact U.ι.isClosedEmbedding.isClosed_range
      have : PreconnectedSpace (Over.mk sR').left :=
        inferInstanceAs (PreconnectedSpace (Spec (CommRingCat.of E.localRing)))
      obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of E.extensionField)) := inferInstance
      have hp : b.left p ∈ (↑U : Set (Over.mk sR').left) := by
        rw [← U.range_ι, ← hι]
        exact ⟨lift.left p, rfl⟩
      exact SetLike.coe_injective
        (IsClopen.eq_univ ⟨hClosedU, U.isOpen⟩ ⟨b.left p, hp⟩)
    have : IsIso U.ι := by
      rw [hU]
      exact (Over.mk sR').left.topIso.isIso_hom
    let eU : D ≅ Over.mk sR' := Over.isoMk (asIso U.ι) rfl
    have : IsIso i := eU.isIso_hom
    have hDegree : degree.prop ⟨op (Over.mk sR')⟩ ζ'.obj := by
      have hId := ((hBaseChange _ (𝟙 (Over.mk sR'))).2 β).2
        ⟨inv i, IsIso.inv_hom_id i,
          fun l hl => (cancel_mono i).1 (hl.trans (IsIso.inv_hom_id i).symm)⟩
      exact CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        ((Cat.Hom.toNatIso (F.mapId ⟨op (Over.mk sR')⟩)).app ζ'.obj) hId
    let ξ' : K.obj ⟨op (Over.mk sR')⟩ := (⟨ζ'.obj, ⟨hDegree, ζ'.property⟩⟩ : both.Obj _)
    have eComponent : (K.map b.op.toLoc).toFunctor.obj ξ' ≅
        (K.map a.op.toLoc).toFunctor.obj ξ :=
      (both.prop ⟨op (Over.mk sK')⟩).fullyFaithfulι.preimageIso eMarked
    refine ⟨E.extensionField, inferInstance, inferInstance, E.localRing,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (inclFibre (F := K) _ sR').obj ξ', (((fibres _ sR').2 _).2 ⟨ξ', rfl⟩).trans
        (congrArg (r ≫ ·) hsR), ?_⟩
    exact ⟨(isoP b ξ').symm ≪≫ (inclFibre (F := K) _ sK').mapIso eComponent ≪≫ isoP a ξ⟩
  exact ⟨fibres, hArtin, hft, hDM, hSep, hft, hSep, hClosed⟩

end HodgeAtoms.Stack
