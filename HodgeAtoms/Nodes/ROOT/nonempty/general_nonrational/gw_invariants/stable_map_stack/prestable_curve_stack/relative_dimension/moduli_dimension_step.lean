module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.three_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.prestable_pure_dimensional_one
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.open_local_dimension_transport
import StacksFrontier.AlgebraicGeometry.Quot.CurvesStableOpenOfDualizing
import StacksFrontier.AlgebraicGeometry.Quot.StableLocusOpenSchemes
import StacksFrontier.Topology.Dimension.Equidimensional
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.PureDimension
import TauCeti.Topology.KrullDimension.ClosedCover
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The second projection from the pullback of the identity along any morphism is an
isomorphism. -/
@[blueprint "HodgeAtoms.Stack.isIso_pullback_snd_id"]
theorem isIso_pullback_snd_id {A : Scheme.{u}} {B0 : Scheme.{u}} (g : A ⟶ B0) :
    IsIso (pullback.snd (𝟙 B0) g) := by
  let hinv : A ⟶ pullback (𝟙 B0) g := pullback.lift g (𝟙 A) (by simp)
  refine ⟨hinv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      simpa using (pullback.condition (f := 𝟙 B0) (g := g)).symm
    · rw [Category.assoc, pullback.lift_snd]
      simp
  · exact pullback.lift_snd _ _ _

/-- The dimension step for a universal prestable curve: if the local Krull dimension of every
point of the base equals `d`, then the local Krull dimension of every point of the total space
of a prestable marked family over the base equals `d + 1`. The family is flat and locally of
finite presentation with fibres of pure dimension one, so the flat local dimension formula
applies. -/
@[blueprint "HodgeAtoms.Stack.pointedPrestableFamily_topologicalKrullDimAt"]
theorem pointedPrestableFamily_topologicalKrullDimAt {X : Scheme.{u}} [IsLocallyNoetherian X]
    {r : ℕ} (C : PointedPrestableFamily X r) (d : ℕ)
    (hdim : ∀ y : X, TauCeti.topologicalKrullDimAt X y = ((d : ℕ∞) : WithBot ℕ∞)) :
    ∀ z : C.total, TauCeti.topologicalKrullDimAt C.total z
      = (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  haveI : LocallyOfFiniteType C.toBase := inferInstance
  haveI : IsLocallyNoetherian C.total :=
    LocallyOfFiniteType.isLocallyNoetherian C.toBase
  have hflat : Flat C.toBase := inferInstance
  have hlft : LocallyOfFiniteType C.toBase := inferInstance
  have hfiber : ∀ z : (⊤ : C.total.Opens),
      let K := X.residueField (C.toBase z)
      let s : Spec K ⟶ X := X.fromSpecResidueField (C.toBase z)
      let P := pullback C.toBase s
      let z_y : P :=
        pullback.lift (C.total.fromSpecResidueField z) (Spec.map (C.toBase.residueFieldMap z))
          (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField C.toBase z).symm)
          (default : Spec (C.total.residueField z))
      TauCeti.topologicalKrullDimAt P z_y = ((1 : ℕ∞) : WithBot ℕ∞) := by
    intro z
    let K := X.residueField (C.toBase z)
    let s : Spec K ⟶ X := X.fromSpecResidueField (C.toBase z)
    let P := pullback C.toBase s
    let z_y : P :=
      pullback.lift (C.total.fromSpecResidueField z) (Spec.map (C.toBase.residueFieldMap z))
        (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField C.toBase z).symm)
        (default : Spec (C.total.residueField z))
    show TauCeti.topologicalKrullDimAt P z_y = ((1 : ℕ∞) : WithBot ℕ∞)
    haveI hpst : PrestableFamily (pullback.snd C.toBase s) :=
      TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd C.toBase s
    letI : P.Over (Spec (.of K)) := ⟨pullback.snd C.toBase s⟩
    haveI hlftP : LocallyOfFiniteType (P ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd C.toBase s))
    have hpure : TauCeti.IsPureDimensional 1 P :=
      prestableFamily_isPureDimensional_one (pullback.snd C.toBase s) (hpst := hpst)
    have h1 :=
      TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional K hpure z_y
    simpa using h1
  intro z
  have hstep : TauCeti.topologicalKrullDimAt C.total z
      = ((d : ℕ∞) : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) := by
    have h0 := flat_local_dimension_formula_on_open
      C.total X (LocallyOfFiniteType.isLocallyNoetherian C.toBase)
      (inferInstance : IsLocallyNoetherian X)
      C.toBase hflat hlft (⊤ : C.total.Opens) 1 hfiber ⟨z, trivial⟩
    rw [← HodgeAtoms.SmoothArtin.open_local_dimension_transport
      (⊤ : C.total.Opens) ⟨z, trivial⟩] at h0
    have h0' : TauCeti.topologicalKrullDimAt C.total z
        = TauCeti.topologicalKrullDimAt X (C.toBase z) + ((1 : ℕ∞) : WithBot ℕ∞) := h0
    rw [hdim (C.toBase z)] at h0'
    exact h0'
  have h3 : (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
      = ((d : ℕ∞) : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) := by
    push_cast
    rfl
  rw [h3]
  exact hstep

/-- A scheme over an algebraically closed field carrying a universal stable genus-zero
three-pointed curve is terminal in `Over (Spec K)`: every scheme over `K` receives exactly
one morphism to it, by the uniqueness of the classifying map and of the isomorphism with the
projective line carrying the markings to `0, 1, ∞`. Its structure map is therefore an
isomorphism. -/
@[blueprint "HodgeAtoms.Stack.universalStableMarkedCurve_three_hom_isIso"]
theorem universalStableMarkedCurve_three_hom_isIso {K : Type u} [Field K] [IsAlgClosed K]
    {M : Over (Spec (CommRingCat.of K))} (U : universalStableMarkedCurve M 3) :
    IsIso M.hom := by
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  haveI hq_iso : ∀ {V : Scheme.{u}} (g : V ⟶ S), IsIso (pullback.snd (𝟙 S) g) :=
    fun g => isIso_pullback_snd_id g
  have hgenus3 : GenusZero (projectiveLineThreePointFamily K).toBase :=
    genusZero_projectiveLineThreePointFamily K
  have hObj : ∀ T : Over S,
      Nonempty ((stableMapSlicePseudofunctor (𝟙 S) 3).obj ⟨op T⟩) := by
    intro T
    let M0 : Over S := Over.mk (𝟙 S)
    let a0 : T ⟶ M0 := Over.homMk T.hom (Category.comp_id _)
    let σ0 : S ⟶ pullback (𝟙 S) (𝟙 S) := pullback.lift (𝟙 S) (𝟙 S) (by simp)
    let F0 : PrestableMap (pullback.snd (𝟙 S) (𝟙 S)) 3 :=
      PrestableMap.const (projectiveLineThreePointFamily K) σ0 (pullback.lift_snd _ _ _)
    have hF0stable : F0.IsStableMap := by
      show (PrestableMap.const (projectiveLineThreePointFamily K) σ0
        (pullback.lift_snd _ _ _)).IsStableMap
      rw [PrestableMap.isStableMap_const_iff]
      intro Ω _ _ x
      simpa using dualGraph_isStable_pullback_three (A := K) (𝟙 S) Ω x
    exact ⟨((stableMapSlicePseudofunctor (𝟙 S) 3).map a0.op.toLoc).toFunctor.obj
      ⟨⟨⟨F0, hgenus3⟩⟩, hF0stable⟩⟩
  have hUnique : ∀ T : Over S, Unique (T ⟶ M) := by
    intro T
    have hU : Nonempty (Unique (T ⟶ M)) := by
      obtain ⟨v⟩ := hObj T
      obtain ⟨a, -, ha⟩ := U.existsUnique_classifyingMap T v
      refine ⟨⟨⟨a⟩, fun b => ha b ?_⟩⟩
      haveI hqT : IsIso (pullback.snd (𝟙 S) T.hom) := hq_iso T.hom
      let w : (stableMapSlicePseudofunctor (𝟙 S) 3).obj ⟨op T⟩ :=
        ((stableMapSlicePseudofunctor (𝟙 S) 3).map b.op.toLoc).toFunctor.obj U.family
      obtain ⟨e⟩ := nonempty_iso_of_isIso_target_gen (A := K) T.hom v.obj.of.obj w.obj.of.obj
        v.obj.of.property (stableMapObjectProperty_prop_iff.mp v.property)
        w.obj.of.property (stableMapObjectProperty_prop_iff.mp w.property)
      exact ⟨ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _ e))⟩
    exact (hU).some
  have hTerm : IsTerminal M := by
    have := hUnique
    exact IsTerminal.ofUnique M
  let e := hTerm.uniqueUpToIso Over.mkIdTerminal
  have heq : M.hom = ((Over.forget S).mapIso e).hom :=
    (Over.w e.hom).symm.trans (Category.comp_id _)
  rw [heq]
  infer_instance

end HodgeAtoms.Stack
