module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization_public.fromGenericPointScheme_quasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import TauCeti.RingTheory.Nagata

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- The irreducible components of the scheme-theoretic fiber. -/
noncomputable def complexFiberComponents (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) : Type :=
  irreducibleComponents (pullback ξ.of.obj.curve.toBase s.left : Scheme)

/-- Finiteness of the component set. -/
noncomputable instance complexFiberComponentsFintype (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) :
    Fintype (complexFiberComponents Y n ξ s) := by
  let π := ξ.of.obj.curve.toBase
  let s₀ : B ⟶ S.left := s.left
  let D := pullback π s₀
  let ρ : D ⟶ B := pullback.snd π s₀
  haveI : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  haveI : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀))
  haveI : IsProper ρ := inferInstance
  letI : D.Over B := ⟨ρ⟩
  haveI : IsProper (D ↘ B) := by
    change IsProper ρ
    infer_instance
  haveI : Subsingleton B := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  haveI : Nonempty B := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  haveI : ConnectedSpace D := GeometricallyConnected.connectedSpace_of_subsingleton (f := ρ)
  haveI : Nonempty D := inferInstance
  have hn := prestableFamily_geometricFiber_nodal π ℂ s₀
  haveI : IsReduced D := hn.1
  haveI : IsLocallyNoetherian B := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  haveI : CompactSpace B := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  haveI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  haveI : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  haveI : IsNoetherian D := {}
  have hF : Finite (complexFiberComponents Y n ξ s) :=
    finite_irreducibleComponents_of_isNoetherian
  exact Fintype.ofFinite (complexFiberComponents Y n ξ s)

end HodgeAtoms

end

/-! The fiber curve, its normalization along generic points, explicit projective-line
parametrizations of its components, the one chosen parametrization, and the fiber family.
Definition bodies below are not exposed: other files use the stated lemmas. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- The scheme-theoretic fiber of a genus-zero marked map at a complex point is Noetherian. -/
instance complexFiberCurve_isNoetherian (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) :
    IsNoetherian (pullback ξ.of.obj.curve.toBase s.left) := by
  let π := ξ.of.obj.curve.toBase
  let s₀ : B ⟶ S.left := s.left
  let D : Scheme := pullback π s₀
  let ρ : D ⟶ B := pullback.snd π s₀
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀))
  have : IsLocallyNoetherian B := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  have : CompactSpace B := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  exact {}

/-- The map from the generic-point scheme of the fiber curve is quasi-compact. -/
instance complexFiberGenericPoint_quasiCompact (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) :
    QuasiCompact (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme :=
  fromGenericPointScheme_quasiCompact _

/-- The map from the generic-point scheme of the fiber curve is quasi-separated. -/
instance complexFiberGenericPoint_quasiSeparated (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) :
    QuasiSeparated (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme :=
  fromGenericPointScheme_quasiSeparated _

/-- The normalization of the fiber curve along its generic points is Noetherian. -/
instance complexFiberNormalization_isNoetherian (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) :
    IsNoetherian (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization := by
  let π := ξ.of.obj.curve.toBase
  let s₀ : B ⟶ S.left := s.left
  let D : Scheme := pullback π s₀
  let ρ : D ⟶ B := pullback.snd π s₀
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀))
  have : IsProper ρ := inferInstance
  have hn := prestableFamily_geometricFiber_nodal π ℂ s₀
  have : IsReduced D := hn.1
  obtain ⟨_, _, hN, -⟩ := generic_point_normalization_geometry ℂ D ρ hn.2.1
  exact hN

/-- Explicit projective-line parametrizations of the components of the fiber curve of `ξ` at
`s`: for each irreducible component `v` of the fiber curve, an irreducible component of the
normalization (along generic points) whose image has closure `v`, and an isomorphism over
`Spec ℂ` from `P^1` to the open piece of the normalization belonging to that component. -/
structure ComplexFiberParametrization (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) : Type where
  /-- The normalized component lying over each fiber component. -/
  component : complexFiberComponents Y n ξ s →
    Set (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization
  component_mem : ∀ v, component v ∈
    irreducibleComponents (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization
  closure_image : ∀ v, closure
    ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ''
      component v) = v.1
  /-- The isomorphism of `P^1` with the normalized component. -/
  iso : ∀ v, ℙ(Fin 2; B) ≅
    ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
      (component v)).toScheme
  iso_over : ∀ v, (iso v).hom ≫
    ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
      (component v)).ι ≫
    (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
      pullback.snd ξ.of.obj.curve.toBase s.left = ProjectiveSpace.toBase (Fin 2) B

/-- The components chosen by the parametrization index the entire normalization once
each, since taking the closure of the image is a bijection of components. -/
theorem ComplexFiberParametrization.bijective_component
    {Y S : Over B} {n : ℕ} {ξ : Stack.MarkedMapObject Y.hom S.hom n} {s : ComplexPoint S}
    (p : ComplexFiberParametrization Y n ξ s)
    (h : Set.BijOn (fun Z => closure
        ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization '' Z))
      (irreducibleComponents (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization)
      (irreducibleComponents (pullback ξ.of.obj.curve.toBase s.left : Scheme))) :
    Function.Bijective (fun v => (⟨p.component v, p.component_mem v⟩ :
      irreducibleComponents (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization)) := by
  constructor
  · intro v w hvw
    have hcomp : p.component v = p.component w := congrArg Subtype.val hvw
    apply Subtype.ext
    rw [← p.closure_image v, ← p.closure_image w, hcomp]
  · intro Z
    let v : complexFiberComponents Y n ξ s := ⟨_, h.mapsTo Z.property⟩
    refine ⟨v, Subtype.ext (h.injOn (p.component_mem v) Z.property ?_)⟩
    exact p.closure_image v

end HodgeAtoms
