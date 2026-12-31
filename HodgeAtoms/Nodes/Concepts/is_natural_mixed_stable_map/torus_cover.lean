module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_cover
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.connected_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.sliceExtension_isPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_prestack
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.AlgebraicGeometry.Geometrically.Connected

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false





/-- Stable maps over an arbitrary base have prestack descent over schemes. -/
theorem stableMapSliceExtension_groupoid_prestack {B : Scheme.{0}} (Z : Over B) (n : ℕ) :
    let K := stableMapSlicePseudofunctor Z.hom n
    (∀ V : Scheme.{0}, IsGroupoid ((sliceExtension K).obj ⟨op V⟩)) ∧
    (sliceExtension K).IsPrestack Scheme.fppfTopology := by
  intro K
  let := stableMapObjectProperty_isClosed Z.hom n
  have hg (V : (Over B)ᵒᵖ) : IsGroupoid (K.obj ⟨V⟩) := by
    let Q := stableMapObjectProperty Z.hom n
    have hFull := CategoryTheory.ObjectProperty.fullyFaithfulι (Q.prop ⟨V⟩)
    refine @isGroupoid_of_reflects_iso _ _ _ _ (Q.prop ⟨V⟩).ι hFull.reflectsIsomorphisms ?_
    change IsGroupoid (MarkedMapObject Z.hom V.unop.hom n)
    infer_instance
  exact ⟨sliceExtension_isGroupoid hg, sliceExtension_isPrestack K Scheme.fppfTopology
    (HilbertGraph.stableMapSliceIsPrestack Z.hom n)⟩

universe u

/-- The good pair torsor has geometrically connected fibres. -/
theorem torusPair_principal_geometricallyConnected {K : Type u} [Field K]
    {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := K) r v d) :
    GeometricallyConnected a.pair.torsorObject.π.left := by
  let Tor := (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
  have : GeometricallyConnected Tor.hom := by
    have : ConnectedSpace Tor.left := by
      change ConnectedSpace (TauCeti.DiagonalizableGroup.groupScheme K
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).X.left
      rw [TauCeti.DiagonalizableGroup.groupScheme_def]
      have : IsDomain (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
        NoZeroDivisors.to_isDomain _
      change ConnectedSpace (PrimeSpectrum
        (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))
      infer_instance
    let s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Tor := 1
    exact TauCeti.geometricallyConnected_of_section (s := s.left) (Over.w s)
  let X := a.pair.torsorObject
  let := X.act
  have : IsFppfGTorsor (G := Tor) X.π := X.isTorsor
  exact IsFppfGTorsor.geometricallyConnected (G := Tor) X.π

end HodgeAtoms
