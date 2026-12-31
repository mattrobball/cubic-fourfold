module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_exists.finite_locally_free_projective_bundle_nonempty_over_field
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_field_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Existence of an inverse-image component of an integral generator along a projective
bundle: some integral closed substack of the projective bundle is a reduced component of
the scheme-theoretic inverse image. One step of
`segre_zero_generator_pullback_cycle`. -/
@[blueprint "segre_zero_generator_pullback_exists"]
theorem segreZero_generator_pullback_exists
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let B := Spec (CommRingCat.of K)
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et hρ hF_et
    ∀ (m : ℤ) (W : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
    ∃ (Z : IntegralClosedSubstack P), IsInverseImageComponent p W.1 Z := by
  classical
  intro B F_et hF_et P p hP hpFlat hpRelDim m W
  obtain ⟨w⟩ := W.1.irreducible.toNonempty
  obtain ⟨L, hL, r, _⟩ := stack_chart_field_rep (W.1.W.toStackOver Y)
    (closedSubstack_inherits_stack_properties Y W.1) w
  let _ : Field L := hL
  let t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of L))) Y.X :=
    r.vcomp (W.1.W.inclusionOver Y).left
  obtain ⟨R, e, _⟩ := stackProjectiveBundle_chart Y hY.1 F_et hF_et t
  let E := projectiveBundleTestModule hY.1 F_et hF_et t
  have hrank : ∀ z, E.rank z = ρ := (FiniteLocallyFreeSheaf.isConstantRank_iff E ρ).mp
    (projectiveBundleTestModule_isConstantRank hY.1 F_et hF_et t)
  have hr (z : Spec (CommRingCat.of L)) : 0 < E.dual.rank z := by
    rw [FiniteLocallyFreeSheaf.rank_dual_apply, hrank]
    exact hρ
  obtain ⟨y⟩ := finiteLocallyFree_projectiveBundle_nonempty_over_field L E.dual
    (hr (IsLocalRing.closedPoint L))
  let D : SheafOfModules (Spec (CommRingCat.of L)).ringCatSheaf := E.dual.obj
  have : D.IsLocallyFree := E.dual.property.1
  let _ : E.dual.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  let U := E.dual.obj.projectiveBundle
  let S := Spec (U.residueField y)
  let b := R.objOf (e.inv.app (op S) (U.fromSpecResidueField y))
  have hmem : W.1.W.objects.prop ⟨op S⟩ ((p.left.app ⟨op S⟩).toFunctor.obj b.fst) := by
    have _ := W.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
    exact ((W.1.W.objects.prop ⟨op S⟩).prop_iff_of_iso b.iso).mpr
      ((r.app ⟨op S⟩).toFunctor.obj b.snd).property
  obtain ⟨Z, hZ, _⟩ := exists_inverseImageComponent_of_fieldPoint hP p W.1
    ⟨S, ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, b.fst⟩ hmem
  exact ⟨Z, hZ⟩

end HodgeAtoms.Stack
