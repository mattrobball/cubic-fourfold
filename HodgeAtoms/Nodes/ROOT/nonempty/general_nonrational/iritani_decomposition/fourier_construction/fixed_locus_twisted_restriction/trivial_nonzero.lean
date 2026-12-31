module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.IntegralSubstack HodgeAtoms.Nodes.def.stack_layer.slice_extension
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A point gives a nonempty support. A cycle of maximal dimension on the
stack has no principal relations and survives character localization. -/
theorem bigJFixed_trivial_nonzero (F : FppfSliceStack S)
    (hF : IsSeparatedDMFiniteType (Base(F)))
    (hp : dmFiniteTypeProperStacks.IsProperStack (Base(F)))
    (x : F.val.obj ⟨op (Over.mk (𝟙 S))⟩) :
    ∃ z : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1), z ≠ 0 := by
  classical
  let X := Base(F)
  let := dmFiniteTypeProperStacks.pointsTopology X.X
  have hS : IsSpecOfField S := ⟨.of ℂ,Field.toIsField ℂ,⟨Iso.refl _⟩⟩
  let y : dmFiniteTypeProperStacks.points X.X :=
    Quot.mk _ ⟨S,hS,SliceExtension.mk (𝟙 S) x⟩
  obtain ⟨W,_⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hF
    (closure {y}) isClosed_closure isIrreducible_singleton.closure
  obtain ⟨D,hD⟩ := exists_integralClosedSubstack_dimension_le X hF
  let P := fun d : ℕ => ∃ V : IntegralClosedSubstack X, V.dimension = (d : WithBot ℕ∞)
  have bnd {m : ℕ} (hm : P m) : m ≤ D := by
    obtain ⟨V,hV⟩ := hm
    have h := hD V
    rw [hV] at h
    exact_mod_cast h
  obtain ⟨m,hm⟩ := integralClosedSubstack_dimension_eq_natCast W
  let d := Nat.findGreatest P D
  have hd : P d := Nat.findGreatest_spec (bnd (m := m) ⟨W,hm⟩) ⟨W,hm⟩
  obtain ⟨V,hV⟩ := hd
  have hbot : rationalEquivalenceSubspace ℂ X hF (d : ℤ) = ⊥ := by
    rw [rationalEquivalenceSubspace_eq]
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨U,hU,_⟩
    have hh : P (d+1) := by
      refine ⟨U,?_⟩
      rw [hU,ite_eq_left (by omega),← Int.natCast_succ,Int.toNat_natCast]
    have h : d + 1 ≤ d := Nat.le_findGreatest (bnd hh) hh
    omega
  obtain ⟨e,_,_⟩ := rationalChowQuotientComparison X hF d
  let v : Stack.rationalCycleGroupDMStack X hF.1 hF.2.1 hF.2.2 d :=
    Finsupp.single ⟨V,by rw [Int.toNat_natCast]; exact hV,by omega⟩ 1
  refine bigJFixed_trivial_lift F hF hp d (e (Submodule.Quotient.mk v)) ?_
  rw [Ne,map_eq_zero_iff e e.injective,Submodule.Quotient.mk_eq_zero,hbot,Submodule.mem_bot]
  exact Finsupp.single_ne_zero.mpr one_ne_zero
end HodgeAtoms
