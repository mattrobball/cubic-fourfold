module
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuasiProjectiveRegularSurface
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Locus
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionNodes
import StacksFrontier.AlgebraicGeometry.CurveAffineOrHProjective.Basic
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec
import StacksFrontier.AlgebraicGeometry.Spaces.NagataCompactification.OffDiagonalSeparation
import StacksFrontier.Topology.Specialization.Constructible
public import Mathlib.Analysis.Complex.Basic

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

/-- A non-isolated marking in a closed subscheme of a prestable complex curve
has zero stalk ideal. -/
theorem bigJFixed_contact_stalk {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of ℂ)) n) (i : Fin n) (D : C.total.IdealSheafData) :
    let x := C.marking i (IsLocalRing.closedPoint ℂ)
    (∃ y ∈ connectedComponentIn (Set.range D.subschemeι) x, y ≠ x) → D.stalkIdeal x = ⊥ := by
  intro x
  rw [D.range_subschemeι]
  rintro ⟨y, hy, hne⟩
  have hx := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  have := Stacks.AlgebraicGeometry.isNoetherian_of_finiteType C.toBase
  let : C.total.Over (Spec (.of ℂ)) := ⟨C.toBase⟩
  have : LocallyOfFiniteType (C.total ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType C.toBase)
  have : IsDomain (C.total.presheaf.stalk x) := by
    apply Stacks.Curves.stalk_isDomain_of_smoothAt ℂ C.total x
    exact ⟨C.toBase.smoothLocus, C.range_marking_subset_smoothLocus i ⟨_, rfl⟩,
      (Stacks.InfinitesimalLifting.smooth_resLE_top_iff C.toBase _).mpr
        C.toBase.smooth_restrict_smoothLocus⟩
  have : Ring.KrullDimLE 1 (C.total.presheaf.stalk x) :=
    Stacks.AlgebraicGeometry.krullDimLE_one_stalk_of_topologicalKrullDim_le_one C.total
      (Stack.topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily C.toBase).1.le x
  have hc : IsClosed ({x} : Set C.total) := by
    have : IsClosedImmersion (C.marking i) :=
      isClosedImmersion_of_comp_eq_id C.toBase (C.marking i) (C.marking_comp_toBase i)
    rw [show ({x} : Set C.total) = Set.range (C.marking i) from
      (Set.range_eq_singleton (fun a => congrArg (C.marking i) (Subsingleton.elim a _))).symm]
    exact (IsClosedImmersion.isClosedEmbedding (C.marking i)).isClosed_range
  by_contra hn
  have hcl : IsClosed ((D.support : Set C.total) \ {x}) := by
    apply Stacks.isClosed_of_stableUnderSpecialization_of_isConstructible
    · exact (Stacks.IsClosed.isConstructible_of_noetherianSpace D.support.isClosed).sdiff
        (Stacks.IsClosed.isConstructible_of_noetherianSpace hc)
    intro a b hab ha
    refine ⟨hab.mem_closed D.support.isClosed ha.1, ?_⟩
    rintro (rfl : b = x)
    obtain ⟨q, hq⟩ := (show a ∈ Set.range (C.total.fromSpecStalk x) by
      rw [Scheme.range_fromSpecStalk]; exact hab)
    have hle := (Stack.stalkIdeal_le_iff_mem_support_fromSpecStalk D x q).mpr (hq.symm ▸ ha.1)
    have hmax := q.isPrime.isMaximal_of_ne_bot (fun h => hn (bot_unique (hle.trans h.le)))
    have eq : q = IsLocalRing.closedPoint _ := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
    exact ha.2 (hq.symm.trans (eq ▸ Scheme.fromSpecStalk_closedPoint))
  obtain ⟨a, ha, hu, hv⟩ := isPreconnected_connectedComponentIn
    _ _ hcl.isOpen_compl hc.isOpen_compl
    (fun a _ => or_iff_not_imp_right.mpr fun h => fun h' => h (fun h'' => h'.2 h''))
    ⟨x, mem_connectedComponentIn hx, fun h => h.2 rfl⟩ ⟨y, hy, hne⟩
  exact hu ⟨connectedComponentIn_subset _ _ ha, hv⟩
end HodgeAtoms
