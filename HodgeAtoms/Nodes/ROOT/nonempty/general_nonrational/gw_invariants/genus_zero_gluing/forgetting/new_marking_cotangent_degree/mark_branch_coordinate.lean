module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.smooth_local_equation
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_branch_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.punctured_branch_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_universal_curve_projective.contraction_raw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_locus_open_immersion
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A marking equation stays a uniformizer on the normalized component.
On the punctured neighbourhood its image is smooth and avoids all markings. -/
@[blueprint "HodgeAtoms.Stack.markBranchCoordinate"]
theorem markBranchCoordinate {n : ℕ} (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    {v : Set P.total} (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    ∀ (p : g.normalization) (i : Fin n), P.marking i (IsLocalRing.closedPoint ℂ) = ν p →
      ∃ (U : P.total.Opens) (x : Γ(P.total, U)) (V : g.normalization.Opens)
        (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U),
        Irreducible (g.normalization.presheaf.germ V p hpV (ν.appLE U V hVU x)) ∧
        genericPoint g.normalization ≠ p ∧
        (∀ t ∈ V, t ≠ p → ν t ∈ P.total.basicOpen x ∧ ν t ∈ P.toBase.smoothLocus ∧
          ∀ j, ν t ∉ Set.range (P.marking j)) ∧
        ∀ y ∈ U, y ∉ P.total.basicOpen x ↔ y = ν p := by
  intro g ν p i hi
  have : IsNoetherian P.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ P.toBase
  have : IsFinite ν := HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField ℂ P.toBase _
  have : IsNoetherian g.normalization :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ (ν ≫ P.toBase)
  have hs : ν p ∈ P.toBase.smoothLocus := P.range_marking_subset_smoothLocus i ⟨_, hi⟩
  have ho : IsOpenImmersion (ν ∣_ P.toBase.smoothLocus) :=
    HodgeAtoms.componentNormalization_isOpenImmersion_smoothLocus ℂ P.total P.toBase v hv
  let j := (ν ⁻¹ᵁ P.toBase.smoothLocus).ι
  have hj : IsOpenImmersion (j ≫ ν) := by
    rw [← morphismRestrict_ι]
    infer_instance
  let t : (ν ⁻¹ᵁ P.toBase.smoothLocus).toScheme := ⟨p, hs⟩
  have hiν : IsIso (ν.stalkMap p) := by
    have h : IsIso ((j ≫ ν).stalkMap t) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h
    change IsIso (ν.stalkMap (j t))
    letI : IsIso (ν.stalkMap (j t) ≫ j.stalkMap t) := h
    exact IsIso.of_isIso_comp_right (ν.stalkMap (j t)) (j.stalkMap t)
  obtain ⟨U, _, hU, x, _, _, hx, hz, hz'⟩ := exists_local_equation_of_marking P i
  rw [hi] at hU hz hz'
  have hb : Irreducible (g.normalization.presheaf.germ (ν ⁻¹ᵁ U) p hU (ν.app U x)) := by
    rw [← ν.germ_stalkMap_apply U p hU x]
    have hxi : Irreducible (P.total.presheaf.germ U (ν p) hU x) := by
      revert hU
      rw [← hi]
      exact fun _ => hx
    exact (MulEquiv.irreducible_iff (asIso (ν.stalkMap p)).commRingCatIsoToRingEquiv.toMulEquiv).mpr hxi
  let T := Set.range fun i : Fin n ↦ P.marking i (IsLocalRing.closedPoint ℂ)
  have hT : IsClosed T := by
    rw [show T = ⋃ i, Set.range (P.marking i) by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self _⟩
      · intro h
        obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp h
        exact ⟨i, congrArg (P.marking i) (Subsingleton.elim _ _)⟩]
    exact isClosed_iUnion_of_finite fun i ↦ (P.marking i).isClosedMap.isClosed_range
  obtain ⟨O, hO, hi, hsm, hov, hd⟩ := exists_infinite_open_subset_irreducibleComponent
    P.toBase hv hT (Set.finite_range _)
  have hgen := hv.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
  have hη : ν (genericPoint g.normalization) = hv.1.genericPoint :=
    fromNormalization_genericPoint P.toBase v hv
  have hD : genericPoint g.normalization ∈ ν ⁻¹ᵁ (⟨O, hO⟩ : P.total.Opens) := by
    obtain ⟨y, hy⟩ := hi.nonempty
    change ν _ ∈ O
    rw [hη]
    exact (hgen.specializes (hov hy)).mem_open hO hy
  obtain ⟨U', i, V, hpV, hVU, hb', hn', ht, -⟩ := existsPuncturedBranchOpens ν ν.isClosedMap
    (normalization_component_dim_le_one P.toBase v hv) _ hD p U hU x hb
  refine ⟨U', P.total.presheaf.map (homOfLE i).op x, V, hpV, hVU, hb', hn', ?_, ?_⟩
  · intro t htv htp
    obtain ⟨ho', hu'⟩ := ht t htv htp
    refine ⟨hu', hsm ho', ?_⟩
    rintro j ⟨k, hk⟩
    exact Set.disjoint_left.mp hd ho' ⟨j, (congrArg (P.marking j) (Subsingleton.elim _ k)).trans hk⟩
  · intro y hy
    rw [Scheme.basicOpen_res]
    constructor
    · intro hn
      apply hz' y (i hy)
      rw [P.total.mem_zeroLocus_iff]
      rintro _ (rfl : _ = x)
      exact fun h => hn ⟨hy, h⟩
    · rintro rfl h
      exact (P.total.mem_zeroLocus_iff _ _).mp hz x rfl h.2

end HodgeAtoms.Stack
