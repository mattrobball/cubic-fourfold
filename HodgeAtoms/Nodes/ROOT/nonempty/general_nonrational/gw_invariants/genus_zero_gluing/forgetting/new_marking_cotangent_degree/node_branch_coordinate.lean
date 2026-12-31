module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_local_equation
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_branch_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.punctured_branch_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_universal_curve_projective.contraction_raw
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Shrink a branch coordinate so it vanishes on the opposite branch and is
invertible at every smooth point of the chosen branch in the neighbourhood. -/
@[blueprint "HodgeAtoms.Stack.nodeBranchCoordinate"]
theorem nodeBranchCoordinate {n : ℕ} (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    (hP : GenusZero P.toBase) {v : Set P.total} (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    ∀ (p : g.normalization), IsClosed ({p} : Set g.normalization) →
      ν p ∉ P.toBase.smoothLocus →
      ∃ (w : Set P.total) (hw : w ∈ irreducibleComponents P.total)
        (U : P.total.Opens) (x : Γ(P.total, U)) (V : g.normalization.Opens)
        (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U),
        v ≠ w ∧ ν p ∈ w ∧ (U : Set P.total) ⊆ v ∪ w ∧
        Irreducible (g.normalization.presheaf.germ V p hpV (ν.appLE U V hVU x)) ∧
        genericPoint g.normalization ≠ p ∧
        (∀ t ∈ V, t ≠ p → ν t ∈ P.total.basicOpen x ∧ ν t ∈ P.toBase.smoothLocus ∧
          ∀ i, ν t ∉ Set.range (P.marking i)) ∧
        (∀ y ∈ U, y ∈ v → y ∈ P.toBase.smoothLocus → y ∈ P.total.basicOpen x) ∧
        ∀ y ∈ w, y ∉ P.total.basicOpen x := by
  intro g ν p hp hn
  have : IsNoetherian P.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ P.toBase
  have : IsFinite ν := HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField ℂ P.toBase _
  have : IsNoetherian g.normalization :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ (ν ≫ P.toBase)
  have hpv : ν p ∈ v := fromNormalization_range_subset P.toBase v hv p
  obtain ⟨w, hw, hwv, hpw, -, hall⟩ := node_irreducibleComponents_eq_pair P hP hv hpv hn
  let L := {Z : Set P.total | Z ∈ irreducibleComponents P.total ∧ ν p ∉ Z}
  have hfin : L.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h ↦ h.1
  have hcl : IsClosed (⋃₀ L) := hfin.isClosed_sUnion fun Z h ↦ isClosed_of_mem_irreducibleComponents Z h.1
  have ho : ν p ∈ (⋃₀ L)ᶜ := fun h ↦ by
    obtain ⟨Z, hZ, hz⟩ := Set.mem_sUnion.mp h
    exact hZ.2 hz
  obtain ⟨_, ⟨U, ha, rfl⟩, hU, hsub⟩ :=
    P.total.isBasis_affineOpens.exists_subset_of_mem_open ho hcl.isOpen_compl
  have huv : (U : Set P.total) ⊆ v ∪ w := by
    intro y hy
    let Z := irreducibleComponent y
    have hZ := irreducibleComponent_mem_irreducibleComponents y
    have hm : y ∈ Z := mem_irreducibleComponent
    have hpZ : ν p ∈ Z := by
      by_contra h
      exact hsub hy (Set.mem_sUnion.mpr ⟨Z, ⟨hZ, h⟩, hm⟩)
    rcases hall Z hZ hpZ with e | e
    · exact Or.inl (e ▸ hm)
    · exact Or.inr (e ▸ hm)
  obtain ⟨x, hx, hb⟩ := exists_local_equation_of_node P.toBase hP hv hw hwv.symm p hp hpw hn ⟨U, ha⟩ hU
  have hzero (y : P.total) (hy : y ∈ w) : y ∉ P.total.basicOpen x := by
    intro hu
    let J := Stacks.AlgebraicGeometry.irreducibleComponentIdeal (X := P.total) ⟨w, hw⟩
    have hJ : y ∈ J.support := by
      unfold J Stacks.AlgebraicGeometry.irreducibleComponentIdeal
      rw [Scheme.IdealSheafData.support_vanishingIdeal]
      exact hy
    have hh := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) (U := ⟨U, ha⟩)
      (P.total.basicOpen_le x hu)).mp hJ
    exact (P.total.mem_zeroLocus_iff _ _).mp hh x hx hu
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
  obtain ⟨U', i, V, hpV, hVU, hb', hn', ht, hy⟩ := existsPuncturedBranchOpens ν ν.isClosedMap
    (normalization_component_dim_le_one P.toBase v hv) _ hD p U hU x hb
  refine ⟨w, hw, U', P.total.presheaf.map (homOfLE i).op x, V, hpV, hVU, hwv.symm, hpw,
    fun _ h ↦ huv (i h), hb', hn', ?_, ?_, ?_⟩
  · intro t htv htp
    obtain ⟨ho', hu'⟩ := ht t htv htp
    refine ⟨hu', hsm ho', ?_⟩
    rintro j ⟨k, hk⟩
    exact Set.disjoint_left.mp hd ho' ⟨j, (congrArg (P.marking j) (Subsingleton.elim _ k)).trans hk⟩
  · intro y hyU hyv hys
    refine hy y hyU ?_ (fun e ↦ hn (e ▸ hys))
    rw [← hgen.def] at hyv
    have hmem : hv.1.genericPoint ∈ Set.range ν := ⟨_, hη⟩
    exact closure_minimal (Set.singleton_subset_iff.mpr hmem) ν.isClosedMap.isClosed_range hyv
  · intro y hyw
    rw [Scheme.basicOpen_res]
    exact fun h ↦ hzero y hyw h.2

end HodgeAtoms.Stack
