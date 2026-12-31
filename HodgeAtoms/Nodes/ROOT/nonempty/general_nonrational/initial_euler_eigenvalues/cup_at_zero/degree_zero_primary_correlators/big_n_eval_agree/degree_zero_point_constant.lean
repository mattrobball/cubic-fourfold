module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import Mathlib.Topology.Separation.Connected
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Over `Spec ℂ`, a degree-zero marked map has singleton image in the target. -/
@[blueprint "degree_zero_point_constant"]
theorem degreeZero_point_constant
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (ξ : MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n)
    (hdeg : (markedMapDegreeObjectProperty Y.structureMap n
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))).prop
        ⟨op (Over.mk (𝟙 (Spec (.of ℂ))))⟩ ξ) :
    (Set.range ⇑(ξ.of.obj.map ≫
      pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ))))).Subsingleton := by
  set G := ξ.of.obj.pullback (𝟙 (Spec (.of ℂ))) with hG
  have hcontract : ∀ E : Set ↥G.curve.total,
      E ∈ irreducibleComponents ↥G.curve.total → G.IsContractedComponent E :=
    degreeZero_contracts_all_components Y n ξ hdeg
  haveI : ConnectedSpace ↥G.curve.total :=
    GeometricallyConnected.connectedSpace_of_subsingleton G.curve.toBase
  haveI : AlgebraicGeometry.IsNoetherian G.curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ G.curve.toBase
  have hfin : (irreducibleComponents ↥G.curve.total).Finite :=
    finite_irreducibleComponents_of_isNoetherian
  have hmem : ∀ x : ↥G.curve.total,
      ∃ E ∈ irreducibleComponents ↥G.curve.total, x ∈ E := by
    intro x
    obtain ⟨E, hE, hx⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible ({x} : Set ↥G.curve.total)
        isIrreducible_singleton
    exact ⟨E, hE, hx (Set.mem_singleton x)⟩
  have hrange_fin : (Set.range ⇑G.map).Finite := by
    have hEq : Set.range ⇑G.map =
        ⋃ E ∈ irreducibleComponents ↥G.curve.total, ⇑G.map '' E := by
      ext y
      simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨E, hE, hxE⟩ := hmem x
        exact ⟨E, hE, x, hxE, rfl⟩
      · rintro ⟨E, -, x, -, rfl⟩
        exact ⟨x, rfl⟩
    rw [hEq]
    exact hfin.biUnion fun E hE => by
      obtain ⟨v, -, hv⟩ := (hcontract E hE).exists_isClosed_singleton_image_eq
      rw [hv]
      exact Set.finite_singleton v
  have hclosed : ∀ y ∈ Set.range ⇑G.map, IsClosed ({y} : Set _) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨E, hE, hxE⟩ := hmem x
    obtain ⟨v, hvclosed, hvimg⟩ := (hcontract E hE).exists_isClosed_singleton_image_eq
    have hx : G.map x = v := by
      have hmemimg : G.map x ∈ G.map '' E := ⟨x, hxE, rfl⟩
      rw [hvimg] at hmemimg
      exact Set.mem_singleton_iff.mp hmemimg
    rw [hx]
    exact hvclosed
  have hpre : _root_.IsPreconnected (Set.range ⇑G.map) := by
    have h := isPreconnected_univ.image (f := ⇑G.map) (s := Set.univ)
      G.map.continuous.continuousOn
    rwa [Set.image_univ] at h
  have hdisc : DiscreteTopology ↥(Set.range ⇑G.map) := by
    have : Finite ↥(Set.range ⇑G.map) := hrange_fin.to_subtype
    have : T1Space ↥(Set.range ⇑G.map) := ⟨fun x => by
      have hx : ({x} : Set ↥(Set.range ⇑G.map)) =
          Subtype.val ⁻¹' ({x.val} : Set _) := by
        ext y
        simp [Subtype.ext_iff]
      rw [hx]
      exact (hclosed x.val x.property).preimage continuous_subtypeVal⟩
    infer_instance
  haveI := hdisc
  haveI : PreconnectedSpace ↥(Set.range ⇑G.map) :=
    isPreconnected_iff_preconnectedSpace.mp hpre
  have hsub : Subsingleton ↥(Set.range ⇑G.map) := PreconnectedSpace.trivial_of_discrete
  have hGsub : (Set.range ⇑G.map).Subsingleton := by
    intro a ha b hb
    have h := Subsingleton.elim (⟨a, ha⟩ : ↥(Set.range ⇑G.map)) ⟨b, hb⟩
    exact congrArg Subtype.val h
  have hFsub : (Set.range ⇑ξ.of.obj.map).Subsingleton :=
    ξ.of.obj.subsingleton_range_map_of_pullback (𝟙 (Spec (.of ℂ))) hGsub
  intro a ha b hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  simp only [Scheme.Hom.comp_apply]
  exact congrArg _ (hFsub ⟨x, rfl⟩ ⟨y, rfl⟩)

end HodgeAtoms
