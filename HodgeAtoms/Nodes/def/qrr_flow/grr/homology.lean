module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- When the three homology degrees are represented, a sum in homology
gives a sum in the numerical quotient. -/
theorem qrrFlowGRRRepresentedAdd (Y : SmoothProjectiveComplexVariety)
    (d₁ d₂ d : effectiveNumericalCurveClasses Y.structureMap) (δ γ : H₂(Y))
    (hδ : δ ∈ representedStableMapHomologyClasses Y.over d₁)
    (hγ : γ ∈ representedStableMapHomologyClasses Y.over d₂)
    (h : δ + γ ∈ representedStableMapHomologyClasses Y.over d) :
    d₁ + d₂ = d := by
  classical
  obtain ⟨_, f, hf⟩ := h
  apply Subtype.ext
  symm
  rw [← hf]
  obtain ⟨_, f₁, hf₁⟩ := hδ
  obtain ⟨_, f₂, hf₂⟩ := hγ
  change _ = d₁.val + d₂.val
  rw [← hf₁, ← hf₂, ← QuotientAddGroup.mk_add]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.mem_iInf.mpr
  intro L
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : IsProjective Y.over.hom := inferInstanceAs (IsProjective Y.structureMap)
  let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    generalAnalyticLineBundle_finite_type_second_countable Y.over
  rw [AddMonoidHom.mem_ker, map_sub, map_add,
    stableMapPointImageCycle_pairing Y.over hd.choose L f,
    stableMapPointImageCycle_pairing Y.over hd.choose L f₁,
    stableMapPointImageCycle_pairing Y.over hd.choose L f₂]
  dsimp only
  rw [map_add, map_add, sub_self]

/-- Represented pairs in a fixed fibre of a degree map form a finite
set. First enumerate numerical splittings and then filter the homology pairs. -/
theorem qrrFlowGRRRepresentedSplittings (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap) (β : H₂(Y))
    (hβ : β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset)
    (sp : Finset (effectiveNumericalCurveClasses Y.structureMap ×
      effectiveNumericalCurveClasses Y.structureMap))
    (hsp : ∀ x, x ∈ sp ↔ x.1 + x.2 = d)
    {K : Type*} (f : H₂(Y) → K) (d₁ d₂ : K) (n₁ n₂ : ℕ) :
    ∃ D : Finset (H₂(Y) × H₂(Y)), ∀ x, x ∈ D ↔ x.1 + x.2 = β ∧
      f x.1 = d₁ ∧ f x.2 = d₂ ∧ (x.1 ≠ 0 ∨ 3 ≤ n₁) ∧ (x.2 ≠ 0 ∨ 3 ≤ n₂) ∧
      (∃ c, x.1 ∈ (representedStableMapHomologyClasses_finite Y c).toFinset) ∧
      (∃ c, x.2 ∈ (representedStableMapHomologyClasses_finite Y c).toFinset) := by
  classical
  let R := fun c => (representedStableMapHomologyClasses_finite Y c).toFinset
  let U := sp.biUnion fun a => R a.1 ×ˢ R a.2
  refine ⟨U.filter (fun x => x.1 + x.2 = β ∧ f x.1 = d₁ ∧ f x.2 = d₂ ∧
    (x.1 ≠ 0 ∨ 3 ≤ n₁) ∧ (x.2 ≠ 0 ∨ 3 ≤ n₂)), fun x => ?_⟩
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hu, he, h₁, h₂, hs, ht⟩
    obtain ⟨a, _, hx⟩ := Finset.mem_biUnion.mp hu
    exact ⟨he, h₁, h₂, hs, ht, ⟨a.1, (Finset.mem_product.mp hx).1⟩,
      ⟨a.2, (Finset.mem_product.mp hx).2⟩⟩
  · rintro ⟨he, h₁, h₂, hs, ht, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨Finset.mem_biUnion.mpr ⟨(a,b), (hsp _).mpr ?_, Finset.mem_product.mpr ⟨ha,hb⟩⟩,
      he, h₁, h₂, hs, ht⟩
    refine qrrFlowGRRRepresentedAdd Y a b d x.1 x.2 ((Set.Finite.mem_toFinset _).mp ha)
      ((Set.Finite.mem_toFinset _).mp hb) ?_
    rw [he]
    exact (Set.Finite.mem_toFinset _).mp hβ

end HodgeAtoms
