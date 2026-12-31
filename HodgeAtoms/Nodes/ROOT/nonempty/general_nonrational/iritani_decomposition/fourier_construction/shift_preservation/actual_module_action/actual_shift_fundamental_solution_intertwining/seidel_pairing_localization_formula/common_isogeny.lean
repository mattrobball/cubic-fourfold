module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.isogeny_factorization
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.refinement_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import Mathlib.Data.Finset.Insert

public section

open AlgebraicGeometry CategoryTheory TauCeti.GroupScheme

namespace HodgeAtoms

universe u v

/-- Finitely many isogenies to a split torus admit a common refinement whose source
is the target torus itself, with isogenies as the comparison maps. -/
@[blueprint "HodgeAtoms.IsSplitTorusOver.exists_common_isogeny"]
theorem IsSplitTorusOver.exists_common_isogeny {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) {ι : Type v} [Fintype ι] {U : ι → Grp (Over S)}
    (hU : ∀ i, IsSplitTorusOver (U i)) (ρ : ∀ i, U i ⟶ T) (hρ : ∀ i, IsIsogeny (ρ i)) :
    ∃ b : T ⟶ T, IsIsogeny b ∧ ∀ i, ∃ t : T ⟶ U i, IsIsogeny t ∧ t ≫ ρ i = b := by
  classical
  have := hT.isCommMonObj
  have := hT.locallyOfFinitePresentation
  have aux (s : Finset ι) :
      ∃ b : T ⟶ T, IsIsogeny b ∧ ∀ i ∈ s, ∃ t : T ⟶ U i, IsIsogeny t ∧ t ≫ ρ i = b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨𝟙 T, isIsogeny_id T, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert a s _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      have := (hU a).isCommMonObj
      have := (hU a).locallyOfFinitePresentation
      obtain ⟨k, f, hk, _, hf⟩ := exists_comp_eq_locallyConstantPow (ρ a) (hρ a)
      have hp := hT.isIsogeny_locallyConstantPow k hk
      have hfi := hT.isIsogeny_of_comp (hU a) f (ρ a) (hρ a) (hf.symm ▸ hp)
      refine ⟨b ≫ locallyConstantPow T k, hb.comp hp, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨b ≫ f, hb.comp hfi, by rw [Category.assoc, hf]⟩
      · obtain ⟨t, ht, ht'⟩ := h i hi
        exact ⟨locallyConstantPow T k ≫ t, hp.comp ht,
          by rw [Category.assoc, ht', locallyConstantPow_naturality b]⟩
  obtain ⟨b, hb, h⟩ := aux Finset.univ
  exact ⟨b, hb, fun i => h i (Finset.mem_univ i)⟩

end HodgeAtoms
