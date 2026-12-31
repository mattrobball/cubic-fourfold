module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Filtered.Basic
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.isogeny_factorization
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The reparametrization category of a split torus is filtered: isogenies from split tori
admit common refinements, and parallel refinements are equalized by a further one. -/
@[blueprint "torus_reparametrizations_isogenies_filtered"]
theorem torusReparametrizations_isogenies_isFiltered {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) : IsFiltered (TorusReparametrizations T) := by
  have := hT.isCommMonObj
  have := hT.locallyOfFinitePresentation
  refine TorusReparametrizations.isFiltered_of_refinements hT ?_ ?_
  · intro T1 T2 ρ1 ρ2 h1 hρ1 h2 hρ2
    have := h1.isCommMonObj
    have := h2.isCommMonObj
    have := h1.locallyOfFinitePresentation
    have := h2.locallyOfFinitePresentation
    obtain ⟨k1, σ1, hk1, -, e1⟩ := exists_comp_eq_locallyConstantPow ρ1 hρ1
    obtain ⟨k2, σ2, hk2, -, e2⟩ := exists_comp_eq_locallyConstantPow ρ2 hρ2
    refine ⟨T, locallyConstantPow T (k2 * k1), hT,
      hT.isIsogeny_locallyConstantPow _ (fun s => Nat.mul_pos (hk2 s) (hk1 s)),
      locallyConstantPow T k2 ≫ σ1, locallyConstantPow T k1 ≫ σ2, ?_, ?_⟩
    · rw [Category.assoc, e1, ← locallyConstantPow_mul]
    · rw [Category.assoc, e2, ← locallyConstantPow_mul, mul_comm]
  · intro T1 T2 ρ1 ρ2 h1 hρ1 h2 hρ2 f g hf hg
    have := h1.isCommMonObj
    have := h2.isCommMonObj
    have := h1.locallyOfFinitePresentation
    obtain ⟨k, σ, hk, e, -⟩ := exists_comp_eq_locallyConstantPow ρ1 hρ1
    refine ⟨T2, locallyConstantPow T2 k, h2,
      (h2.isIsogeny_locallyConstantPow k hk).comp hρ2, ?_⟩
    have h : f ≫ locallyConstantPow T1 k = g ≫ locallyConstantPow T1 k := by
      rw [← e, ← Category.assoc, ← Category.assoc, hf, hg]
    rwa [locallyConstantPow_naturality f, locallyConstantPow_naturality g] at h

end HodgeAtoms
