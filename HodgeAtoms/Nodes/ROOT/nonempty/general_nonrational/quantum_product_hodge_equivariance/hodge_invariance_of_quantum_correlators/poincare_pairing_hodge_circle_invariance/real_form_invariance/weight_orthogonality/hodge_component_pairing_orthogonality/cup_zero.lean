module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.hodge_vanish_above
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Cup of Hodge classes vanishes above dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.cup_zero"]
theorem cupZero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (p q r s : ℕ)
    (a : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q))
    (ha : a ∈ (HodgeAtoms.deRhamClass (E := E) Y).2 p q)
    (b : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s))
    (hb : b ∈ (HodgeAtoms.deRhamClass (E := E) Y).2 r s)
    (n : ℕ) (hn : Module.finrank ℂ E = n) (hgt : p + r > n ∨ q + s > n) :
    GradedMonoid.GMul.mul (A := fun n : ℕ => (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) a b = 0 := by
  have hcup :
      Nat.add_add_add_comm p q r s ▸
        (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom (p + q) (r + s)
          (p + q + (r + s)) rfl a b ∈
        (HodgeAtoms.deRhamClass (E := E) Y).2 (p + r) (q + s) := by
    exact HodgeAtoms.cup_mem_deRhamHodge Y p q r s a ha b hb
  have hzero :
      (HodgeAtoms.deRhamClass (E := E) Y).2 (p + r) (q + s) = ⊥ :=
    HodgeAtoms.hodgeVanishAbove (E := E) Y n (p + r) (q + s) hn hgt
  rw [hzero] at hcup
  have hcasted := by simpa using hcup
  let cohom : ℕ → Type := fun k =>
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj
      (Opposite.op (TopCat.of Y))).1
  have cast_eq_zero {i j : ℕ} (h : i = j) (x : cohom i)
      (hx : h ▸ x = 0) : x = 0 := by
    have hzero : h ▸ (0 : cohom i) = (0 : cohom j) := by
      cases h
      rfl
    have htransport : h ▸ x = h ▸ (0 : cohom i) := hx.trans hzero.symm
    have castBack {i j : ℕ} (h : i = j) (x : cohom i) : h.symm ▸ (h ▸ x) = x := by
      cases h
      rfl
    have hback := congrArg (fun y => h.symm ▸ y) htransport
    rw [castBack h x, castBack h (0 : cohom i)] at hback
    exact hback
  have hraw :
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom (p + q) (r + s)
          (p + q + (r + s)) rfl a b = 0 := by
    exact cast_eq_zero (Nat.add_add_add_comm p q r s) _ hcasted
  change (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom (p + q) (r + s)
      (p + q + (r + s)) rfl a b = 0
  exact hraw

end HodgeAtoms
