module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.interior_dual_energy_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Let `Y` be proper over a field `k` with an ample sheaf, and let `κ` send its effective curve
classes into a submonoid `C` of an abelian group `Λ`, through an injective additive map on all
numerical classes. For `ℓ` interior to the dual cone of `C`, the map `κ` is injective, the
sublevels of `ℓ ∘ κ` are finite, and `ℓ ∘ κ` dominates a positive multiple of the nonnegative
energy of every ample sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_energy_bound"]
theorem coneEnergyBound
    {k : Type} [Field k]
    {Λ : Type} [AddCommGroup Λ] (Y : Over (Spec (CommRingCat.of k))) [IsProper Y.hom]
    (CY : AddSubmonoid Λ) (κ : effectiveNumericalCurveClasses Y.hom →+ CY) (ℓ : Λ →+ ℝ)
    (j : (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup Y.left ⧸
      (⨅ L : InvertibleSheaf Y.left, (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.hom L).ker)) →+ Λ)
    (hj : Function.Injective j) (hκj : ∀ a, (κ a).val = j a.val)
    (hamp : ∃ A : InvertibleSheaf Y.left, IsAmple Y.left A)
    (hℓ : ℓ ∈ @interior (Λ →+ ℝ)
      (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
      {f | ∀ c : CY, 0 ≤ f c.val}) :
    Function.Injective κ ∧ (∀ B : ℝ, {a | ℓ (κ a).val ≤ B}.Finite) ∧
      ∀ A : InvertibleSheaf Y.left, IsAmple Y.left A →
        (∀ a, 0 ≤ energyOnEffectiveNumericalClasses Y.hom A a) ∧
        ∃ t : ℝ, 0 < t ∧ ∀ a : effectiveNumericalCurveClasses Y.hom,
          t * energyOnEffectiveNumericalClasses Y.hom A a ≤ ℓ (κ a).val := by
  have hκ : Function.Injective κ := by
    intro a b h
    apply Subtype.ext
    apply hj
    rw [← hκj, ← hκj, h]
  have bound : ∀ A : InvertibleSheaf Y.left, ∃ t : ℝ, 0 < t ∧
      ∀ a : effectiveNumericalCurveClasses Y.hom,
        t * energyOnEffectiveNumericalClasses Y.hom A a ≤ ℓ (κ a).val := by
    intro A
    obtain ⟨t, ht, hb⟩ := exists_energy_bound_of_mem_interior_dual CY ℓ hℓ j hj
      ((Int.castAddHom ℝ).comp (degreeOnNumericalQuotient Y.hom A))
    refine ⟨t, ht, fun a => ?_⟩
    have h := hb a.val (by rw [← hκj]; exact (κ a).property)
    rw [← hκj] at h
    exact h
  refine ⟨hκ, fun B => ?_, fun A hA => ⟨(ampleEnergy_nonneg_and_finite Y.hom A hA).1, bound A⟩⟩
  obtain ⟨A, hA⟩ := hamp
  obtain ⟨-, hfin⟩ := ampleEnergy_nonneg_and_finite Y.hom A hA
  obtain ⟨t, ht, hb⟩ := bound A
  refine (hfin (B / t + 1)).subset fun a ha => ?_
  have h1 : t * energyOnEffectiveNumericalClasses Y.hom A a ≤ B := (hb a).trans ha
  have h2 : energyOnEffectiveNumericalClasses Y.hom A a ≤ B / t := by
    rw [le_div_iff₀ ht]
    linarith
  change energyOnEffectiveNumericalClasses Y.hom A a < B / t + 1
  linarith

end HodgeAtoms
