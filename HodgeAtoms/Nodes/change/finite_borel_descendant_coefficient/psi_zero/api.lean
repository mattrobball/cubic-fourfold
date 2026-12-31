module

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.zero_class.api

/-!
# Descendant coefficients with a vanishing cotangent operation
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- Applying a list of degree-lowering additive operations, one of which is zero, gives zero. -/
theorem foldl_sigma_snd_eq_zero {ι : Type*} {A : ℤ → Type*} [∀ t, AddCommGroup (A t)]
    [∀ t, Module ℚ (A t)] (f : ι → ∀ t, A t →ₗ[ℚ] A (t - 1)) (i : ι) (hi : ∀ t x, f i t x = 0)
    (l : List ι) (z : Σ t, A t) (h : i ∈ l ∨ z.2 = 0) :
    (l.foldl (fun (z : Σ t, A t) j => ⟨z.1 - 1, f j z.1 z.2⟩) z).2 = 0 := by
  induction l generalizing z with
  | nil =>
    rcases h with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  | cons j l ih =>
    refine ih _ ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hi _ _)
      · exact Or.inl h
    · right
      change f j z.1 z.2 = 0
      rw [h, map_zero]

/-- Extension of coefficients from the rational to the complex numbers sends the zero class in
homology to zero. -/
theorem qToCHomology_zero (X : TopCat.{0}) (n : ℕ) : qToCHomology X n 0 = 0 := by
  let : Module ℚ ((CChains X).homology n) := Module.compHom _ (algebraMap ℚ ℂ)
  exact map_zero (qToCHomology X n)

/-- If the cotangent operation at a marking vanishes on every component of a finite Borel stage,
then every descendant coefficient with a positive power at that marking is zero. -/
theorem finiteBorelDescendantCoefficient_eq_zero_of_psi
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat.{0}} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ) (i : Fin n)
    (hk : 0 < k i) (hpsi : ∀ c t x, stage.psi c i t x = 0) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage gamma k = 0 := by
  classical
  let := stage.hausdorff
  let := stage.charts
  let := stage.compact
  let := stage.integral
  let := stage.noetherian
  let := stage.projective
  let := stage.finiteType
  unfold finiteBorelDescendantCoefficient
  by_cases h0 : d = 0 ∧ n < 3
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hmem : i ∈ (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten := by
      rw [List.mem_flatten]
      exact ⟨List.replicate (k i) i, List.mem_ofFn.mpr ⟨i, rfl⟩,
        List.mem_replicate.mpr ⟨hk.ne', rfl⟩⟩
    dsimp only
    split_ifs with ht
    · have hz := foldl_sigma_snd_eq_zero (A := fun t => rationalChowGroup (stage.M c).X t)
        (fun j t => stage.psi c j t) i (hpsi c)
        (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten
        ⟨stage.v c + a, (Equiv.ofBijective _ (stage.homotopy c)).symm (stage.cone c)⟩ (Or.inl hmem)
      have hcast (t t' : ℤ) (e : t = t') (x : rationalChowGroup (stage.M c).X t) (hx : x = 0) :
          (e ▸ x : rationalChowGroup (stage.M c).X t') = 0 := by
        subst e
        exact hx
      erw [hcast _ _ _ _ hz]
      simp only [map_zero]
      exact (congrArg (fun z => virtualBorelPushforward ℂ b _ stage.orientation stage.p z _)
        (qToCHomology_zero (TopCat.of (ComplexPoint stage.P)) _)).trans
        (virtualBorelPushforward_zero_class ℂ b _ _ _ _)
    · rfl

end HodgeAtoms
