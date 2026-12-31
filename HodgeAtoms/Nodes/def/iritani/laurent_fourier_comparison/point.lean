module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api

public section

namespace HodgeAtoms

/-- On a point `u` of the completed source, the comparison `Ψ̄ = Φ ∘ A⁻¹` sends the reindexed
image `A u` to the pair of images `(B u, (C_j u)_j)`. -/
theorem laurentFourierComparison_point {V Ft FX FZ E : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace Ft] [TopologicalSpace FX] [TopologicalSpace FZ]
    [AddCommMonoid E] {J : Type} [LinearOrder J]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ (E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))}
    {XB : ℤ → Submodule ℂ (E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))}
    {ZB : ℤ → Submodule ℂ (E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))} {r : ℕ}
    (maps : FourierProjectionMaps G XT XB ZB r)
    (substitution : E → E) (allowed : Set E) (degree : E → ℤ) (bulk : J → ℤ) (w : ℤ)
    (hallowed : 0 ∈ allowed) (hdegree : degree 0 = 0)
    (u : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim)
    (s : E → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (hs : FourierCoefficientReindex substitution (maps.blowup w u).val s)
    (hodd : ∀ l m, (∃ j, Odd (bulk j) ∧ 1 < m j) → s l m = 0)
    (hbase : ∀ l m, (∃ j, Odd (bulk j) ∧ 1 < m j) → (maps.base w u).val l m = 0)
    (hcenter : ∀ i l m, (∃ j, Odd (bulk j) ∧ 1 < m j) → (maps.center i w u).val l m = 0) :
    LaurentFourierComparison maps substitution allowed degree bulk w s (maps.base w u).val
      (fun i => (maps.center i w u).val) := by
  classical
  refine (laurentFourierComparison_iff maps substitution allowed degree bulk w s _ _).mpr
    ⟨1, fun _ => w, fun _ => u, fun _ l m => if l = 0 ∧ m = 0 then 1 else 0, fun _ => s,
      fun _ => s, fun _ => (maps.base w u).val, fun i _ => (maps.center i w u).val,
      fun _ => ⟨?_, hs, ?_, ?_, fun i => ?_⟩, ?_, ?_, fun i => ?_⟩
  · rw [sub_self]
    convert fourierChamberScalarWeight_one (R := ℂ) allowed degree bulk hallowed hdegree
  · convert fourierChamberScalarAction_one bulk s hodd
  · convert fourierChamberScalarAction_one bulk _ hbase
  · convert fourierChamberScalarAction_one bulk _ (hcenter i)
  · exact (Fin.sum_univ_one fun _ : Fin 1 => s).symm
  · exact (Fin.sum_univ_one fun _ : Fin 1 => (maps.base w u).val).symm
  · exact (Fin.sum_univ_one fun _ : Fin 1 => (maps.center i w u).val).symm

end HodgeAtoms
