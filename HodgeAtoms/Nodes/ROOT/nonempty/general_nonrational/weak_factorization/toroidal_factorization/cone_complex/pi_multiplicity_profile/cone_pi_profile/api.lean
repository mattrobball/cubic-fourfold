module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit

/-!
# API for the π-multiplicity profile of a simplicial cone
-/

public section

namespace HodgeAtoms

variable {N E : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] {i : N →+ E}
  {η : PointedCone ℝ (E × ℝ)}

/-- A π-dependent cone has π-multiplicity zero. -/
theorem piMultiplicity_of_isPiDependent (h : IsPiDependent η) : piMultiplicity i η = 0 :=
  ite_eq_left h

/-- The π-multiplicity of a π-independent cone is the multiplicity of its projection. -/
theorem piMultiplicity_of_not_isPiDependent (h : ¬ IsPiDependent η) :
    piMultiplicity i η = coneMultiplicity i (η.map (LinearMap.fst ℝ E ℝ)) :=
  ite_eq_right h

/-- The circuit of a π-dependent simplicial cone is a minimal π-dependent face. -/
theorem minimal_piCircuit (hη : η.IsSimplicial) (hd : IsPiDependent η) :
    Minimal (fun τ => τ.IsFaceOf η ∧ IsPiDependent τ) (piCircuit η hη hd) :=
  (existsUnique_piCircuit hη hd).choose_spec.1

/-- The circuit of a π-dependent simplicial cone is its only minimal π-dependent face. -/
theorem eq_piCircuit (hη : η.IsSimplicial) (hd : IsPiDependent η) {σ : PointedCone ℝ (E × ℝ)}
    (hσ : Minimal (fun τ => τ.IsFaceOf η ∧ IsPiDependent τ) σ) : σ = piCircuit η hη hd :=
  (existsUnique_piCircuit hη hd).choose_spec.2 σ hσ

/-- The largest π-multiplicity of a π-independent face as a supremum. -/
theorem piTopMultiplicity_def (i : N →+ E) (η : PointedCone ℝ (E × ℝ)) :
    piTopMultiplicity i η =
      sSup (piMultiplicity i '' {γ | γ.IsFaceOf η ∧ ¬ IsPiDependent γ}) := by rfl

/-- The number of maximal π-independent faces of largest π-multiplicity as a cardinality. -/
theorem piTopCount_def (i : N →+ E) (η : PointedCone ℝ (E × ℝ)) :
    piTopCount i η = {γ | Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ ∧
      piMultiplicity i γ = piTopMultiplicity i η}.ncard := by rfl

/-- The profile of a π-independent cone. -/
theorem conePiProfile_of_not_isPiDependent (hη : η.IsSimplicial) (h : ¬ IsPiDependent η) :
    conePiProfile i η hη = toLex (piMultiplicity i η, toLex (0, toLex (0, 0))) :=
  dite_eq_right h

/-- The profile of a π-dependent cone. -/
theorem conePiProfile_of_isPiDependent (hη : η.IsSimplicial) (hd : IsPiDependent η) :
    conePiProfile i η hη =
      (let h := piTopMultiplicity i η
      let k := Module.finrank ℝ (Submodule.span ℝ (piCircuit η hη hd : Set (E × ℝ)))
      let r := piTopCount i η
      let b := if r ≤ 1 then 0 else 1
      let c := if b = 0 then 0 else k
      let d := if c = 0 then 0 else r
      toLex (h, toLex (b, toLex (c, d)))) :=
  dite_eq_left hd

end HodgeAtoms
