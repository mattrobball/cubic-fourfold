module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public noncomputable section

open AlgebraicGeometry
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The ordinary complex cohomology of a smooth projective complex variety admits a finite
homogeneous basis containing the unit as its first vector. -/
theorem exists_homogeneousBasis_with_one (Y : SmoothProjectiveComplexVariety) :
    ∃ (N : ℕ)
      (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (deg : Fin N → ℕ) (u : Fin N),
      b u = 1 ∧ deg u = 0 ∧
        ∀ t, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
          b t = DirectSum.of
            (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (deg t) c := by
  classical
  let Z := ComplexPoint Y.over
  let V : ℕ → Type := fun n =>
    ↥((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  let H := OrdinaryCohomologyRing Z ℂ
  obtain ⟨M, bH, _⟩ := bulkExistsHomogeneousBasis Y
  haveI : FiniteDimensional ℂ H := Module.Finite.of_basis bH
  haveI : Nonempty (ComplexPoint Y.over) := inferInstance
  have h1ne : (1 : H) ≠ 0 := by
    intro h10
    have h10' : (DirectSum.of (fun n : ℕ =>
        ↥((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n)) 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z))) = 0 := by
      rw [← one_ordinaryCohomologyRing Z]
      exact h10
    have hu : (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z)) = 0 :=
      DirectSum.of_injective (β := fun n : ℕ =>
        ↥((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n)) 0 (by simpa using h10')
    obtain ⟨x⟩ := (inferInstance : Nonempty (ComplexPoint Y.over))
    have hev := congrArg (TauCeti.singularCohomologyZeroEval x) hu
    simp at hev
  haveI : Subsingleton (Fin (0 + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
  obtain ⟨L', _, b, e, hbhom, hbone, hbdeg⟩ :=
    exists_homogeneousBasis_extending (K := ℂ) (V := V) 0 (fun _ => (1 : H))
      (fun _ => 0)
      (fun j => by
        refine ⟨(TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z)), ?_⟩
        exact one_ordinaryCohomologyRing Z)
      (by
        rw [linearIndependent_subsingleton_index_iff]
        intro i
        exact h1ne)
  refine ⟨L' + 1, b, e, 0, ?_, ?_, ?_⟩
  · have h := hbone 0
    simpa using h
  · have h := hbdeg 0
    simpa using h
  · intro t
    exact hbhom t

end HodgeAtoms

