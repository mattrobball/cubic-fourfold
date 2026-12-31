module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_ring_data
public import Mathlib.Data.Fintype.WithTopBot
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

namespace HodgeAtoms

/-- Adjoin the even coordinate of degree two and give the termwise operators. -/
@[blueprint "z_bulk_series_ring"]
noncomputable def zBulkSeriesRing
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j) :
    Σ data : (Σ S : RingCat, {ι : R →+* S // ∀ r x, ι r * x = x * ι r} ×
        (ℤ → AddSubgroup S)),
      (J → data.1 →+ data.1) ×
        ((D : Derivation 𝕜 R R) →
          (∀ (w : ℤ) (a : R), a ∈ pieces w → D a ∈ pieces w) → data.1 →+ data.1) ×
        (ℤ → data.1 →+ data.1) :=
  let zDegree : WithBot J → ℤ := fun j => Option.elim j 2 d
  let zParity : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have zParity_eq : ∀ j, (zDegree j : ZMod 2) = zParity j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let data := signedSeriesRingData pieces zDegree zParity hEven zParity_eq
  let F := signedCoefficientFamily pieces zDegree zParity hEven zParity_eq
  let Index := ↥F.2.2.1
  let family := F.2.2.2.1
  letI : ∀ w, AddCommGroup (family w) := by
    dsimp only [family, F, signedCoefficientFamily]
    infer_instance
  letI : ∀ w, Module 𝕜 (family w) := by
    intro w
    exact Pi.module Index (fun I => ↥(pieces (w - Finsupp.weight zDegree I.1))) 𝕜
  let coordinate (j : J) : data.1 →+ data.1 :=
    (DirectSum.toModule 𝕜 ℤ (DirectSum ℤ family) fun w =>
      (DirectSum.lof 𝕜 ℤ family (w - d j)).comp
        (coordinateShiftHomog pieces zDegree zParity (j : WithBot J) w)).toAddMonoidHom
  let coefficient (D : Derivation 𝕜 R R)
      (hD : ∀ (w : ℤ) (a : R), a ∈ pieces w → D a ∈ pieces w) : data.1 →+ data.1 :=
    let onWeight (w : ℤ) : family w →ₗ[𝕜] family w :=
      LinearMap.pi (R := 𝕜) fun (I : Index) =>
        let project := LinearMap.proj (φ := fun K : Index =>
          ↥(pieces (w - Finsupp.weight zDegree K.1))) I
        (D.toLinearMap.restrict (hD (w - Finsupp.weight zDegree I.1))).comp project
    show data.1 →+ data.1 by
      change (DirectSum ℤ family) →+ DirectSum ℤ family
      exact (DirectSum.lmap onWeight).toAddMonoidHom
  let euler (minPower : ℤ) : data.1 →+ data.1 :=
    let onWeight (w : ℤ) : family w →ₗ[𝕜] family w :=
      LinearMap.pi (R := 𝕜) fun (I : Index) =>
        let project := LinearMap.proj (φ := fun K : Index =>
          ↥(pieces (w - Finsupp.weight zDegree K.1))) I
        (((I.1 ⊥ : ℤ) + minPower : ℤ) : 𝕜) • project
    show data.1 →+ data.1 by
      change (DirectSum ℤ family) →+ DirectSum ℤ family
      exact (DirectSum.lmap onWeight).toAddMonoidHom
  ⟨data, coordinate, coefficient, euler⟩

end HodgeAtoms
