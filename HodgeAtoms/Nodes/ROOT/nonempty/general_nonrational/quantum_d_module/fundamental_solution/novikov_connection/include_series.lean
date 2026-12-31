module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient

public section
namespace HodgeAtoms

/-- Adjoining z preserves the old coefficients and gives no terms of positive z power. -/
theorem zBulkSeriesCoefficient_include
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    (x : (signedSeriesRingData pieces d ε hEven hParity).1)
    (m : J →₀ ℕ) (hm : ∀ j, ε j = 1 → m j ≤ 1) (hi : ∀ j : J, I j = m j) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesOperations pieces d ε hEven hParity).1 x) =
      if I ⊥ = 0 then signedSeriesCoefficient pieces d ε hEven hParity x w ⟨m, hm⟩
      else 0 := by
  classical
  have he : I.comapDomain (fun j : J => (j : WithBot J)) WithBot.coe_injective.injOn = m :=
    Finsupp.ext fun j => (Finsupp.comapDomain_apply _ _ _ j).trans (hi j)
  subst m
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hParityZ : ∀ j, (dz j : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let F := signedCoefficientFamily pieces d ε hEven hParity
  let G := signedCoefficientFamily pieces dz εz hEven hParityZ
  let family := F.2.2.2.1
  let zFamily := G.2.2.2.1
  letI : ∀ w, AddCommGroup (family w) := fun _ => Pi.addCommGroup
  letI : ∀ w, AddCommGroup (zFamily w) := fun _ => Pi.addCommGroup
  let dropZ (K : ↥G.2.2.1) : ↥F.2.2.1 :=
    ⟨K.1.comapDomain (fun j : J => (j : WithBot J)) WithBot.coe_injective.injOn,
      fun j hj => K.2 (j : WithBot J) hj⟩
  have weight_dropZ (K : ↥G.2.2.1) (hK : K.1 ⊥ = 0) :
      Finsupp.weight d (dropZ K).1 = Finsupp.weight dz K.1 := by
    have hs : (↑K.1.support : Set (WithBot J)) ⊆ Set.range (fun j : J => (j : WithBot J)) := by
      intro j hj
      cases j with
      | bot => exact (Finsupp.mem_support_iff.mp hj hK).elim
      | coe j => exact ⟨j, rfl⟩
    have he := Finsupp.mapDomain_comapDomain (fun j : J => (j : WithBot J))
      WithBot.coe_injective K.1 hs
    rw [← he, Finsupp.weight_mapDomain]
    rfl
  let includeCoeff (w : ℤ) (K : ↥G.2.2.1) : family w →+
      ↥(pieces (w - Finsupp.weight dz K.1)) :=
    if hK : K.1 ⊥ = 0 then
      { toFun := fun a => ⟨(a (dropZ K)).1, by
          rw [← weight_dropZ K hK]
          exact (a (dropZ K)).2⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    else 0
  let a : DirectSum ℤ family := x
  let K : ↥G.2.2.1 := ⟨I, hI⟩
  change (includeCoeff w K (a w)).1 = _
  by_cases h : K.1 ⊥ = 0
  · rw [show I ⊥ = 0 from h, ite_eq_left rfl]
    unfold includeCoeff
    rw [dite_eq_left h]
    rfl
  · rw [ite_eq_right (show I ⊥ ≠ 0 from h)]
    unfold includeCoeff
    rw [dite_eq_right h]
    rfl

end HodgeAtoms
