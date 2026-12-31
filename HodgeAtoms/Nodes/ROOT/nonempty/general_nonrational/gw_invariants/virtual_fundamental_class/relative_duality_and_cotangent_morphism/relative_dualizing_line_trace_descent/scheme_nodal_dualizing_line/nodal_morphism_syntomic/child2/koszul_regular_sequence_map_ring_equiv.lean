module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence


@[expose] public section

namespace HodgeAtoms

/-- Let e be an isomorphism between commutative rings A and B. For a finite Koszul-regular
sequence in A, its entrywise image under e is a Koszul-regular sequence in B. -/
@[blueprint "koszul_regular_sequence_map_ring_equiv"]
theorem koszul_regular_sequence_map_ring_equiv
    {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {m : ℕ} (s : Fin m → A) (hs : isKoszulRegularSequence A m s) :
    isKoszulRegularSequence B m (fun j ↦ e (s j)) := by
  classical
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : A →+* B) (e.symm : B →+* A)
  let basisA (k : ℕ) := (Pi.basisFun A (Fin m)).exteriorPower k
  let basisB (k : ℕ) := (Pi.basisFun B (Fin m)).exteriorPower k
  let E (k : ℕ) : ⋀[A]^k (Fin m → A) ≃ₛₗ[(e : A →+* B)] ⋀[B]^k (Fin m → B) :=
    ((basisA k).repr.trans (Finsupp.mapRange.linearEquiv e.toSemilinearEquiv)).trans
      (basisB k).repr.symm
  have hE (k : ℕ) (v : Fin k → Fin m → A) :
      E k (exteriorPower.ιMulti A k v) =
        exteriorPower.ιMulti B k (fun i j ↦ e (v i j)) := by
    apply (basisB k).repr.injective
    ext J
    simp only [E, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply]
    change e ((basisA k).repr (exteriorPower.ιMulti A k v) J) =
      (basisB k).repr (exteriorPower.ιMulti B k (fun i j ↦ e (v i j))) J
    simp only [basisA, basisB, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti]
    rw [e.map_det]
    congr 1
  let φ := Fintype.linearCombination A s
  let ψ := Fintype.linearCombination B (fun j ↦ e (s j))
  have hφ (v : Fin m → A) : ψ (fun j ↦ e (v j)) = e (φ v) := by
    simp only [φ, ψ, Fintype.linearCombination_apply, smul_eq_mul, map_sum, map_mul]
  have hd (k : ℕ) (x : ⋀[A]^(k + 1) (Fin m → A)) :
      E k (TauCeti.koszulDifferential φ k x) =
        TauCeti.koszulDifferential ψ k (E (k + 1) x) := by
    change ((E k).toLinearMap.comp (TauCeti.koszulDifferential φ k)) x =
      ((TauCeti.koszulDifferential ψ k).comp (E (k + 1)).toLinearMap) x
    apply LinearMap.congr_fun
    refine (basisA (k + 1)).ext fun J ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, basisA, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, hE, TauCeti.koszulDifferential_ιMulti, map_sum,
      LinearEquiv.map_smulₛₗ, RingEquiv.coe_toRingHom, map_mul, map_neg, map_one, map_pow, hφ]
    rfl
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  apply (TauCeti.koszulComplex.exactAt_succ_iff ψ j).mpr
  have hExact := (TauCeti.koszulComplex.exactAt_succ_iff φ j).mp (hs (j + 1) (by omega))
  intro y
  obtain ⟨x, rfl⟩ := (E (j + 1)).surjective y
  constructor
  · intro hy
    have hx : TauCeti.koszulDifferential φ j x = 0 :=
      (E j).injective (by rw [hd, hy, map_zero])
    obtain ⟨z, hz⟩ := (hExact x).mp hx
    exact ⟨E (j + 2) z, by rw [← hd, hz]⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact TauCeti.koszulDifferential_koszulDifferential ψ j z

end HodgeAtoms
