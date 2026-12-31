module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Invariant.EquivalenceRelation.Local
public import TauCeti.RingTheory.Invariant.EquivalenceRelation.Rank
public section

open TensorProduct

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Auxiliary ring-level form of the fiber selection for
`finite_inertia_of_separated.affine_finite_etale_local_target_basis_fiber_selection`:
for an affine equivalence relation `Spec B ⇉ Spec A` (`RingHom.IsSpecEquivRel`) with `B` finite
projective over `A`, the numerators of the basis of the base change of the relation along the
localization of the ring of invariants at a prime give a tuple whose target-images form a basis
of every residue-field fiber over that prime. -/
theorem exists_basis_fibers_aux {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {t : A →+* B} (h : (algebraMap A B).IsSpecEquivRel t) [Module.Finite A B]
    [Module.Projective A B] :
    ∀ p : PrimeSpectrum (RingHom.eqLocus (algebraMap A B) t),
      ∃ (d : ℕ) (_ : 0 < d) (a : Fin d → A),
        ∀ q : PrimeSpectrum A,
          PrimeSpectrum.comap (RingHom.eqLocus (algebraMap A B) t).subtype q = p →
          let κ := q.asIdeal.ResidueField
          LinearIndependent κ (fun i => (1 : κ) ⊗ₜ[A] t (a i)) ∧
            Submodule.span κ (Set.range fun i => (1 : κ) ⊗ₜ[A] t (a i)) = ⊤ := by
  intro p
  let C' := Localization.AtPrime p.asIdeal
  letI : Algebra A (C' ⊗[(algebraMap A B).eqLocus t] A) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra B ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) :=
    Algebra.TensorProduct.rightAlgebra
  -- the base change along `C → C_p`; the relation stays an equivalence relation with local
  -- ring of invariants, and the base-changed `B` is finite projective (hence free) over `A'`
  obtain ⟨t', e, hSER', ht₁, ht₂, he⟩ := h.exists_baseChange_ringEquiv_eqLocus C'
  have hFin' : Module.Finite (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) :=
    Module.Finite.of_isPushout A B (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)
      (h := Algebra.IsPushout.symm inferInstance)
  have hProj' : Module.Projective (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) :=
    Module.Projective.of_isPushout A B (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)
      (h := Algebra.IsPushout.symm inferInstance)
  have hNC : Nontrivial (RingHom.eqLocus (algebraMap A B) t) := by
    refine ⟨(1 : RingHom.eqLocus (algebraMap A B) t), 0, ?_⟩
    intro h10
    exact Ideal.IsPrime.ne_top p.isPrime
      (Ideal.eq_top_iff_one _ |>.mpr (by rw [h10]; exact Ideal.zero_mem _))
  have hNTE : Nontrivial (RingHom.eqLocus (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)) t') := e.symm.toEquiv.nontrivial
  letI : IsLocalRing (RingHom.eqLocus (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)) t') :=
    IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hFree' : Module.Free (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) :=
    hSER'.free_of_projective_of_isLocalRing
  obtain ⟨bb, a', hbb⟩ := hSER'.exists_basis_eq_apply
  -- `A'` is a localization of `A`; the fibers are nonzero, so `0 < d`
  haveI hlocA : IsLocalization (Algebra.algebraMapSubmonoid A (p.asIdeal.primeCompl))
      (C' ⊗[(algebraMap A B).eqLocus t] A) := inferInstance
  -- the maps `A' → κ(q)` for primes `q` over `p`, extending `algebraMap`
  have hψex : ∀ q : PrimeSpectrum A,
      PrimeSpectrum.comap (RingHom.eqLocus (algebraMap A B) t).subtype q = p →
      ∃ ψ : (C' ⊗[(algebraMap A B).eqLocus t] A) →+* (q.asIdeal.ResidueField),
        ψ.comp (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A)) =
          algebraMap A (q.asIdeal.ResidueField) := by
    intro q hq
    have hcomapq : Ideal.comap (RingHom.eqLocus (algebraMap A B) t).subtype q.asIdeal =
        p.asIdeal := by
      rw [← PrimeSpectrum.comap_asIdeal]
      exact congrArg PrimeSpectrum.asIdeal hq
    have hunitq : ∀ m : Algebra.algebraMapSubmonoid A (p.asIdeal.primeCompl),
        IsUnit (algebraMap A (q.asIdeal.ResidueField) (m : A)) := by
      rintro ⟨m, hm⟩
      obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp hm
      apply isUnit_iff_ne_zero.mpr
      intro hzero
      rw [Ideal.algebraMap_residueField_eq_zero] at hzero
      have hmem : c ∈ p.asIdeal := by rw [← hcomapq, Ideal.mem_comap]; exact hzero
      exact Ideal.mem_primeCompl_iff.mp hc hmem
    exact ⟨IsLocalization.lift hunitq, IsLocalization.lift_comp hunitq⟩
  -- a point of `Spec A` over `p`, the induced map `A' → κ(p₁)`, and a retraction of `B'`
  obtain ⟨p₁, hp₁⟩ := h.comap_subtype_eqLocus_surjective p
  obtain ⟨ψ₁, hψ₁⟩ := hψex p₁ hp₁
  obtain ⟨z₁, -, -⟩ := hSER'.refl ψ₁
  have hNTB' : Nontrivial ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) :=
    nontrivial_of_ne _ _ (by
      intro h10
      have hz : z₁ (1 : (C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) = z₁ 0 :=
        congrArg z₁ h10
      rw [z₁.map_one, z₁.map_zero] at hz
      exact one_ne_zero hz)
  have hd : 0 < Module.finrank (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) := by
    by_contra hd0
    rw [not_lt, Nat.le_zero] at hd0
    have hcard : Fintype.card (Fin (Module.finrank (C' ⊗[(algebraMap A B).eqLocus t] A)
        ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B))) = 0 := by
      rw [Fintype.card_fin]
      exact hd0
    have himpty : IsEmpty (Fin (Module.finrank (C' ⊗[(algebraMap A B).eqLocus t] A)
        ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B))) := by
      rw [← Fintype.card_eq_zero_iff]
      exact hcard
    have hr : Set.range bb =
        (∅ : Set ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)) := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨i, -⟩ := Set.mem_range.mp hz
      exact himpty.elim i
    obtain ⟨x', y', hxy⟩ := hNTB'
    have htop := bb.span_eq
    rw [hr, Submodule.span_empty] at htop
    have hss : Subsingleton ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Submodule (C' ⊗[(algebraMap A B).eqLocus t] A) _) := by
        rw [htop]; exact Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule (C' ⊗[(algebraMap A B).eqLocus t] A) _) := by
        rw [htop]; exact Submodule.mem_top
      exact ((Submodule.mem_bot (C' ⊗[(algebraMap A B).eqLocus t] A)).mp ha).trans
        ((Submodule.mem_bot (C' ⊗[(algebraMap A B).eqLocus t] A)).mp hb).symm
    exact hxy (Subsingleton.elim x' y')
  -- the numerators of the localized basis give the tuple
  have hσex : ∀ i, ∃ (r : A) (m : Algebra.algebraMapSubmonoid A (p.asIdeal.primeCompl)),
      IsLocalization.mk' (C' ⊗[(algebraMap A B).eqLocus t] A) r m = a' i := fun i => by
    obtain ⟨r, m, hr⟩ := IsLocalization.exists_mk'_eq
      (Algebra.algebraMapSubmonoid A (p.asIdeal.primeCompl)) (a' i)
    exact ⟨r, m, hr⟩
  choose x σ hσ using hσex
  -- each denominator is the image of an element of the complement of `p`
  have hσc : ∀ i, ∃ c : RingHom.eqLocus (algebraMap A B) t,
      c ∉ p.asIdeal ∧ (σ i : A) = algebraMap (RingHom.eqLocus (algebraMap A B) t) A c := by
    intro i
    obtain ⟨c, hc, hcs⟩ := Submonoid.mem_map.mp (σ i).property
    exact ⟨c, hc, hcs.symm⟩
  choose c hcnp hcσ using hσc
  -- in `B'`, the image of `t (x i)` is `σ i • bb i`
  have hkey : ∀ i, t' (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) (x i)) =
      algebraMap _ _ (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) (σ i : A)) * bb i := by
    intro i
    have h1 := IsLocalization.mk'_spec (C' ⊗[(algebraMap A B).eqLocus t] A) (x i) (σ i)
    rw [hσ i] at h1
    have h2 := congrArg t' h1
    rw [map_mul, ← hbb i] at h2
    rw [← h2, mul_comm]
    congr 1
    have e1 := RingHom.congr_fun ht₁ (σ i : A)
    simp only [RingHom.comp_apply] at e1
    rw [e1]
    rw [hcσ i]
    have hc' : t (algebraMap (RingHom.eqLocus (algebraMap A B) t) A (c i)) =
        algebraMap A B (algebraMap (RingHom.eqLocus (algebraMap A B) t) A (c i)) :=
      (RingHom.mem_eqLocus.mp (c i).property).symm
    rw [hc']
    show (1 : C' ⊗[(algebraMap A B).eqLocus t] A) ⊗ₜ[A] (algebraMap A B _) =
      (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) _) ⊗ₜ[A] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one (A := B),
      Algebra.algebraMap_eq_smul_one (A := C' ⊗[(algebraMap A B).eqLocus t] A)]
    exact (TensorProduct.smul_tmul (R := A) (R' := A) (M := C' ⊗[(algebraMap A B).eqLocus t] A)
      (N := B) _ _ _).symm
  have hmain : ∀ q : PrimeSpectrum A,
      PrimeSpectrum.comap (RingHom.eqLocus (algebraMap A B) t).subtype q = p →
      let κ := q.asIdeal.ResidueField
      let v : Fin (Module.finrank (C' ⊗[(algebraMap A B).eqLocus t] A)
          ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)) → TensorProduct A κ B :=
        fun i => (1 : κ) ⊗ₜ[A] t (x i)
      LinearIndependent κ v ∧ Submodule.span κ (Set.range v) = ⊤ := by
    intro q hq
    -- the map `A' → κ(q)` extending `algebraMap`, and the transfer isomorphism
    obtain ⟨ψ, hψ⟩ := hψex q hq
    set κ := q.asIdeal.ResidueField with hκ
    letI : Algebra (C' ⊗[(algebraMap A B).eqLocus t] A) κ := ψ.toAlgebra
    have hASC : IsScalarTower A (C' ⊗[(algebraMap A B).eqLocus t] A) κ :=
      IsScalarTower.of_algebraMap_eq' hψ.symm
    set Θ := Algebra.TensorProduct.cancelBaseChange
      (R := A) (S := C' ⊗[(algebraMap A B).eqLocus t] A) (T := κ) (A := κ) (B := B) with hΘ
    -- the images of the denominators in `κ(q)` are units
    have hcomap : Ideal.comap (RingHom.eqLocus (algebraMap A B) t).subtype q.asIdeal =
        p.asIdeal := by
      rw [← PrimeSpectrum.comap_asIdeal]
      exact congrArg PrimeSpectrum.asIdeal hq
    have hunit : ∀ i, IsUnit (algebraMap A κ ((σ i : A))) := by
      intro i
      apply isUnit_iff_ne_zero.mpr
      intro hzero
      rw [hcσ i, Ideal.algebraMap_residueField_eq_zero] at hzero
      have hmem3 : (c i : RingHom.eqLocus (algebraMap A B) t) ∈ p.asIdeal := by
        rw [← hcomap, Ideal.mem_comap]; exact hzero
      exact Ideal.mem_primeCompl_iff.mp (hcnp i) hmem3
    -- the transfer (Stacks 03BM, local argument): through the cancellation isomorphism `Θ`,
    -- the vectors `1 ⊗ t (x i)` are the unit multiples `σ i • Θ (1 ⊗ bb i)` of a basis
    have hstep : LinearIndependent κ (fun i => (1 : κ) ⊗ₜ[A] t (x i)) ∧
        Submodule.span κ (Set.range fun i => (1 : κ) ⊗ₜ[A] t (x i)) = ⊤ := by
      -- the basis of `κ ⊗[A] B` transported along `Θ`, rescaled by the units `σ i`
      let w := (bb.baseChange κ).map Θ.toLinearEquiv
      have hw : ∀ i, (1 : κ) ⊗ₜ[A] t (x i) = (hunit i).unit • w i := by
        intro i
        rw [Units.smul_def, IsUnit.unit_spec]
        have e3 : (1 : κ) ⊗ₜ[A] t (x i) = Θ ((1 : κ) ⊗ₜ[C' ⊗[(algebraMap A B).eqLocus t] A]
            ((1 : C' ⊗[(algebraMap A B).eqLocus t] A) ⊗ₜ[A] t (x i))) := by
          rw [hΘ, Algebra.TensorProduct.cancelBaseChange_tmul]
          congr 1
          exact (one_smul (C' ⊗[(algebraMap A B).eqLocus t] A) (1 : κ)).symm
        rw [e3]
        have e5 := RingHom.congr_fun ht₁ (x i)
        simp only [RingHom.comp_apply] at e5
        have e6 : (1 : C' ⊗[(algebraMap A B).eqLocus t] A) ⊗ₜ[A] t (x i) =
            t' (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) (x i)) := e5.symm
        rw [e6, hkey i, ← Algebra.smul_def]
        have e7 : (1 : κ) ⊗ₜ[C' ⊗[(algebraMap A B).eqLocus t] A]
            ((algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) (σ i : A)) • bb i) =
            ((algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) (σ i : A)) • (1 : κ)) ⊗ₜ[
              C' ⊗[(algebraMap A B).eqLocus t] A] bb i :=
          (TensorProduct.smul_tmul (R := C' ⊗[(algebraMap A B).eqLocus t] A)
            (R' := C' ⊗[(algebraMap A B).eqLocus t] A) (M := κ) _ _ _).symm
        rw [e7]
        rw [Algebra.smul_def, mul_one]
        have e4 : algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A) κ
            (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A) (σ i : A)) =
            algebraMap A κ (σ i : A) := RingHom.congr_fun hψ _
        rw [e4, ← mul_one (algebraMap A κ (σ i : A)), ← smul_eq_mul, ← TensorProduct.smul_tmul',
          map_smul]
        simp [w, Module.Basis.map_apply, Module.Basis.baseChange_apply]
      have hv : (fun i => (1 : κ) ⊗ₜ[A] t (x i)) = ⇑(w.unitsSMul fun i => (hunit i).unit) :=
        funext fun i => by rw [Module.Basis.unitsSMul_apply, hw i]
      rw [hv]
      exact ⟨(w.unitsSMul _).linearIndependent, (w.unitsSMul _).span_eq⟩
    exact hstep
  exact ⟨Module.finrank (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B), hd, x, hmain⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
