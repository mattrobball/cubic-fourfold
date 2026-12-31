module

meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Complex.Orientation
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
import HodgeAtoms.Nodes.change.ker_orientation_quotient_first_basis

public section

namespace HodgeAtoms

open Module

/-- For a short exact sequence of complex vector spaces of complex dimensions `m`, `m + 1`, `1`,
the quotient-first kernel orientation of the underlying real maps, from the reindexed complex
orientations of the ambient space and the quotient, is the reindexed complex orientation of the
source. The real indices are those of `real_realization_zero_locus_data`. -/
@[blueprint "real_realization_complex_kernel_orientation"]
theorem kerOrientationQuotientFirst_complex {m : ℕ}
    {E V C : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℝ V]
    [AddCommGroup C] [Module ℂ C] [Module ℝ C] [IsScalarTower ℝ ℂ C]
    [FiniteDimensional ℂ C] [FiniteDimensional ℝ C]
    {f : E →ₗ[ℂ] V} {g : V →ₗ[ℂ] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hE : finrank ℂ E = m) (hV : finrank ℂ V = m + 1) (hC : finrank ℂ C = 1) :
    kerOrientationQuotientFirst (m := (2 * (m + 1)) - (1 + 1)) (n := 1 + 1)
        (f := f.restrictScalars ℝ) (g := g.restrictScalars ℝ)
        hf hfg hg
        (Orientation.reindex ℝ V (finCongr (by rw [hV]; omega))
          (TauCeti.complexOrientation V))
        (Orientation.reindex ℝ C (finCongr (by rw [hC]))
          (TauCeti.complexOrientation C))
        (by rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hE]; omega)
        (by rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hC]) =
      Orientation.reindex ℝ E (finCongr (by rw [hE]; omega))
        (TauCeti.complexOrientation E) := by
  have hmR : finrank ℝ E = (2 * (m + 1)) - (1 + 1) := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hE]; omega
  have hnR : finrank ℝ C = 1 + 1 := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hC]
  -- Complex bases of `E` and `C`, and a complex-linear section `σ` of `g`.
  let aC : Basis (Fin m) ℂ E := Module.finBasisOfFinrankEq ℂ E hE
  let cC : Basis (Fin 1) ℂ C := Module.finBasisOfFinrankEq ℂ C hC
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective g
    (LinearMap.range_eq_top.mpr hg)
  have hgσ : ∀ c : C, g (σ c) = c := fun c => by
    have h := LinearMap.congr_fun hσ c
    simpa using h
  have hgf : ∀ x : E, g (f x) = 0 := fun x => (hfg (f x)).mpr ⟨x, rfl⟩
  have hker : ∀ w : V, g w = 0 → ∃ e : E, f e = w := fun w hw => (hfg w).mp hw
  -- The equivalence `C × E ≃ V` sending `(c, e)` to `σ c + f e`.
  let ψ : C × E →ₗ[ℂ] V := LinearMap.coprod σ f
  have hψ : ∀ p : C × E, ψ p = σ p.1 + f p.2 := fun p => LinearMap.coprod_apply σ f p
  have hψinj : Function.Injective ψ := by
    intro p q hpq
    have h1 : p.1 = q.1 := by
      have h := congrArg g hpq
      simp only [hψ, map_add, hgσ, hgf] at h
      simpa using h
    have h2 : p.2 = q.2 := by
      apply hf
      have h : σ p.1 + f p.2 = σ q.1 + f q.2 := by
        rw [← hψ p, ← hψ q]; exact hpq
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  have hψsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨e, he⟩ := hker (v - σ (g v)) (by simp [map_sub, hgσ])
    refine ⟨(g v, e), ?_⟩
    rw [hψ, he]
    simp
  let ψe : (C × E) ≃ₗ[ℂ] V := LinearEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩
  have hψe : ∀ p : C × E, ψe p = ψ p := fun p =>
    LinearEquiv.ofBijective_apply (f := ψ) (hf := ⟨hψinj, hψsurj⟩) p
  -- The complex basis of `V`: the section of the `C` basis vector first, then `f` of `aC`.
  let bC' : Basis (Fin 1 ⊕ Fin m) ℂ V := (cC.prod aC).map ψe
  have hbC'_inl : ∀ i : Fin 1, bC' (Sum.inl i) = σ (cC i) := by
    intro i
    simp [bC', hψe, hψ]
  have hbC'_inr : ∀ j : Fin m, bC' (Sum.inr j) = f (aC j) := by
    intro j
    simp [bC', hψe, hψ]
  let eSum : (Fin 1 ⊕ Fin m) ≃ Fin (1 + m) := finSumFinEquiv
  let bC : Basis (Fin (1 + m)) ℂ V := bC'.reindex eSum
  have hbC0 : bC 0 = σ (cC 0) := by
    have hidx : eSum.symm (0 : Fin (1 + m)) = Sum.inl (0 : Fin 1) := by
      apply eSum.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [eSum, finSumFinEquiv]
    have happ : bC 0 = bC' (eSum.symm 0) := Basis.reindex_apply bC' eSum 0
    rw [happ, hidx, hbC'_inl]
  have hbCnat : ∀ j : Fin m, bC (Fin.natAdd 1 j) = f (aC j) := by
    intro j
    have hidx : eSum.symm (Fin.natAdd 1 j) = Sum.inr j := by
      apply eSum.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [eSum, finSumFinEquiv]
    have happ : bC (Fin.natAdd 1 j) = bC' (eSum.symm (Fin.natAdd 1 j)) :=
      Basis.reindex_apply bC' eSum _
    rw [happ, hidx, hbC'_inr]
  -- The real index equivalences and the three real bases.
  let eA : Fin m × Fin 2 ≃ Fin ((2 * (m + 1)) - (1 + 1)) :=
    (TauCeti.complexRealIndexEquiv m).trans (finCongr (by omega))
  let eC : Fin 1 × Fin 2 ≃ Fin (1 + 1) :=
    (TauCeti.complexRealIndexEquiv 1).trans (finCongr (by omega))
  let eB : Fin (1 + m) × Fin 2 ≃ Fin ((1 + 1) + ((2 * (m + 1)) - (1 + 1))) :=
    (TauCeti.complexRealIndexEquiv (1 + m)).trans (finCongr (by omega))
  let aR : Basis (Fin ((2 * (m + 1)) - (1 + 1))) ℝ E := aC.complexToReal.reindex eA
  let cR : Basis (Fin (1 + 1)) ℝ C := cC.complexToReal.reindex eC
  let bR : Basis (Fin ((1 + 1) + ((2 * (m + 1)) - (1 + 1)))) ℝ V :=
    bC.complexToReal.reindex eB
  -- Each real basis computes the corresponding complex orientation.
  have haO : aR.orientation =
      Orientation.reindex ℝ E (finCongr (by rw [hE]; omega)) (TauCeti.complexOrientation E) := by
    show (aC.complexToReal.reindex eA).orientation = _
    rw [Basis.orientation_reindex]
    show Orientation.reindex ℝ E
        ((TauCeti.complexRealIndexEquiv m).trans (finCongr (by omega)))
        aC.complexToReal.orientation = _
    rw [Orientation.reindex_trans, aC.complexOrientation_eq_reindex hE.symm,
      Orientation.reindex_finCongr_reindex_finCongr]
  have hcO : cR.orientation =
      Orientation.reindex ℝ C (finCongr (by rw [hC])) (TauCeti.complexOrientation C) := by
    show (cC.complexToReal.reindex eC).orientation = _
    rw [Basis.orientation_reindex]
    show Orientation.reindex ℝ C
        ((TauCeti.complexRealIndexEquiv 1).trans (finCongr (by omega)))
        cC.complexToReal.orientation = _
    rw [Orientation.reindex_trans, cC.complexOrientation_eq_reindex hC.symm,
      Orientation.reindex_finCongr_reindex_finCongr]
  have hbO : bR.orientation =
      Orientation.reindex ℝ V (finCongr (by rw [hV]; omega)) (TauCeti.complexOrientation V) := by
    show (bC.complexToReal.reindex eB).orientation = _
    rw [Basis.orientation_reindex]
    show Orientation.reindex ℝ V
        ((TauCeti.complexRealIndexEquiv (1 + m)).trans (finCongr (by omega)))
        bC.complexToReal.orientation = _
    rw [Orientation.reindex_trans,
      bC.complexOrientation_eq_reindex (show 1 + m = finrank ℂ V by omega),
      Orientation.reindex_finCongr_reindex_finCongr]
  -- The quotient-first basis conditions.
  have hbc : ∀ j : Fin (1 + 1),
      (g.restrictScalars ℝ) (bR (Fin.castAdd ((2 * (m + 1)) - (1 + 1)) j)) = cR j := by
    intro j
    obtain ⟨⟨i, k⟩, rfl⟩ := eC.surjective j
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hcRval : cR (eC ((0 : Fin 1), k)) = Complex.basisOneI k • cC 0 := by
      have happ : cR (eC (0, k)) = cC.complexToReal (eC.symm (eC (0, k))) :=
        Basis.reindex_apply cC.complexToReal eC _
      rw [happ, Equiv.symm_apply_apply, Module.Basis.complexToReal_apply]
    have hbRval : bR (Fin.castAdd ((2 * (m + 1)) - (1 + 1)) (eC (0, k))) =
        Complex.basisOneI k • σ (cC 0) := by
      have hidx : eB.symm (Fin.castAdd ((2 * (m + 1)) - (1 + 1)) (eC (0, k))) =
          ((0 : Fin (1 + m)), k) := by
        apply eB.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [eB, eC, Equiv.trans_apply, finCongr_apply_coe, Fin.val_castAdd,
          TauCeti.complexRealIndexEquiv_apply_val]
        simp
      have happ : bR (Fin.castAdd ((2 * (m + 1)) - (1 + 1)) (eC (0, k))) =
          bC.complexToReal
            (eB.symm (Fin.castAdd ((2 * (m + 1)) - (1 + 1)) (eC (0, k)))) :=
        Basis.reindex_apply bC.complexToReal eB _
      rw [happ, hidx, Module.Basis.complexToReal_apply, hbC0]
    rw [hbRval, hcRval]
    show g (Complex.basisOneI k • σ (cC 0)) = Complex.basisOneI k • cC 0
    rw [map_smul, hgσ]
  have hba : ∀ i : Fin ((2 * (m + 1)) - (1 + 1)),
      bR (Fin.natAdd (1 + 1) i) = (f.restrictScalars ℝ) (aR i) := by
    intro i
    obtain ⟨⟨j, k⟩, rfl⟩ := eA.surjective i
    have haRval : aR (eA (j, k)) = Complex.basisOneI k • aC j := by
      have happ : aR (eA (j, k)) = aC.complexToReal (eA.symm (eA (j, k))) :=
        Basis.reindex_apply aC.complexToReal eA _
      rw [happ, Equiv.symm_apply_apply, Module.Basis.complexToReal_apply]
    have hbRval : bR (Fin.natAdd (1 + 1) (eA (j, k))) =
        Complex.basisOneI k • f (aC j) := by
      have hidx : eB.symm (Fin.natAdd (1 + 1) (eA (j, k))) = (Fin.natAdd 1 j, k) := by
        apply eB.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [eB, eA, Equiv.trans_apply, finCongr_apply_coe, Fin.val_natAdd,
          TauCeti.complexRealIndexEquiv_apply_val]
        omega
      have happ : bR (Fin.natAdd (1 + 1) (eA (j, k))) =
          bC.complexToReal (eB.symm (Fin.natAdd (1 + 1) (eA (j, k)))) :=
        Basis.reindex_apply bC.complexToReal eB _
      rw [happ, hidx, Module.Basis.complexToReal_apply, hbCnat]
    rw [hbRval, haRval]
    show Complex.basisOneI k • f (aC j) = f (Complex.basisOneI k • aC j)
    rw [map_smul]
  have hker := kerOrientationQuotientFirst_basis (f := f.restrictScalars ℝ)
    (g := g.restrictScalars ℝ) hf hfg hg hmR hnR aR cR bR hbc hba
  rw [hbO, hcO, haO] at hker
  exact hker

end HodgeAtoms
