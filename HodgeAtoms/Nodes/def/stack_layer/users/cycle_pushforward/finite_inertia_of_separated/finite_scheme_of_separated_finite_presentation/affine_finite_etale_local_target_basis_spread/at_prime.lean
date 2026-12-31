module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Flat.LocallyFree
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Ring

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- If `1 ⊗ t#(a i)` form a basis of `κ(p₀) ⊗_{Γ(U),s#} Γ(R)`, then the images of `t#(a i)`
form a basis after localizing near `p₀`. The fiber uses the `Γ(U)`-algebra structure on `Γ(R)`
induced by `s`. -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_local_target_basis_spread_at_prime"]
theorem affine_finite_etale_local_target_basis_spread_at_prime
    {U R : Scheme.{u}} [IsAffine U] [IsAffine R]
    {s t : R ⟶ U} (hRel : EtaleEquivRel s t) [IsFinite s] [IsFinite t]
    (p₀ : PrimeSpectrum Γ(U, ⊤))
    (d : ℕ) (hd : 0 < d) (a : Fin d → Γ(U, ⊤))
    (hFiber :
      letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
      let κp := p₀.asIdeal.ResidueField
      let v : Fin d → TensorProduct Γ(U, ⊤) κp Γ(R, ⊤) := fun i =>
        (1 : κp) ⊗ₜ[Γ(U, ⊤)] ((t.appTop).hom (a i))
      LinearIndependent κp v ∧ Submodule.span κp (Set.range v) = ⊤) :
    ∃ (g : Γ(U, ⊤)) (_ : g ∉ p₀.asIdeal),
      let Ag := Localization.Away g
      let Bg := Localization.Away ((s.appTop).hom g)
      let σg : Ag →+* Bg := IsLocalization.map Bg (s.appTop).hom
        (show Submonoid.powers g ≤
            Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom g)) from
          Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom g)))
      letI : Algebra Ag Bg := σg.toAlgebra
      let v : Fin d → Bg := fun i => algebraMap Γ(R, ⊤) Bg ((t.appTop).hom (a i))
      LinearIndependent Ag v ∧ Submodule.span Ag (Set.range v) = ⊤ := by
  let A := Γ(U, ⊤)
  let B := Γ(R, ⊤)
  letI : Algebra A B := (s.appTop).hom.toAlgebra
  have : Etale s := hRel.etale_s
  haveI hfin : Module.Finite A B := s.finite_appTop
  haveI hflat : Module.Flat A B := HasRingHomProperty.appTop @Flat s inferInstance
  have hfp' : Algebra.FinitePresentation A B :=
    HasRingHomProperty.appTop @LocallyOfFinitePresentation s inferInstance
  have hfpm : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  classical
  obtain ⟨hLI, hSpan⟩ := hFiber
  let b : Fin d → B := fun i ↦ (t.appTop).hom (a i)
  -- Step 1: the fiber basis gives a basis over the local ring S' at p₀
  let S' := Localization.AtPrime p₀.asIdeal
  let κ := p₀.asIdeal.ResidueField
  have hS'nz : Nontrivial S' := IsLocalization.AtPrime.nontrivial S' p₀.asIdeal
  haveI := hS'nz
  let v' : Fin d → TensorProduct A S' B := fun i ↦ (1 : S') ⊗ₜ[A] b i
  have hBiκ : Function.Bijective (Finsupp.linearCombination κ (fun i ↦ (1 : κ) ⊗ₜ[A] b i)) :=
    ⟨(linearIndependent_iff_injective_finsuppLinearCombination).mp hLI,
     (span_range_eq_top_iff_surjective_finsuppLinearCombination _).mp hSpan⟩
  let heb : (κ ⊗[S'] TensorProduct A S' B) ≃ₗ[κ] κ ⊗[A] B :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A S' κ κ B
  have heb_apply (i : Fin d) : heb ((1 : κ) ⊗ₜ[S'] v' i) = (1 : κ) ⊗ₜ[A] b i := by
    show (TensorProduct.AlgebraTensorModule.cancelBaseChange A S' κ κ B)
      ((1 : κ) ⊗ₜ[S'] ((1 : S') ⊗ₜ[A] b i)) = (1 : κ) ⊗ₜ[A] b i
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
    simp
  have hBiκ' : Function.Bijective
      (Finsupp.linearCombination κ (fun i ↦ (1 : κ) ⊗ₜ[S'] v' i)) := by
    have hv : (fun i ↦ (1 : κ) ⊗ₜ[S'] v' i)
        = heb.symm.toLinearMap ∘ (fun i ↦ (1 : κ) ⊗ₜ[A] b i) := by
      funext i
      show (1 : κ) ⊗ₜ[S'] v' i = heb.symm.toLinearMap ((1 : κ) ⊗ₜ[A] b i)
      rw [← heb_apply i]
      exact (LinearEquiv.symm_apply_apply heb _).symm
    rw [hv, Finsupp.linearCombination_linear_comp]
    exact heb.symm.bijective.comp hBiκ
  have hBiS' : Function.Bijective (Finsupp.linearCombination S' v') :=
    Module.IsLocalRing.linearCombination_bijective_of_flat (v := v') hBiκ'
  have hLIS' : LinearIndependent S' v' :=
    (linearIndependent_iff_injective_finsuppLinearCombination).mpr hBiS'.1
  have hSpanS' : Submodule.span S' (Set.range v') = ⊤ :=
    (span_range_eq_top_iff_surjective_finsuppLinearCombination S').mpr hBiS'.2
  have hfinrankS' : Module.finrank S' (TensorProduct A S' B) = d := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hLIS' hSpanS'.ge)]
    simp
  have hFreeS' : Module.Free S' (TensorProduct A S' B) :=
    Module.Free.of_basis (Module.Basis.mk hLIS' hSpanS'.ge)
  haveI := hFreeS'
  -- Step 2: spread out, extending to a localization away from r ∉ p₀
  let S₀ := p₀.asIdeal.primeCompl
  have hs₀ : ∀ {c : A}, c ∈ S₀ ↔ c ∉ p₀.asIdeal := fun {c} ↦ Ideal.mem_primeCompl_iff
  obtain ⟨r, hrS, hfree_r, hfin_r⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers S₀ (TensorProduct.mk A S' B 1) S'
  let Ar := Localization (Submonoid.powers r)
  let e₁ := LocalizedModule.equivTensorProduct (Submonoid.powers r) B
  have hfreeAr : Module.Free Ar (Ar ⊗[A] B) := Module.Free.of_equiv' hfree_r e₁
  have hfinAr : Module.finrank Ar (Ar ⊗[A] B) = d := by
    rw [← e₁.finrank_eq, hfin_r, hfinrankS']
  haveI := hfreeAr
  -- Step 3: express the images of the generators mod p₀ with denominators in S₀
  obtain ⟨T, hTspan⟩ := hfin.fg_top
  have hl (m : B) : ∃ l : Fin d →₀ S',
      Finsupp.linearCombination S' v' l = (1 : S') ⊗ₜ[A] m := hBiS'.2 _
  choose l hl using hl
  set x : B → Fin d → A := fun m i ↦ (IsLocalization.sec S₀ (l m i)).1 with hx
  set y : B → Fin d → A := fun m i ↦ ((IsLocalization.sec S₀ (l m i)).2 : A) with hy
  have hy_mem (m : B) (i : Fin d) : y m i ∈ S₀ := (IsLocalization.sec S₀ (l m i)).2.2
  have hy_eq (m : B) (i : Fin d) :
      l m i = IsLocalization.mk' S' (x m i) ⟨y m i, hy_mem m i⟩ :=
    (IsLocalization.mk'_sec (M := S₀) (S := S') (l m i)).symm
  have hyspec (m : B) (i : Fin d) :
      algebraMap A S' (y m i) * l m i = algebraMap A S' (x m i) := by
    rw [hy_eq m i]
    exact IsLocalization.mk'_spec' S' (x m i) ⟨y m i, hy_mem m i⟩
  set u : A := (T.product Finset.univ).prod fun p ↦ y p.1 p.2 with hu
  have hu_mem : u ∈ S₀ :=
    prod_mem (fun p _ ↦ hy_mem p.1 p.2)
  set u' : B → Fin d → A := fun m i ↦
    ∏ p ∈ (T.product Finset.univ).erase (m, i), y p.1 p.2 with hu'
  have hui (m : B) (hm : m ∈ T) (i : Fin d) : u = y m i * u' m i := by
    rw [hu, hu']
    exact (Finset.mul_prod_erase _ _ (Finset.mk_mem_product hm (Finset.mem_univ i))).symm
  -- The coefficient of `v' i` in the S'-relation, cleared of denominators
  have hc' (m : B) (hm : m ∈ T) (i : Fin d) :
      algebraMap A S' u * l m i = algebraMap A S' (x m i * u' m i) := by
    have h1 : algebraMap A S' u * l m i
        = algebraMap A S' (y m i) * l m i * algebraMap A S' (u' m i) := by
      rw [hui m hm i, map_mul]
      ring
    rw [h1, hyspec, ← map_mul]
  set c' : B → Fin d → A := fun m i ↦ if l m i = 0 then 0 else x m i * u' m i with hc'def
  have hR1 (m : B) (hm : m ∈ T) :
      algebraMap A S' u • ((1 : S') ⊗ₜ[A] m) =
        ∑ i : Fin d, algebraMap A S' (c' m i) • v' i := by
    have h1 : (1 : S') ⊗ₜ[A] m = Finsupp.linearCombination S' v' (l m) := (hl m).symm
    have hsupp : algebraMap A S' u • l m ∈
        Finsupp.supported S' S' (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)) :=
      (Finsupp.mem_supported S' _).mpr (Finset.coe_subset.mpr (Finset.subset_univ _))
    rw [h1, ← LinearMap.map_smul,
      Finsupp.linearCombination_apply_of_mem_supported S' hsupp]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases hl0 : l m i = 0
    · have h0 : c' m i = 0 := by simp [hc'def, hl0]
      simp [Finsupp.smul_apply, smul_eq_mul, hl0, h0]
    · have hEq : c' m i = x m i * u' m i := by simp [hc'def, if_neg hl0]
      rw [Finsupp.smul_apply, smul_eq_mul, hc' m hm i, hEq]
  -- Step 4: the relation descends to B after multiplying by an element of S₀
  have hq0 (m : B) (hm : m ∈ T) :
      (TensorProduct.mk A S' B 1)
        (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i) = 0 := by
    have h₁ : (TensorProduct.mk A S' B 1) (algebraMap A B u * m)
        = algebraMap A S' u • (1 : S') ⊗ₜ[A] m := by
      rw [show (algebraMap A B u * m) = u • m from rfl, map_smul]
      simp
    have h₂ (i : Fin d) : (TensorProduct.mk A S' B 1) (algebraMap A B (c' m i) * b i)
        = algebraMap A S' (c' m i) • v' i := by
      rw [show (algebraMap A B (c' m i) * b i) = c' m i • b i from rfl, map_smul,
        TensorProduct.mk_apply]
      exact (IsScalarTower.algebraMap_smul _ _ _).symm
    rw [map_sub, map_sum, h₁]
    simp only [h₂]
    rw [hR1 m hm, sub_self]
  have hTor : ∀ m ∈ T, ∃ h ∈ S₀,
      algebraMap A B h * (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i)
        = 0 := by
    intro m hm
    obtain ⟨h, hh0⟩ := (IsLocalizedModule.eq_zero_iff S₀ (TensorProduct.mk A S' B 1)).mp
      (hq0 m hm)
    exact ⟨h.1, h.2, by
      rw [Submonoid.smul_def, Algebra.smul_def] at hh0
      exact hh0⟩
  classical
  let c : B → A := fun m ↦ if hm : m ∈ T then (hTor m hm).choose else 1
  have hc_mem (m : B) (hm : m ∈ T) : c m ∈ S₀ := by
    show (if hm' : m ∈ T then (hTor m hm').choose else 1) ∈ S₀
    rw [dite_eq_left hm]
    exact (hTor m hm).choose_spec.1
  have hc_zero (m : B) (hm : m ∈ T) :
      algebraMap A B (c m) *
        (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i) = 0 := by
    show algebraMap A B (if hm' : m ∈ T then (hTor m hm').choose else 1) *
        (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i) = 0
    rw [dite_eq_left hm]
    exact (hTor m hm).choose_spec.2
  set htot : A := ∏ m ∈ T, c m with hhtot
  have htot_mem : htot ∈ S₀ :=
    prod_mem (fun m hm ↦ hc_mem m hm)
  have hTorB (m : B) (hm : m ∈ T) :
      algebraMap A B htot *
        (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i) = 0 := by
    rw [hhtot, ← Finset.mul_prod_erase T c hm, map_mul]
    calc algebraMap A B (c m) * algebraMap A B (∏ n ∈ T.erase m, c n)
          * (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i)
        = algebraMap A B (∏ n ∈ T.erase m, c n)
          * (algebraMap A B (c m)
            * (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i)) := by ring
      _ = 0 := by rw [hc_zero m hm, mul_zero]
  -- Step 5: the base-changed family spans after inverting g
  let g : A := r * (htot * u)
  have hgS₀ : g ∈ S₀ := mul_mem hrS (mul_mem htot_mem hu_mem)
  have hgnz : g ∉ p₀.asIdeal := hs₀.mp hgS₀
  let Ag := Localization.Away g
  let Bg := Localization.Away ((s.appTop).hom g)
  letI : Algebra Ag Bg := (IsLocalization.map Bg (s.appTop).hom
    (show Submonoid.powers g ≤ Submonoid.comap (s.appTop).hom
        (Submonoid.powers ((s.appTop).hom g)) from
      Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom g)))).toAlgebra
  let v : Fin d → Bg := fun i ↦ algebraMap B Bg ((t.appTop).hom (a i))
  have huAg : IsUnit (algebraMap A Ag u) :=
    IsLocalization.Away.isUnit_of_dvd g ⟨r * htot, by
      show r * (htot * u) = u * (r * htot); ring⟩
  have htotAg : IsUnit (algebraMap A Ag htot) :=
    IsLocalization.Away.isUnit_of_dvd g ⟨r * u, by
      show r * (htot * u) = htot * (r * u); ring⟩
  have hAgAg : IsUnit (algebraMap A Ag g) := IsLocalization.Away.isUnit_of_dvd g (dvd_refl g)
  have hcomp (a : A) : algebraMap Ag Bg (algebraMap A Ag a) = algebraMap B Bg (algebraMap A B a) :=
    IsLocalization.map_eq _ a
  have hsumT (m : B) (hm : m ∈ T) :
      algebraMap Ag Bg (algebraMap A Ag u) * algebraMap B Bg m
        = ∑ i : Fin d, algebraMap Ag Bg (algebraMap A Ag (c' m i)) * v i := by
    have hh2 : algebraMap Ag Bg (algebraMap A Ag htot) *
        algebraMap B Bg (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i)
        = 0 := by
      have h3 := congrArg (algebraMap B Bg) (hTorB m hm)
      rwa [map_mul, ← hcomp htot, map_zero] at h3
    set Z := algebraMap B Bg
        (algebraMap A B u * m - ∑ i : Fin d, algebraMap A B (c' m i) * b i) with hZdef
    have hinv : algebraMap Ag Bg ((algebraMap A Ag htot)⁻¹ʳ) *
        algebraMap Ag Bg (algebraMap A Ag htot) = 1 := by
      have h := Ring.inverse_mul_cancel (algebraMap A Ag htot) htotAg
      calc algebraMap Ag Bg ((algebraMap A Ag htot)⁻¹ʳ) * algebraMap Ag Bg (algebraMap A Ag htot)
          = algebraMap Ag Bg ((algebraMap A Ag htot)⁻¹ʳ * algebraMap A Ag htot) :=
            (map_mul _ _ _).symm
        _ = 1 := by rw [h, map_one]
    have hZ : Z = 0 := by
      calc Z = 1 * Z := (one_mul Z).symm
        _ = (algebraMap Ag Bg ((algebraMap A Ag htot)⁻¹ʳ)
              * algebraMap Ag Bg (algebraMap A Ag htot)) * Z := by rw [hinv]
        _ = algebraMap Ag Bg ((algebraMap A Ag htot)⁻¹ʳ)
              * (algebraMap Ag Bg (algebraMap A Ag htot) * Z) := by rw [mul_assoc]
        _ = 0 := by rw [hh2, mul_zero]
    have hX : algebraMap B Bg (algebraMap A B u * m)
        = algebraMap Ag Bg (algebraMap A Ag u) * algebraMap B Bg m := by
      rw [map_mul, ← hcomp u]
    have hY : (∑ i : Fin d, algebraMap B Bg (algebraMap A B (c' m i) * b i))
        = ∑ i : Fin d, algebraMap Ag Bg (algebraMap A Ag (c' m i)) * v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← hcomp (c' m i)]
    have hZexp : Z = algebraMap Ag Bg (algebraMap A Ag u) * algebraMap B Bg m
        - ∑ i : Fin d, algebraMap Ag Bg (algebraMap A Ag (c' m i)) * v i := by
      rw [hZdef, map_sub, map_sum, hX, hY]
    rw [hZexp] at hZ
    exact sub_eq_zero.mp hZ
  have hinv : algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ) *
      algebraMap Ag Bg (algebraMap A Ag u) = 1 := by
    have h := Ring.inverse_mul_cancel (algebraMap A Ag u) huAg
    calc algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ) * algebraMap Ag Bg (algebraMap A Ag u)
        = algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ * algebraMap A Ag u) :=
          (map_mul _ _ _).symm
      _ = 1 := by rw [h, map_one]
  -- Claim A: each generator of B maps into the span of the images of the fiber basis
  have hClaimA (m : B) (hm : m ∈ T) :
      algebraMap B Bg m ∈ Submodule.span Ag (Set.range v) := by
    let cₘ : Fin d → Ag := fun i ↦ (algebraMap A Ag u)⁻¹ʳ * algebraMap A Ag (c' m i)
    have hkey (i : Fin d) :
        cₘ i • v i
          = algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ)
              * (algebraMap Ag Bg (algebraMap A Ag (c' m i)) * v i) := by
      show ((algebraMap A Ag u)⁻¹ʳ * algebraMap A Ag (c' m i)) • v i = _
      rw [Algebra.smul_def, map_mul (algebraMap Ag Bg), mul_assoc]
    have hu1 : algebraMap Ag Bg (algebraMap A Ag u) *
        algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ) = 1 := by
      have h := Ring.mul_inverse_cancel (algebraMap A Ag u) huAg
      calc algebraMap Ag Bg (algebraMap A Ag u) * algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ)
          = algebraMap Ag Bg (algebraMap A Ag u * (algebraMap A Ag u)⁻¹ʳ) :=
            (map_mul _ _ _).symm
        _ = 1 := by rw [h, map_one]
    have h2 : algebraMap B Bg m = ∑ i : Fin d, cₘ i • v i := by
      have h3 := congrArg (fun z ↦ algebraMap Ag Bg ((algebraMap A Ag u)⁻¹ʳ) * z) (hsumT m hm)
      rw [← mul_assoc, hinv, one_mul, Finset.mul_sum] at h3
      rw [Finset.sum_congr rfl fun i _ ↦ (hkey i).symm] at h3
      exact h3
    rw [h2]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  -- Claim B: every element of B maps into the span (same A-combination)
  have hClaimB (m : B) : algebraMap B Bg m ∈ Submodule.span Ag (Set.range v) := by
    have hmR : m ∈ Submodule.span A (Set.range (fun t : ↥T => (t : B))) := by
      have hset : Set.range (fun t : ↥T => (t : B)) = (T : Set B) :=
        Set.ext fun b => ⟨fun ⟨t, he⟩ => he ▸ t.2, fun hb => ⟨⟨b, hb⟩, rfl⟩⟩
      rw [hset, hTspan]
      exact Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmR
    have hf' : m = Finsupp.linearCombination A (fun t : ↥T => (t : B)) f := hf.symm
    have hsum : algebraMap B Bg (Finsupp.linearCombination A (fun t : ↥T => (t : B)) f)
        = ∑ t ∈ f.support, algebraMap B Bg (f t • (t : B)) := by
      rw [Finsupp.linearCombination_apply]
      show algebraMap B Bg (∑ t ∈ f.support, f t • (t : B)) = _
      rw [map_sum]
    rw [hf', hsum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    have hsmul : algebraMap B Bg (f t • (t : B))
        = algebraMap Ag Bg (algebraMap A Ag (f t)) * algebraMap B Bg (t : B) := by
      calc algebraMap B Bg (f t • (t : B))
          = algebraMap B Bg (algebraMap A B (f t) * (t : B)) := by
            rw [Algebra.smul_def]
        _ = algebraMap B Bg (algebraMap A B (f t)) * algebraMap B Bg (t : B) :=
            map_mul _ _ _
        _ = algebraMap Ag Bg (algebraMap A Ag (f t)) * algebraMap B Bg (t : B) :=
            congrArg (· * algebraMap B Bg (t : B)) (hcomp (f t)).symm
    rw [hsmul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hClaimA (t : B) t.2)
  -- Claim C: every element of Bg is a unit multiple of an element of the image of B
  have hClaimC (z : Bg) : z ∈ Submodule.span Ag (Set.range v) := by
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers ((s.appTop).hom g)) z
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (y : B) ((s.appTop).hom g)).mp y.2
    have hyc : algebraMap B Bg (y : B) = (algebraMap Ag Bg (algebraMap A Ag g)) ^ n := by
      rw [← hn, map_pow]
      exact congrArg (· ^ n) (hcomp g).symm
    have hz2 : algebraMap Ag Bg (algebraMap A Ag g) ^ n *
        IsLocalization.mk' Bg x y
        = algebraMap B Bg x := by
      rw [← hyc, mul_comm, ← IsLocalization.mk'_spec Bg x y]
    have hwinv : algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ) *
        algebraMap Ag Bg (algebraMap A Ag g) = 1 := by
      have h := Ring.inverse_mul_cancel (algebraMap A Ag g) hAgAg
      calc algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ) * algebraMap Ag Bg (algebraMap A Ag g)
          = algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ * algebraMap A Ag g) :=
            (map_mul _ _ _).symm
        _ = 1 := by rw [h, map_one]
    have hw : algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ ^ n) *
        algebraMap Ag Bg (algebraMap A Ag g) ^ n = 1 := by
      rw [map_pow, ← mul_pow, hwinv, one_pow]
    have hz3 : IsLocalization.mk' Bg x y
        = ((algebraMap A Ag g)⁻¹ʳ ^ n) • algebraMap B Bg x := by
      show IsLocalization.mk' Bg x y
          = algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ ^ n) * algebraMap B Bg x
      calc IsLocalization.mk' Bg x y
          = IsLocalization.mk' Bg x y * 1 := (mul_one _).symm
        _ = IsLocalization.mk' Bg x y *
              (algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ ^ n)
              * algebraMap Ag Bg (algebraMap A Ag g) ^ n) := by rw [hw, mul_one]
        _ = (IsLocalization.mk' Bg x y *
              algebraMap Ag Bg (algebraMap A Ag g) ^ n)
              * algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ ^ n) := by ring
        _ = algebraMap B Bg x * algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ ^ n) := by
            rw [show IsLocalization.mk' Bg x y *
                algebraMap Ag Bg (algebraMap A Ag g) ^ n
                = algebraMap B Bg x from by rw [mul_comm, hz2]]
        _ = algebraMap Ag Bg ((algebraMap A Ag g)⁻¹ʳ ^ n) * algebraMap B Bg x := by
            rw [mul_comm]
    rw [hz3]
    exact Submodule.smul_mem _ _ (hClaimB x)
  have hSpanTop : Submodule.span Ag (Set.range v) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun z ↦ hClaimC z
  -- Step 6: the images form a basis by a rank count
  let φ : Ar →+* Ag := IsLocalization.Away.lift r
    (IsLocalization.Away.isUnit_of_dvd g ⟨htot * u, by
      show r * (htot * u) = r * (htot * u); rfl⟩)
  letI : Algebra Ar Ag := φ.toAlgebra
  have htower : IsScalarTower A Ar Ag :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.Away.lift_eq r _ a).symm
  letI := htower
  let e₂ : Ag ⊗[Ar] (Ar ⊗[A] B) ≃ₗ[Ag] Ag ⊗[A] B :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A Ar Ag Ag B
  have hfreeAgT : Module.Free Ag (Ag ⊗[Ar] (Ar ⊗[A] B)) := inferInstance
  have hfreeAg : Module.Free Ag (Ag ⊗[A] B) := Module.Free.of_equiv' hfreeAgT e₂
  have hmp : Algebra.algebraMapSubmonoid B (Submonoid.powers g)
      = Submonoid.powers ((s.appTop).hom g) := by
    show Submonoid.map (algebraMap A B) (.powers g) = .powers ((s.appTop).hom g)
    rw [Submonoid.map_powers]
    rfl
  let Λ := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers g))
  let e1 : Ag ⊗[A] B ≃ₐ[Ag] Λ :=
    Localization.tensorRightAlgEquiv (Submonoid.powers g) B
  have hBgLoc : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers g)) Bg := by
    rw [hmp]; exact inferInstance
  haveI := hBgLoc
  let e2a : Λ ≃ₐ[B] Bg :=
    Localization.algEquiv (Algebra.algebraMapSubmonoid B (Submonoid.powers g)) Bg
  have hcommAg : ∀ x : Ag, e2a (algebraMap Ag Λ x) = algebraMap Ag Bg x := by
    intro x
    have hij : e2a.toRingHom.comp (algebraMap Ag Λ) = algebraMap Ag Bg := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      ext a
      show e2a (algebraMap Ag Λ (algebraMap A Ag a)) = algebraMap Ag Bg (algebraMap A Ag a)
      have hΛmap : algebraMap Ag Λ (algebraMap A Ag a)
          = algebraMap B Λ (algebraMap A B a) := by
        have h2 : algebraMap Ag Λ (algebraMap A Ag a)
            = IsLocalization.map Λ (algebraMap A B) _ (algebraMap A Ag a) := rfl
        rw [h2, IsLocalization.map_eq]
      rw [hΛmap, e2a.commutes]
      exact (hcomp a).symm
    exact DFunLike.congr_fun hij x
  let e2 : Λ ≃ₐ[Ag] Bg := AlgEquiv.ofRingEquiv (e := e2a.toRingEquiv) hcommAg
  let eT : Ag ⊗[A] B ≃ₐ[Ag] Bg := e1.trans e2
  have hfreeBg : Module.Free Ag Bg := Module.Free.of_equiv' hfreeAg eT.toLinearEquiv
  haveI := hfreeBg
  haveI : Module.Finite Ag Bg := Module.Finite.equiv eT.toLinearEquiv
  haveI : Module.Flat Ag Bg := Module.Flat.of_linearEquiv eT.toLinearEquiv.symm
  have hrS'unit : IsUnit (algebraMap A S' r) := IsLocalization.map_units S' ⟨r, hrS⟩
  have hgS'unit : IsUnit (algebraMap A S' g) := IsLocalization.map_units S' ⟨g, hgS₀⟩
  have hnAr : Nontrivial Ar :=
    (IsLocalization.Away.lift r hrS'unit).domain_nontrivial
  have hnAg : Nontrivial Ag :=
    (IsLocalization.Away.lift g hgS'unit).domain_nontrivial
  haveI := hnAr
  haveI := hnAg
  have hfinrankBg : Module.finrank Ag Bg = d := by
    rw [← eT.toLinearEquiv.finrank_eq, ← e₂.finrank_eq, Module.finrank_baseChange, hfinAr]
  have hsurj : Function.Surjective (Finsupp.linearCombination Ag v) :=
    (span_range_eq_top_iff_surjective_finsuppLinearCombination Ag).mp hSpanTop
  have hbij : Function.Bijective (Finsupp.linearCombination Ag v) :=
    Module.bijective_of_surjective_of_rankAtStalk_eq hsurj (fun m _ ↦ by
      simp only [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_finsupp_self,
        Fintype.card_fin, hfinrankBg])
  refine ⟨g, hgnz, ?_⟩
  exact ⟨(linearIndependent_iff_injective_finsuppLinearCombination).mpr hbij.1, hSpanTop⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
