module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Codimension
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Ideal.AssociatedPrime.Injectivity
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.RingTheory.Node.Cotangent.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.Unramified.LocalRing

public section

open TensorProduct LinearMap IsLocalRing

namespace HodgeAtoms.Stack

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- An additive equivalence that is semilinear along a ring isomorphism between fields preserves
`Module.finrank`. -/
private theorem finrank_eq_of_semilinearEquiv {K₁ K₂ V₁ V₂ : Type u}
    [Field K₁] [Field K₂] [AddCommGroup V₁] [AddCommGroup V₂]
    [Module K₁ V₁] [Module K₂ V₂] (σ : K₁ ≃+* K₂)
    (e : V₁ ≃+ V₂) (he : ∀ (c : K₁) (v : V₁), e (c • v) = σ c • e v) :
    Module.finrank K₁ V₁ = Module.finrank K₂ V₂ := by
  let : Module K₁ V₂ := Module.compHom V₂ σ.toRingHom
  let e₁ : V₁ ≃ₗ[K₁] V₂ :=
    { toFun := e
      invFun := e.symm
      map_add' := e.map_add
      map_smul' := fun c v => he c v
      left_inv := e.left_inv
      right_inv := e.right_inv }
  rw [e₁.finrank_eq]
  let b := Module.Basis.ofVectorSpace K₂ V₂
  let r : V₂ ≃ₗ[K₁] (Module.Basis.ofVectorSpaceIndex K₂ V₂ →₀ K₁) :=
    { toFun := fun v => (b.repr v).mapRange σ.symm (map_zero σ.symm)
      invFun := fun f => b.repr.symm (f.mapRange σ (map_zero σ))
      map_add' := fun x y => by
        ext i; simp [map_add]
      map_smul' := fun c x => by
        ext i
        change σ.symm (b.repr (σ c • x) i) = c * σ.symm (b.repr x i)
        simp [map_smul, map_mul]
      left_inv := fun x => by
        apply b.repr.injective
        ext i; simp
      right_inv := fun f => by
        ext i; simp }
  let b₁ : Module.Basis (Module.Basis.ofVectorSpaceIndex K₂ V₂) K₁ V₂ := Module.Basis.ofRepr r
  unfold Module.finrank
  rw [← b₁.mk_eq_rank'', ← b.mk_eq_rank'']

/-- A ring isomorphism between local rings maps the maximal ideal onto the maximal ideal. -/
private theorem map_maximalIdeal_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
  have : IsLocalHom e.toRingHom := ⟨fun a ha => by
    have : IsUnit (e.symm (e a)) := ha.map e.symm.toRingHom
    rwa [e.symm_apply_apply] at this⟩
  have : IsLocalHom e.symm.toRingHom := ⟨fun b hb => by
    have : IsUnit (e (e.symm b)) := hb.map e.toRingHom
    rwa [e.apply_symm_apply] at this⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    exact map_nonunit e.toRingHom x hx
  · intro y hy
    rw [← e.apply_symm_apply y]
    refine Ideal.mem_map_of_mem e.toRingHom ?_
    exact map_nonunit e.symm.toRingHom y hy

/-- A ring isomorphism between local rings preserves the dimension of the Zariski cotangent space
over the residue field. -/
private theorem finrank_cotangentSpace_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    Module.finrank (ResidueField R₁) (CotangentSpace R₁) =
      Module.finrank (ResidueField R₂) (CotangentSpace R₂) := by
  have hmax : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ :=
    map_maximalIdeal_of_ringEquiv e
  have : IsLocalHom e.toRingHom := ⟨fun a ha => by
    have : IsUnit (e.symm (e a)) := ha.map e.symm.toRingHom
    rwa [e.symm_apply_apply] at this⟩
  let : Algebra R₁ R₂ := e.toRingHom.toAlgebra
  let σ : ResidueField R₁ ≃+* ResidueField R₂ := IsLocalRing.ResidueField.mapEquiv e
  let eAlg : R₁ →ₐ[R₁] R₂ := { e.toRingHom with commutes' := fun _ => rfl }
  let eI : (maximalIdeal R₁).Cotangent ≃ₗ[R₁] (maximalIdeal R₂).Cotangent :=
    { toFun := Ideal.mapCotangent (maximalIdeal R₁) (maximalIdeal R₂) eAlg (by
        intro x hx; rw [Ideal.mem_comap]; exact hmax ▸ Ideal.mem_map_of_mem e.toRingHom hx)
      invFun := by
        let : Algebra R₂ R₁ := e.symm.toRingHom.toAlgebra
        let eAlgSymm : R₂ →ₐ[R₂] R₁ := { e.symm.toRingHom with commutes' := fun _ => rfl }
        exact (Ideal.mapCotangent (maximalIdeal R₂) (maximalIdeal R₁) eAlgSymm (by
            intro y hy
            rw [Ideal.mem_comap]
            have : y ∈ (maximalIdeal R₁).map e.toRingHom := hmax.symm ▸ hy
            obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp this
            simpa [eAlgSymm] using hx)).toFun
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r x => map_smul _ r x
      left_inv := fun x => by
        obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
        change Ideal.toCotangent (maximalIdeal R₁) ⟨e.symm (e a), _⟩ =
          Ideal.toCotangent (maximalIdeal R₁) ⟨a, ha⟩
        congr 1; exact Subtype.ext (e.symm_apply_apply a)
      right_inv := fun y => by
        obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
        change Ideal.toCotangent (maximalIdeal R₂) ⟨e (e.symm b), _⟩ =
          Ideal.toCotangent (maximalIdeal R₂) ⟨b, hb⟩
        congr 1; exact Subtype.ext (e.apply_symm_apply b) }
  exact finrank_eq_of_semilinearEquiv σ eI.toAddEquiv fun c x => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    have h1 : IsLocalRing.residue R₁ r • x = r • x := rfl
    have h2 : σ (IsLocalRing.residue R₁ r) • eI x = (e r) • eI x := by
      have hs : σ (IsLocalRing.residue R₁ r) = IsLocalRing.residue R₂ (e r) := by
        change IsLocalRing.ResidueField.map e.toRingHom (IsLocalRing.residue R₁ r) = _
        exact IsLocalRing.ResidueField.map_residue e.toRingHom r
      rw [hs]; rfl
    change eI (IsLocalRing.residue R₁ r • x) = σ (IsLocalRing.residue R₁ r) • eI x
    rw [h1, h2]
    exact eI.map_smul r x

/-- For a regular local ring `A` of dimension `2` and a proper ideal `I_r` of `A` such that
`A ⧸ I_r` has Zariski cotangent space of dimension `2`, we have `I_r ≤ (maximalIdeal A)^2`. -/
private theorem le_maximalIdeal_sq_of_finrank_cotangentSpace_quotient_eq_two
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hdimA : Module.finrank (ResidueField A) (CotangentSpace A) = 2)
    {Ir : Ideal A} (hIr_le : Ir ≤ maximalIdeal A)
    [IsLocalRing (A ⧸ Ir)]
    (hdimF : Module.finrank (ResidueField (A ⧸ Ir)) (CotangentSpace (A ⧸ Ir)) = 2) :
    Ir ≤ maximalIdeal A ^ 2 := by
  have hmax_comap : (maximalIdeal (A ⧸ Ir)).comap (Ideal.Quotient.mk Ir) = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have : IsLocalHom (Ideal.Quotient.mk Ir) :=
    ⟨fun a ha => by
      by_contra hnu
      change a ∈ nonunits A at hnu
      rw [← IsLocalRing.mem_maximalIdeal] at hnu
      have hmem : Ideal.Quotient.mk Ir a ∈ maximalIdeal (A ⧸ Ir) := by
        rw [← hmax_comap] at hnu; exact hnu
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem ha⟩
  -- Build the residue field isomorphism `ResidueField A ≃+* ResidueField (A ⧸ Ir)`.
  let σhom : ResidueField A →+* ResidueField (A ⧸ Ir) :=
    IsLocalRing.ResidueField.map (Ideal.Quotient.mk Ir)
  have hσ_surj : Function.Surjective σhom := fun y => by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨IsLocalRing.residue A a, IsLocalRing.ResidueField.map_residue _ a⟩
  let σ : ResidueField A ≃+* ResidueField (A ⧸ Ir) :=
    RingEquiv.ofBijective σhom ⟨σhom.injective, hσ_surj⟩
  -- Build the surjective `ResidueField A`-linear map `CotangentSpace A → CotangentSpace (A ⧸ Ir)`.
  let qA : A →ₐ[A] (A ⧸ Ir) := Ideal.Quotient.mkₐ A Ir
  let ψA : CotangentSpace A →ₗ[A] CotangentSpace (A ⧸ Ir) :=
    Ideal.mapCotangent (maximalIdeal A) (maximalIdeal (A ⧸ Ir)) qA hmax_comap.ge
  have hψA_surj : Function.Surjective ψA := fun y => by
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha : a ∈ maximalIdeal A := by rw [← hmax_comap]; exact hb
    exact ⟨(maximalIdeal A).toCotangent ⟨a, ha⟩, rfl⟩
  let : Module (ResidueField A) (CotangentSpace (A ⧸ Ir)) :=
    Module.compHom (CotangentSpace (A ⧸ Ir)) σ.toRingHom
  let ψ : CotangentSpace A →ₗ[ResidueField A] CotangentSpace (A ⧸ Ir) :=
    { toFun := ψA
      map_add' := ψA.map_add
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        have h1 : IsLocalRing.residue A a • x = a • x := rfl
        have h2 : IsLocalRing.residue A a • ψA x = a • ψA x := by
          change (σ (IsLocalRing.residue A a)) • ψA x = _
          have hs : σ (IsLocalRing.residue A a) =
              IsLocalRing.residue (A ⧸ Ir) (Ideal.Quotient.mk Ir a) :=
            IsLocalRing.ResidueField.map_residue _ a
          rw [hs]
          rfl
        rw [RingHom.id_apply, h1, h2]
        exact ψA.map_smul a x }
  have hfinF' : Module.finrank (ResidueField A) (CotangentSpace (A ⧸ Ir)) = 2 :=
    (finrank_eq_of_semilinearEquiv σ (AddEquiv.refl _) fun _ _ => rfl).trans hdimF
  have : FiniteDimensional (ResidueField A) (CotangentSpace A) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional (ResidueField A) (CotangentSpace (A ⧸ Ir)) :=
    Module.finite_of_finrank_pos (by omega)
  have hψ_inj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimA.trans hfinF'.symm)).mpr hψA_surj
  intro x hx
  have hx_max : x ∈ maximalIdeal A := hIr_le hx
  have h0 : ψ ((maximalIdeal A).toCotangent ⟨x, hx_max⟩) = 0 := by
    change (maximalIdeal (A ⧸ Ir)).toCotangent ⟨Ideal.Quotient.mk Ir x, _⟩ = 0
    have hmk : Ideal.Quotient.mk Ir x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    simp only [hmk]
    exact map_zero _
  have hcot0 : (maximalIdeal A).toCotangent ⟨x, hx_max⟩ = 0 :=
    hψ_inj (h0.trans (map_zero ψ).symm)
  exact (Ideal.toCotangent_eq_zero (maximalIdeal A) ⟨x, hx_max⟩).mp hcot0

/-- Nakayama step on opaque local rings `Ap` and `BQ`: if `eQ : BQ ≃+* Ap ⧸ Ir` where both `Ap`
and `BQ` have 2-dimensional Zariski cotangent space, and `JAp` maps onto the image of
`maximalIdeal BQ` in `Ap ⧸ Ir`, then `maximalIdeal Ap ≤ JAp`. -/
private theorem maximalIdeal_le_of_quotient_ringEquiv
    {Ap BQ : Type u} [CommRing Ap] [CommRing BQ]
    [IsLocalRing Ap] [IsNoetherianRing Ap] [IsLocalRing BQ]
    (hcot_Ap : Module.finrank (ResidueField Ap) (CotangentSpace Ap) = 2)
    (hcot_BQ : Module.finrank (ResidueField BQ) (CotangentSpace BQ) = 2)
    {Ir JAp : Ideal Ap} (hIr_le : Ir ≤ maximalIdeal Ap) (hJ_le : JAp ≤ maximalIdeal Ap)
    (eQ : BQ ≃+* (Ap ⧸ Ir))
    (hJ_eq : JAp.map (Ideal.Quotient.mk Ir) = (maximalIdeal BQ).map eQ.toRingHom) :
    maximalIdeal Ap ≤ JAp := by
  have hIr_ne : Ir ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal Ap).ne_top (top_le_iff.mp (h ▸ hIr_le))
  have : Nontrivial (Ap ⧸ Ir) := Ideal.Quotient.nontrivial_iff.mpr hIr_ne
  have : IsLocalRing (Ap ⧸ Ir) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Ir) Ideal.Quotient.mk_surjective
  have hcot_F : Module.finrank (ResidueField (Ap ⧸ Ir)) (CotangentSpace (Ap ⧸ Ir)) = 2 :=
    (finrank_cotangentSpace_of_ringEquiv eQ).symm.trans hcot_BQ
  have hIr_sq : Ir ≤ maximalIdeal Ap ^ 2 :=
    le_maximalIdeal_sq_of_finrank_cotangentSpace_quotient_eq_two hcot_Ap hIr_le hcot_F
  have hJ_F_max : JAp.map (Ideal.Quotient.mk Ir) = maximalIdeal (Ap ⧸ Ir) :=
    hJ_eq.trans (map_maximalIdeal_of_ringEquiv eQ)
  have hsup_max : JAp ⊔ Ir = maximalIdeal Ap := by
    apply le_antisymm
    · exact sup_le hJ_le hIr_le
    · intro x hx
      have hmax_comap : (maximalIdeal (Ap ⧸ Ir)).comap (Ideal.Quotient.mk Ir) = maximalIdeal Ap :=
        IsLocalRing.eq_maximalIdeal
          (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
      have hx_mk : Ideal.Quotient.mk Ir x ∈ JAp.map (Ideal.Quotient.mk Ir) := by
        rw [hJ_F_max]
        change x ∈ (maximalIdeal (Ap ⧸ Ir)).comap (Ideal.Quotient.mk Ir)
        rw [hmax_comap]
        exact hx
      obtain ⟨y, hy, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk Ir) Ideal.Quotient.mk_surjective).mp hx_mk
      have hsub : x - y ∈ Ir := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyx, sub_self]
      have hdecomp : x = y + (x - y) := (add_sub_cancel y x).symm
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy) (Ideal.mem_sup_right hsub)
  refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := Ap)).ge ?_
  calc (maximalIdeal Ap : Submodule Ap Ap)
      = (JAp ⊔ Ir : Ideal Ap) := hsup_max.symm
    _ ≤ (JAp ⊔ maximalIdeal Ap ^ 2 : Ideal Ap) := sup_le_sup_left hIr_sq _
    _ = (JAp : Submodule Ap Ap) ⊔ maximalIdeal Ap • maximalIdeal Ap := by
        rw [smul_eq_mul, pow_two]

/-- At a minimal prime `p` of `P` of height `2`, the localized Fitting ideal `J · A_p` equals
`P · A_p = maximalIdeal A_p`. -/
private theorem nodal_fittingIdeal_map_at_minimalPrime
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsRegularLocalRing A] [Algebra.EssFiniteType R A]
    (hUnram : Algebra.FormallyUnramified R (A ⧸ TauCeti.fittingIdeal A Ω[A⁄R] 1))
    {P : Ideal A} (hP_rad : P.radical = P)
    (hJP : TauCeti.fittingIdeal A Ω[A⁄R] 1 ≤ P)
    (p : Ideal A) [p.IsPrime] (hp : p ∈ P.minimalPrimes) (hp_ht : p.height = 2) :
    (TauCeti.fittingIdeal A Ω[A⁄R] 1).map (algebraMap A (Localization.AtPrime p)) =
      P.map (algebraMap A (Localization.AtPrime p)) := by
  let J : Ideal A := TauCeti.fittingIdeal A Ω[A⁄R] 1
  let Ap := Localization.AtPrime p
  have : IsRegularRing A := TauCeti.isRegularRing_of_isRegularLocalRing
  have : IsRegularLocalRing Ap := IsRegularRing.isRegularLocalRing_localization p
  have hdim_Ap : ringKrullDim Ap = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Ap, hp_ht]
    rfl
  have hcot_Ap : Module.finrank (ResidueField Ap) (CotangentSpace Ap) = 2 := by
    have hreg_Ap := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := Ap)).mp inferInstance
    rw [hdim_Ap] at hreg_Ap
    exact_mod_cast hreg_Ap
  have hP_Ap : P.map (algebraMap A Ap) = maximalIdeal Ap := by
    have hrad_eq : (P.map (algebraMap A Ap)).radical = P.map (algebraMap A Ap) := by
      rw [← IsLocalization.map_radical p.primeCompl Ap P, hP_rad]
    rw [← hrad_eq, Ideal.radical_eq_sInf]
    apply le_antisymm
    · refine sInf_le ⟨?_, (maximalIdeal.isMaximal Ap).isPrime⟩
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hp.1.2
    · refine le_sInf fun q ⟨hPq, hq⟩ => ?_
      have hcomap_le_p : q.comap (algebraMap A Ap) ≤ p := by
        intro x hx
        by_contra hxp
        have hunit : IsUnit (algebraMap A Ap x) :=
          IsLocalization.map_units Ap (⟨x, hxp⟩ : p.primeCompl)
        exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hx hunit)
      have hP_le_comap : P ≤ q.comap (algebraMap A Ap) := Ideal.map_le_iff_le_comap.mp hPq
      have hcomap_eq : q.comap (algebraMap A Ap) = p :=
        le_antisymm hcomap_le_p (hp.2 ⟨hq.comap _, hP_le_comap⟩ hcomap_le_p)
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact (Ideal.map_mono hcomap_eq.ge).trans Ideal.map_comap_le
  -- Form the fibre at `r = p.comap (algebraMap R A)` and lift `p` to `Q` in `r.Fiber A`.
  let r : Ideal R := p.comap (algebraMap R A)
  have : r.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
  have : p.LiesOver r := ⟨rfl⟩
  let Qspec := PrimeSpectrum.primesOverOrderIsoFiber R A r ⟨p, ⟨‹_›, ‹_›⟩⟩
  let Q : Ideal (r.Fiber A) := Qspec.asIdeal
  have : Q.IsPrime := Qspec.isPrime
  have hQp : Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] r.Fiber A) = p := by
    have h1 := PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply (R := R) (S := A) r
      ((PrimeSpectrum.primesOverOrderIsoFiber R A r) ⟨p, ⟨‹_›, ‹_›⟩⟩)
    rw [OrderIso.symm_apply_apply] at h1
    exact h1.symm
  let K := r.ResidueField
  let B := r.Fiber A
  let BQ := Localization.AtPrime Q
  have : Algebra.EssFiniteType K B := inferInstance
  have : Algebra.EssFiniteType K BQ := Algebra.EssFiniteType.comp K B BQ
  have hfit_B : TauCeti.fittingIdeal B Ω[B⁄K] 1 =
      J.map (Algebra.TensorProduct.includeRight : A →ₐ[R] B) :=
    TauCeti.fittingIdeal_kaehlerDifferential_eq_map R K A B 1
  have hUnram_B : Algebra.FormallyUnramified K (B ⧸ TauCeti.fittingIdeal B Ω[B⁄K] 1) := by
    rw [hfit_B]
    have : Algebra.FormallyUnramified R (A ⧸ J) := hUnram
    exact Algebra.FormallyUnramified.of_equiv
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) K A K J)
  have hUnram_BQ : Algebra.FormallyUnramified K (BQ ⧸ TauCeti.fittingIdeal BQ Ω[BQ⁄K] 1) :=
    TauCeti.formallyUnramified_localization_quotient_fittingIdeal Q.primeCompl
  have hfit_BQ : TauCeti.fittingIdeal BQ Ω[BQ⁄K] 1 =
      (J.map (Algebra.TensorProduct.includeRight : A →ₐ[R] B)).map (algebraMap B BQ) := by
    rw [← hfit_B]
    exact (KaehlerDifferential.isBaseChange_of_formallyEtale K B BQ).fittingIdeal_eq_map 1
  have hfit_BQ_ne_top : TauCeti.fittingIdeal BQ Ω[BQ⁄K] 1 ≠ ⊤ := by
    rw [hfit_BQ]
    intro htop
    have hleQ : J.map (Algebra.TensorProduct.includeRight : A →ₐ[R] B) ≤ Q := by
      rw [Ideal.map_le_iff_le_comap, hQp]
      exact hJP.trans hp.1.2
    have hle_max : (J.map (Algebra.TensorProduct.includeRight : A →ₐ[R] B)).map
        (algebraMap B BQ) ≤ maximalIdeal BQ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hleQ
    exact (maximalIdeal.isMaximal BQ).ne_top (top_le_iff.mp (htop ▸ hle_max))
  have hfit_BQ_eq_max : TauCeti.fittingIdeal BQ Ω[BQ⁄K] 1 = maximalIdeal BQ :=
    Ideal.eq_maximalIdeal_of_formallyUnramified_quotient K hfit_BQ_ne_top
  have hcot_BQ : Module.finrank (ResidueField BQ) (CotangentSpace BQ) = 2 :=
    TauCeti.finrank_cotangentSpace_eq_two hfit_BQ_ne_top
  -- Transport along `BQ ≃+* Ap ⧸ r · Ap`.
  let : Algebra (Localization.AtPrime r)
      (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight)) :=
    (Localization.localRingHom r (Q.comap Algebra.TensorProduct.includeRight) (algebraMap R A)
      (by rw [hQp])).toAlgebra
  have : IsScalarTower R (Localization.AtPrime r)
      (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap R (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight)) x =
        Localization.localRingHom r (Q.comap Algebra.TensorProduct.includeRight) (algebraMap R A)
          (by rw [hQp]) (algebraMap R (Localization.AtPrime r) x)
      rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply R A]
  let eQ0 := Ideal.Fiber.localizationAlgEquivQuotient r Q
  have hsub : (Q.comap Algebra.TensorProduct.includeRight).primeCompl = p.primeCompl := by
    ext x
    simp [Ideal.primeCompl, hQp]
  have : IsLocalization (Q.comap Algebra.TensorProduct.includeRight).primeCompl Ap := by
    rw [hsub]; exact inferInstance
  let eAp : Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight) ≃ₐ[A] Ap :=
    IsLocalization.algEquiv (Q.comap Algebra.TensorProduct.includeRight).primeCompl
      (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight)) Ap
  let Ir : Ideal Ap := r.map (algebraMap R Ap)
  have hIr_map :
      (r.map (algebraMap R (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight)))).map
        eAp.toRingEquiv.toRingHom = Ir := by
    rw [Ideal.map_map]
    congr 1
    ext x
    change eAp (algebraMap R _ x) = algebraMap R Ap x
    rw [IsScalarTower.algebraMap_apply R A, eAp.commutes, ← IsScalarTower.algebraMap_apply R A Ap]
  let eQuot := Ideal.quotientEquiv _ Ir eAp.toRingEquiv hIr_map.symm
  let eQ : BQ ≃+* (Ap ⧸ Ir) := eQ0.toRingEquiv.trans eQuot
  have hIr_le : Ir ≤ maximalIdeal Ap := by
    rw [← hIr_map, ← map_maximalIdeal_of_ringEquiv eAp.toRingEquiv]
    exact Ideal.map_mono (Ideal.Fiber.map_le_maximalIdeal r Q)
  -- Identify the image of `J · Ap` in `Ap ⧸ Ir` with `(maximalIdeal BQ).map eQ`.
  have hfib := Ideal.Fiber.map_map_quotient_mk_eq_map_fiber (R := R) (B := A) r J Q
  have hL : (eQuot.toRingHom.comp (Ideal.Quotient.mk _)).comp (algebraMap A _) =
      (Ideal.Quotient.mk Ir).comp (algebraMap A Ap) := by
    ext x
    change Ideal.Quotient.mk Ir (eAp (algebraMap A _ x)) =
      Ideal.Quotient.mk Ir (algebraMap A Ap x)
    rw [eAp.commutes]
  have h2 : ((J.map (algebraMap A _)).map (Ideal.Quotient.mk _)).map eQuot.toRingHom =
      (((J.map (Algebra.TensorProduct.includeRight : A →ₐ[R] B)).map (algebraMap B BQ)).map
        eQ0.toRingEquiv.toRingHom).map eQuot.toRingHom :=
    congrArg (Ideal.map eQuot.toRingHom) hfib
  have h1L : ((J.map (algebraMap A _)).map (Ideal.Quotient.mk _)).map eQuot.toRingHom =
      (J.map (algebraMap A Ap)).map (Ideal.Quotient.mk Ir) := by
    rw [Ideal.map_map, Ideal.map_map, hL, ← Ideal.map_map]
  have h1R : (((J.map (Algebra.TensorProduct.includeRight : A →ₐ[R] B)).map (algebraMap B BQ)).map
        eQ0.toRingEquiv.toRingHom).map eQuot.toRingHom =
      (TauCeti.fittingIdeal BQ Ω[BQ⁄K] 1).map eQ.toRingHom := by
    rw [Ideal.map_map]
    exact congrArg (Ideal.map eQ.toRingHom) hfit_BQ.symm
  have hJ_eq : (J.map (algebraMap A Ap)).map (Ideal.Quotient.mk Ir) =
      (maximalIdeal BQ).map eQ.toRingHom :=
    (h1L.symm.trans (h2.trans h1R)).trans (congrArg (Ideal.map eQ.toRingHom) hfit_BQ_eq_max)
  have hJ_le : J.map (algebraMap A Ap) ≤ maximalIdeal Ap :=
    hP_Ap ▸ Ideal.map_mono hJP
  have hmax_le_J : maximalIdeal Ap ≤ J.map (algebraMap A Ap) :=
    maximalIdeal_le_of_quotient_ringEquiv hcot_Ap hcot_BQ hIr_le hJ_le eQ hJ_eq
  rw [hP_Ap]
  exact le_antisymm hJ_le hmax_le_J

/-- In a regular local `R`-algebra `A` of essentially finite type, suppose the first Fitting
ideal `J = Fitt₁(Ω[A⁄R])` is generated by two elements and defines an unramified quotient
`A ⧸ J` over `R`. If `P` is a proper radical ideal of `A` with `J.radical = P` whose minimal
primes all have height `2`, then `J = P`. -/
theorem nodal_fittingIdeal_eq_radical_of_isRegularLocalRing
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsRegularLocalRing A] [Algebra.EssFiniteType R A]
    (hUnram : Algebra.FormallyUnramified R (A ⧸ TauCeti.fittingIdeal A Ω[A⁄R] 1))
    (hspan : ∃ a b : A, TauCeti.fittingIdeal A Ω[A⁄R] 1 = Ideal.span {a, b})
    {P : Ideal A} (hP_ne_top : P ≠ ⊤) (hP_rad : P.radical = P)
    (hJ_rad : (TauCeti.fittingIdeal A Ω[A⁄R] 1).radical = P)
    (hht : ∀ p ∈ P.minimalPrimes, p.height = 2) :
    TauCeti.fittingIdeal A Ω[A⁄R] 1 = P := by
  let J : Ideal A := TauCeti.fittingIdeal A Ω[A⁄R] 1
  have hJP : J ≤ P := hJ_rad ▸ Ideal.le_radical
  have hJ_ne_top : J ≠ ⊤ := fun h => hP_ne_top (top_le_iff.mp (h ▸ hJP))
  have hJ_min : J.minimalPrimes = P.minimalPrimes := by
    rw [← hJ_rad, Ideal.radical_minimalPrimes]
  -- Step 1: `J.height = 2`.
  have hJ_ht : J.height = 2 := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP_ne_top
    obtain ⟨p₀, hp₀, _⟩ := Ideal.exists_minimalPrimes_le (hJP.trans hPm)
    have hne : J.minimalPrimes.Nonempty := ⟨p₀, hp₀⟩
    refine le_antisymm ?_ ?_
    · exact iInf₂_le_of_le p₀ hp₀ (hht p₀ (hJ_min ▸ hp₀)).le
    · refine le_iInf₂ fun p hp => (hht p (hJ_min ▸ hp)).ge
  -- Step 2: `J = Ideal.span {a, b}` is generated by an `A`-regular sequence, so `A ⧸ J` is CM.
  obtain ⟨a, b, hJab⟩ := hspan
  have hP_le_max : P ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hP_ne_top
  have hab_max : ∀ r ∈ ([a, b] : List A), r ∈ maximalIdeal A := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine hP_le_max (hJP ?_)
      change r ∈ TauCeti.fittingIdeal A Ω[A⁄R] 1
      rw [hJab]
      exact Ideal.subset_span (Set.mem_insert r {b})
    · refine hP_le_max (hJP ?_)
      change r ∈ TauCeti.fittingIdeal A Ω[A⁄R] 1
      rw [hJab]
      exact Ideal.subset_span (Set.mem_insert_of_mem a rfl)
  have hofList : Ideal.ofList ([a, b] : List A) = J := by
    change Ideal.ofList [a, b] = TauCeti.fittingIdeal A Ω[A⁄R] 1
    rw [hJab, Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Ideal.span_insert]
  have hsmul_eq : (Ideal.ofList ([a, b] : List A) • (⊤ : Submodule A A) : Submodule A A) = J := by
    simp [hofList]
  let eqAJ : (A ⧸ (Ideal.ofList ([a, b] : List A) • (⊤ : Submodule A A))) ≃ₗ[A] (A ⧸ J) :=
    Submodule.quotEquivOfEq _ _ hsmul_eq
  have hCM_A : Module.IsCohenMacaulay A A := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hdim_J : Module.supportDim A (A ⧸ (Ideal.ofList ([a, b] : List A) • (⊤ : Submodule A A))) +
      (([a, b] : List A).length : ℕ) = Module.supportDim A A := by
    have hsupp_eq :
        Module.supportDim A (A ⧸ (Ideal.ofList ([a, b] : List A) • (⊤ : Submodule A A))) =
          ringKrullDim (A ⧸ J) := by
      rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
      have hann : Module.annihilator A
          (A ⧸ (Ideal.ofList ([a, b] : List A) • (⊤ : Submodule A A))) = J := by
        rw [hsmul_eq]
        exact Ideal.annihilator_quotient
      rw [hann]
    have hsupp_A : Module.supportDim A A = ringKrullDim A := by
      rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
      have hann : Module.annihilator A A = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
      rw [hann]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)
    rw [hsupp_eq, hsupp_A]
    have hcodim := hCM_A.height_add_ringKrullDim_quotient_of_ne_top hJ_ne_top
    rw [hJ_ht] at hcodim
    have hlen : (([a, b] : List A).length : WithBot ℕ∞) = 2 := rfl
    rw [hlen, add_comm]
    exact hcodim
  have hreg_ab : RingTheory.Sequence.IsRegular A ([a, b] : List A) :=
    (hCM_A.isRegular_iff_supportDim_add_length_eq_supportDim [a, b] hab_max).mpr hdim_J
  have hCM_quot_smul :
      Module.IsCohenMacaulay A (A ⧸ (Ideal.ofList ([a, b] : List A) • (⊤ : Submodule A A))) :=
    (Module.isCohenMacaulay_quotient_ofList_smul_iff [a, b] hreg_ab).mpr hCM_A
  have hCM_AJ : Module.IsCohenMacaulay A (A ⧸ J) := eqAJ.isCohenMacaulay_iff.mp hCM_quot_smul
  have hassoc : associatedPrimes A (A ⧸ J) = P.minimalPrimes := by
    rw [hCM_AJ.associatedPrimes_eq_minimalPrimes, Ideal.annihilator_quotient, hJ_min]
  -- Step 3: Global injectivity of `A ⧸ J → A ⧸ P` from injectivity at all associated primes.
  let π : (A ⧸ J) →ₗ[A] (A ⧸ P) := Submodule.factor hJP
  have hπ_inj : Function.Injective π := by
    have : ∀ pr : associatedPrimes A (A ⧸ J), pr.val.IsPrime := fun pr =>
      (hassoc ▸ pr.property : pr.val ∈ P.minimalPrimes).1.1
    let Mₚ : associatedPrimes A (A ⧸ J) → Type u := fun pr =>
      Localization.AtPrime pr.val ⊗[A] (A ⧸ J)
    let Nₚ : associatedPrimes A (A ⧸ J) → Type u := fun pr =>
      Localization.AtPrime pr.val ⊗[A] (A ⧸ P)
    refine LinearMap.injective_of_isLocalized_associatedPrimes π Mₚ
      (fun pr => TensorProduct.mk A (Localization.AtPrime pr.val) (A ⧸ J) 1)
      Nₚ (fun pr => TensorProduct.mk A (Localization.AtPrime pr.val) (A ⧸ P) 1)
      (fun pr => (π.baseChange (Localization.AtPrime pr.val)).restrictScalars A)
      (fun pr => by
        apply LinearMap.ext
        intro x
        change (π.baseChange (Localization.AtPrime pr.val)) (1 ⊗ₜ[A] x) = 1 ⊗ₜ[A] π x
        rw [LinearMap.baseChange_tmul])
      (fun pr => ?_)
    have hpr_min : pr.val ∈ P.minimalPrimes := hassoc ▸ pr.property
    let Ap := Localization.AtPrime pr.val
    let eJ : (Ap ⧸ J.map (algebraMap A Ap)) ≃ₗ[Ap] (Ap ⊗[A] (A ⧸ J)) :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Ap J).toLinearEquiv
    let eP : (Ap ⧸ P.map (algebraMap A Ap)) ≃ₗ[Ap] (Ap ⊗[A] (A ⧸ P)) :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Ap P).toLinearEquiv
    have hloc := nodal_fittingIdeal_map_at_minimalPrime hUnram hP_rad hJP pr.val hpr_min
      (hht pr.val hpr_min)
    let eqJP : (Ap ⧸ J.map (algebraMap A Ap)) ≃ₗ[Ap] (Ap ⧸ P.map (algebraMap A Ap)) :=
      Submodule.quotEquivOfEq _ _ hloc
    have hcomm : (π.baseChange Ap).comp eJ.toLinearMap = eP.toLinearMap.comp eqJP.toLinearMap := by
      apply LinearMap.ext
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change (π.baseChange Ap) (r ⊗ₜ[A] (1 : A ⧸ J)) = r ⊗ₜ[A] (1 : A ⧸ P)
      rw [LinearMap.baseChange_tmul]
      rfl
    intro x y hxy
    apply eJ.symm.injective
    apply eqJP.injective
    apply eP.injective
    have hx := LinearMap.congr_fun hcomm (eJ.symm x)
    have hy := LinearMap.congr_fun hcomm (eJ.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eJ.apply_symm_apply] at hx hy
    rw [← hx, ← hy]
    exact hxy
  apply le_antisymm hJP
  intro x hx
  have h0 : π (Ideal.Quotient.mk J x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hπ_inj (h0.trans (map_zero π).symm))

end HodgeAtoms.Stack
