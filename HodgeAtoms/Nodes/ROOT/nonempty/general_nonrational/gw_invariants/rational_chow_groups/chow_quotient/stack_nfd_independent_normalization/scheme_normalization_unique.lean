module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.SerreCondition.Normal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two normal schemes finite over a locally Noetherian scheme `U` that are both
isomorphic to `U` over an open `W₀ ⊆ U` with dense preimages are uniquely isomorphic
over `U`. -/
@[blueprint "stack_nfd_independent_normalization.scheme_normalization_unique"]
theorem scheme_normalization_unique {U U₁ U₂ : Scheme.{u}}
    [IsLocallyNoetherian U] [IsNormalScheme U₁] [IsNormalScheme U₂]
    (f₁ : U₁ ⟶ U) (f₂ : U₂ ⟶ U) [IsFinite f₁] [IsFinite f₂]
    (W₀ : U.Opens)
    (hDense₁ : Dense (f₁ ⁻¹ᵁ W₀ : Set U₁)) (hDense₂ : Dense (f₂ ⁻¹ᵁ W₀ : Set U₂))
    [IsIso (f₁ ∣_ W₀)] [IsIso (f₂ ∣_ W₀)] :
    ∃ (e : U₁ ≅ U₂), e.hom ≫ f₂ = f₁ ∧ ∀ g : U₁ ⟶ U₂, g ≫ f₂ = f₁ → g = e.hom := by
  have hResInj : ∀ {V : Scheme.{u}} [IsReduced V] {O O' : V.Opens} (hle : O' ≤ O),
      Dense (O.ι ⁻¹' (O' : Set V)) →
      Function.Injective (V.presheaf.map (homOfLE hle).op) := by
    intro V _ O O' hle hDenseO
    rw [injective_iff_map_eq_zero]
    intro s hs
    apply eq_zero_of_basicOpen_eq_bot
    apply le_bot_iff.mp
    intro x hx
    have hxO : x ∈ O := V.basicOpen_le s hx
    have hopen : IsOpen (O.ι ⁻¹' (V.basicOpen s : Set V)) :=
      (V.basicOpen s).isOpen.preimage O.ι.continuous
    have hne : (O.ι ⁻¹' (V.basicOpen s : Set V)).Nonempty := ⟨⟨x, hxO⟩, hx⟩
    obtain ⟨y, hyB, hyO'⟩ := hDenseO.inter_open_nonempty _ hopen hne
    have hyO'B : y.1 ∈ V.basicOpen (V.presheaf.map (homOfLE hle).op s) := by
      rw [Scheme.basicOpen_res]
      exact ⟨hyO', hyB⟩
    rw [hs, Scheme.basicOpen_zero] at hyO'B
    exact hyO'B
  have hNormIso : ∀ {V : Scheme.{u}} [IsNormalScheme V] (f : V ⟶ U) [IsFinite f]
      (hDense : Dense (f ⁻¹ᵁ W₀ : Set V)) [IsIso (f ∣_ W₀)],
      let jV : W₀.toScheme ⟶ V := inv (f ∣_ W₀) ≫ (f ⁻¹ᵁ W₀).ι
      have hjV : W₀.ι = jV ≫ f := by
        dsimp [jV]
        rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      IsIso (W₀.ι.normalizationDesc jV f hjV) := by
    intro V _ f _ hDense _ jV hjV
    have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian f
    have : IsReduced V := by
      have : ∀ x : V, _root_.IsReduced (V.presheaf.stalk x) := fun x =>
        let _ := ‹IsNormalScheme V›.isDomain_stalk x
        inferInstance
      exact isReduced_of_isReduced_stalk V
    have : IsOpenImmersion jV := by
      dsimp [jV]
      infer_instance
    rw [Scheme.Hom.isIso_normalizationDesc_iff]
    intro Ω hΩ
    have hO : IsAffineOpen (f ⁻¹ᵁ Ω) := hΩ.preimage f
    let O : V.Opens := f ⁻¹ᵁ Ω
    let O₀ : V.Opens := O ⊓ (f ⁻¹ᵁ W₀)
    have hpreO₀ : jV ⁻¹ᵁ O₀ = W₀.ι ⁻¹ᵁ Ω := by
      ext x
      have h1 : f (jV x) = W₀.ι x := by
        rw [← Scheme.Hom.comp_apply, ← hjV]
      have h2 : jV x ∈ f ⁻¹ᵁ W₀ := by
        change (inv (f ∣_ W₀) ≫ (f ⁻¹ᵁ W₀).ι) x ∈ f ⁻¹ᵁ W₀
        rw [Scheme.Hom.comp_apply]
        exact ((inv (f ∣_ W₀)) x).2
      change (f (jV x) ∈ Ω ∧ jV x ∈ f ⁻¹ᵁ W₀) ↔ W₀.ι x ∈ Ω
      rw [h1]
      exact ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩
    have hIsoO₀ : IsIso (jV.appLE O₀ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpreO₀.symm)) := by
      have hsub : O₀ ≤ f ⁻¹ᵁ W₀ := inf_le_right
      let U₁ : (f ⁻¹ᵁ W₀).toScheme.Opens := (f ⁻¹ᵁ W₀).ι ⁻¹ᵁ O₀
      have hEq1 : jV.appLE O₀ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpreO₀.symm) =
          (f ⁻¹ᵁ W₀).ι.app O₀ ≫
            (inv (f ∣_ W₀)).appLE U₁ (W₀.ι ⁻¹ᵁ Ω) (by
              have : inv (f ∣_ W₀) ⁻¹ᵁ U₁ = jV ⁻¹ᵁ O₀ := by
                change (inv (f ∣_ W₀) ≫ (f ⁻¹ᵁ W₀).ι) ⁻¹ᵁ O₀ = jV ⁻¹ᵁ O₀
                rfl
              rw [this, hpreO₀]) := by
        simp [jV, U₁]
      rw [hEq1]
      have hImg_sub : (f ⁻¹ᵁ W₀).ι ''ᵁ U₁ = O₀ := by
        ext x
        constructor
        · rintro ⟨⟨y, hy⟩, hyO₀, rfl⟩
          exact hyO₀
        · intro hx
          exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
      have hIso_ι : IsIso ((f ⁻¹ᵁ W₀).ι.app O₀) := by
        have hEq_ι : (f ⁻¹ᵁ W₀).ι.app O₀ = V.presheaf.map (eqToHom hImg_sub).op := by
          change V.presheaf.map (homOfLE _).op = V.presheaf.map (eqToHom hImg_sub).op
          congr 1
        rw [hEq_ι]
        exact Functor.map_isIso V.presheaf (eqToHom hImg_sub).op
      have hpre_inv : inv (f ∣_ W₀) ⁻¹ᵁ U₁ = W₀.ι ⁻¹ᵁ Ω := by
        change (inv (f ∣_ W₀) ≫ (f ⁻¹ᵁ W₀).ι) ⁻¹ᵁ O₀ = W₀.ι ⁻¹ᵁ Ω
        exact hpreO₀
      have hIso_inv : IsIso ((inv (f ∣_ W₀)).appLE U₁ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpre_inv.symm)) := by
        have hEq_inv : (inv (f ∣_ W₀)).appLE U₁ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpre_inv.symm) =
            (inv (f ∣_ W₀)).app U₁ ≫ W₀.toScheme.presheaf.map (eqToHom hpre_inv.symm).op := by
          change (inv (f ∣_ W₀)).app U₁ ≫ W₀.toScheme.presheaf.map (homOfLE _).op = _
          congr 2
        rw [hEq_inv]
        have : IsIso (W₀.toScheme.presheaf.map (eqToHom hpre_inv.symm).op) :=
          Functor.map_isIso W₀.toScheme.presheaf (eqToHom hpre_inv.symm).op
        infer_instance
      infer_instance
    have hfac : jV.appLE O (W₀.ι ⁻¹ᵁ Ω) (by simp [hjV, O]) =
        V.presheaf.map (homOfLE (inf_le_left : O₀ ≤ O)).op ≫
          jV.appLE O₀ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpreO₀.symm) := by
      rw [Scheme.Hom.map_appLE]
    have hDenseO₀ : Dense (O.ι ⁻¹' (O₀ : Set V)) := by
      rw [dense_iff_inter_open]
      intro U' hU' hU'ne
      have hU'V : IsOpen (O.ι '' U') := O.isOpenEmbedding.isOpenMap U' hU'
      have hU'Vne : (O.ι '' U').Nonempty := hU'ne.image _
      obtain ⟨y, hyV, hyW⟩ := hDense.inter_open_nonempty _ hU'V hU'Vne
      obtain ⟨z, hzU', rfl⟩ := hyV
      exact ⟨z, hzU', ⟨z.2, hyW⟩⟩
    have hres_inj : Function.Injective (V.presheaf.map (homOfLE (inf_le_left : O₀ ≤ O)).op) :=
      hResInj (inf_le_left : O₀ ≤ O) hDenseO₀
    rw [hfac]
    refine ⟨(ConcreteCategory.bijective_of_isIso
        (jV.appLE O₀ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpreO₀.symm))).1.comp hres_inj, ?_⟩
    intro s hs
    let eIso := asIso (jV.appLE O₀ (W₀.ι ⁻¹ᵁ Ω) (le_of_eq hpreO₀.symm))
    let s' : Γ(V, O₀) := eIso.inv s
    have hs'eq : eIso.hom s' = s := by
      change (eIso.inv ≫ eIso.hom) s = s
      simp
    -- `s'` is integral over `B = Γ(V, O)`
    let B := Γ(V, O)
    let _ : Algebra B Γ(V, O₀) :=
      (V.presheaf.map (homOfLE (inf_le_left : O₀ ≤ O)).op).hom.toAlgebra
    have hcomp_app : f.app Ω ≫ V.presheaf.map (homOfLE (inf_le_left : O₀ ≤ O)).op ≫ eIso.hom =
        W₀.ι.app Ω := by
      have h1 : f.app Ω ≫ jV.appLE O (W₀.ι ⁻¹ᵁ Ω) (by simp [hjV, O]) =
          (jV ≫ f).appLE Ω (W₀.ι ⁻¹ᵁ Ω) (by simp [hjV]) :=
        (Scheme.Hom.comp_appLE jV f Ω (W₀.ι ⁻¹ᵁ Ω) (by simp [hjV])).symm
      dsimp only [eIso, asIso_hom]
      rw [← hfac, h1]
      have h2 := Scheme.Hom.congr_app hjV Ω
      have h3 : (jV ≫ f).appLE Ω (W₀.ι ⁻¹ᵁ Ω) (by simp [hjV]) =
          (jV ≫ f).app Ω ≫ W₀.toScheme.presheaf.map (eqToHom (by rw [hjV])).op := by
        change (jV ≫ f).app Ω ≫ W₀.toScheme.presheaf.map (homOfLE _).op = _
        congr 2
      rw [h3]
      simpa using h2.symm
    have hs'_int : _root_.IsIntegral B s' := by
      obtain ⟨p, hp, hpe⟩ := hs
      refine ⟨p.map (f.app Ω).hom, hp.map _, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso eIso.hom).1
      rw [map_zero, Polynomial.eval₂_map]
      change eIso.hom.hom (Polynomial.eval₂ ((algebraMap B Γ(V, O₀)).comp (f.app Ω).hom) s' p) = 0
      rw [Polynomial.hom_eval₂]
      have hRing : eIso.hom.hom.comp ((algebraMap B Γ(V, O₀)).comp (f.app Ω).hom) =
          (W₀.ι.app Ω).hom := by
        ext a
        exact congrArg (fun φ : Γ(U, Ω) ⟶ Γ(W₀.toScheme, W₀.ι ⁻¹ᵁ Ω) => φ a) hcomp_app
      rw [hRing, hs'eq]
      exact hpe
    -- Noetherian + normal + reduced properties of `B`
    have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨O, hO⟩
    have hB_normal := (isNormalScheme_Spec_iff_forall_localization B).mp
      (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme V› ⟨O, hO⟩)
    obtain ⟨hR, hS⟩ :=
      forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp
        hB_normal
    have : IsIntegrallyClosed B :=
      isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hS
    have : _root_.IsReduced B := inferInstance
    -- Ideal of sections whose basicOpen lies in `O₀`
    let I : Ideal B :=
      { carrier := {b : B | V.basicOpen b ≤ O₀}
        zero_mem' := by simp [Scheme.basicOpen_zero]
        add_mem' := fun ha hb => (V.basicOpen_add_le _ _).trans (sup_le ha hb)
        smul_mem' := fun c _ hx => by
          change V.basicOpen (c * _) ≤ O₀
          rw [Scheme.basicOpen_mul]
          exact inf_le_right.trans hx }
    have hMinFin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
    have hNotLe : ∀ p ∈ minimalPrimes B, ¬ I ≤ p := by
      intro p hp hIp
      have hp_prime : p.IsPrime := hp.isPrime
      let pt : PrimeSpectrum B := ⟨p, hp_prime⟩
      let eSpec : O.toScheme ≅ Spec B := hO.isoSpec
      let U' : Set (PrimeSpectrum B) := eSpec.inv ⁻¹' (O.ι ⁻¹' (O₀ : Set V))
      have hU'_open : IsOpen U' :=
        (O₀.isOpen.preimage O.ι.continuous).preimage eSpec.inv.continuous
      have hU'_dense : Dense U' := by
        rw [dense_iff_inter_open]
        intro T hT hTne
        have hTO : IsOpen (eSpec.hom ⁻¹' T) := hT.preimage eSpec.hom.continuous
        obtain ⟨t, ht⟩ := hTne
        have hTOne : (eSpec.hom ⁻¹' T).Nonempty := by
          refine ⟨eSpec.inv t, ?_⟩
          show eSpec.hom (eSpec.inv t) ∈ T
          rwa [Scheme.inv_hom_apply eSpec t]
        obtain ⟨z, hzT, hzO₀⟩ := hDenseO₀.inter_open_nonempty _ hTO hTOne
        refine ⟨eSpec.hom z, hzT, ?_⟩
        show O.ι (eSpec.inv (eSpec.hom z)) ∈ O₀
        rw [Scheme.hom_inv_apply eSpec z]
        exact hzO₀
      let Wp : Set (PrimeSpectrum B) :=
        (⋃ q ∈ (minimalPrimes B \ {p}), PrimeSpectrum.zeroLocus (q : Set B))ᶜ
      have hWp_open : IsOpen Wp := by
        rw [isOpen_compl_iff]
        exact hMinFin.sdiff.isClosed_biUnion fun q _ => PrimeSpectrum.isClosed_zeroLocus _
      have hpt_Wp : pt ∈ Wp := by
        simp only [Wp, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
          PrimeSpectrum.mem_zeroLocus, not_exists]
        rintro q ⟨hq, hqne⟩ hle
        exact hqne (le_antisymm hle (hp.2 ⟨hq.isPrime, bot_le⟩ hle))
      obtain ⟨r, hrWp, hrU'⟩ := hU'_dense.inter_open_nonempty Wp hWp_open ⟨pt, hpt_Wp⟩
      obtain ⟨q, hqmin, hqr⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ r.asIdeal)
      have hqp : q = p := by
        by_contra hne
        exact hrWp (Set.mem_biUnion ⟨hqmin, hne⟩ (by simpa [PrimeSpectrum.mem_zeroLocus] using hqr))
      subst q
      obtain ⟨_, ⟨b, rfl⟩, hrb, hbU'⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hrU' hU'_open
      have hb_not_p : b ∉ p := fun hbp => hrb (hqr hbp)
      have hb_I : b ∈ I := by
        intro x hx
        have hxO : x ∈ O := V.basicOpen_le b hx
        let y : PrimeSpectrum B := eSpec.hom ⟨x, hxO⟩
        have hy_fromSpec : hO.fromSpec y = x := by
          have := Scheme.Hom.comp_apply eSpec.hom hO.fromSpec ⟨x, hxO⟩
          rw [hO.isoSpec_hom_fromSpec] at this
          exact this.symm
        have hy_basic : y ∈ PrimeSpectrum.basicOpen b := by
          have hpre := hO.fromSpec_preimage_basicOpen b
          have : y ∈ hO.fromSpec ⁻¹ᵁ V.basicOpen b := by
            show hO.fromSpec y ∈ V.basicOpen b
            rw [hy_fromSpec]
            exact hx
          rwa [hpre] at this
        have hyU' : y ∈ U' := hbU' hy_basic
        have hinv_y : eSpec.inv y = ⟨x, hxO⟩ := Scheme.hom_inv_apply eSpec ⟨x, hxO⟩
        change (O.ι (eSpec.inv y)) ∈ O₀ at hyU'
        rw [hinv_y] at hyU'
        exact hyU'
      exact hb_not_p (hIp hb_I)
    have hNotSub : ¬ ((I : Set B) ⊆ ⋃ p ∈ minimalPrimes B, (p : Set B)) := by
      intro hsub
      by_cases hne : (minimalPrimes B).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have := (Ideal.subset_union_prime_finite hMinFin p₀ p₀
          (fun p hp _ _ => hp.isPrime)).mp hsub
        obtain ⟨p, hp, hIp⟩ := this
        exact hNotLe p hp hIp
      · simp [Set.not_nonempty_iff_eq_empty.mp hne] at hsub
    rw [Set.not_subset] at hNotSub
    obtain ⟨d, hdI, hd_not_mem⟩ := hNotSub
    simp only [Set.mem_iUnion, not_exists] at hd_not_mem
    have hd_nzd : d ∈ nonZeroDivisors B := by
      rw [mem_nonZeroDivisors_iff_right]
      intro x hxd
      have hx_sInf : x ∈ sInf (minimalPrimes B) := by
        rw [Submodule.mem_sInf]
        intro (p : Ideal B) hp
        have hprime : p.IsPrime := hp.isPrime
        have hxdp : x * d ∈ p := by rw [hxd]; exact p.zero_mem
        exact (hprime.mem_or_mem hxdp).resolve_right (hd_not_mem p hp)
      rw [Ideal.sInf_minimalPrimes] at hx_sInf
      exact isNilpotent_iff_eq_zero.mp hx_sInf
    -- Localize at `d` and embed into `FractionRing B`
    let D : V.Opens := V.basicOpen d
    have hD_le_O₀ : D ≤ O₀ := hdI
    have hD_le_O : D ≤ O := hD_le_O₀.trans inf_le_left
    let _ : Algebra B Γ(V, D) := (V.presheaf.map (homOfLE hD_le_O).op).hom.toAlgebra
    have hLocD : IsLocalization.Away d Γ(V, D) := hO.isLocalization_basicOpen d
    have hsub_nzd : Submonoid.powers d ≤ Submonoid.comap (RingHom.id B) (nonZeroDivisors B) := by
      rintro _ ⟨n, rfl⟩
      exact Submonoid.pow_mem (nonZeroDivisors B) hd_nzd n
    let ι : Γ(V, D) →+* FractionRing B :=
      IsLocalization.map (FractionRing B) (RingHom.id B) hsub_nzd
    have hι_inj : Function.Injective ι :=
      IsLocalization.map_injective_of_injective_of_le_nonZeroDivisors Γ(V, D) (FractionRing B)
        Function.injective_id hsub_nzd le_rfl
    let resD : Γ(V, O₀) →+* Γ(V, D) := (V.presheaf.map (homOfLE hD_le_O₀).op).hom
    have hresD_alg : ∀ b : B, resD (algebraMap B Γ(V, O₀) b) = algebraMap B Γ(V, D) b := by
      intro b
      change (V.presheaf.map (homOfLE (inf_le_left : O₀ ≤ O)).op ≫
        V.presheaf.map (homOfLE hD_le_O₀).op) b = V.presheaf.map (homOfLE hD_le_O).op b
      rw [← Functor.map_comp]
      rfl
    have hι_alg : ∀ b : B, ι (algebraMap B Γ(V, D) b) = algebraMap B (FractionRing B) b := by
      intro b
      simp [ι]
    have hs'_frac_int : _root_.IsIntegral B (ι (resD s')) := by
      obtain ⟨p, hp, hpe⟩ := hs'_int
      refine ⟨p, hp, ?_⟩
      have hcomp_ring : (ι.comp resD).comp (algebraMap B Γ(V, O₀)) =
          algebraMap B (FractionRing B) := by
        ext b
        exact (congrArg ι (hresD_alg b)).trans (hι_alg b)
      have h1 := congrArg (ι.comp resD) hpe
      rw [map_zero, Polynomial.hom_eval₂, hcomp_ring] at h1
      exact h1
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs'_frac_int
    have hresD_eq : resD (algebraMap B Γ(V, O₀) b) = resD s' := by
      apply hι_inj
      rw [hresD_alg, hι_alg, hb]
    -- `D` is dense in `O₀`
    have hDenseD : Dense (O₀.ι ⁻¹' (D : Set V)) := by
      rw [dense_iff_inter_open]
      intro W' hW' ⟨⟨x, hxO₀⟩, hxW'⟩
      have hxO : x ∈ O := hxO₀.1
      let eSpec : O.toScheme ≅ Spec B := hO.isoSpec
      let r : PrimeSpectrum B := eSpec.hom ⟨x, hxO⟩
      obtain ⟨p, hpmin, hpr⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ r.asIdeal)
      let pt : PrimeSpectrum B := ⟨p, hpmin.isPrime⟩
      have hpt_spec : Specializes pt r := by
        rw [specializes_iff_forall_open]
        intro U₁ hU₁ hrU₁
        obtain ⟨_, ⟨a, rfl⟩, hra, haU₁⟩ :=
          PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hrU₁ hU₁
        exact haU₁ (fun hap => hra (hpr hap))
      let W'V : Set V := O₀.ι '' W'
      have hW'V_open : IsOpen W'V := O₀.isOpenEmbedding.isOpenMap W' hW'
      let W'Spec : Set (PrimeSpectrum B) := hO.fromSpec ⁻¹' W'V
      have hW'Spec_open : IsOpen W'Spec := hW'V_open.preimage hO.fromSpec.continuous
      have hr_W'Spec : r ∈ W'Spec := by
        show hO.fromSpec (eSpec.hom ⟨x, hxO⟩) ∈ W'V
        have hcomp_pt := Scheme.Hom.comp_apply eSpec.hom hO.fromSpec ⟨x, hxO⟩
        rw [hO.isoSpec_hom_fromSpec] at hcomp_pt
        rw [← hcomp_pt]
        exact ⟨⟨x, hxO₀⟩, hxW', rfl⟩
      have hpt_W'Spec : pt ∈ W'Spec := hpt_spec.mem_open hW'Spec_open hr_W'Spec
      obtain ⟨z, hzW', hzEq⟩ := hpt_W'Spec
      have hzD : O₀.ι z ∈ D := by
        rw [hzEq]
        have hpt_basic : pt ∈ PrimeSpectrum.basicOpen d := hd_not_mem p hpmin
        have hpre := hO.fromSpec_preimage_basicOpen d
        rw [← hpre] at hpt_basic
        exact hpt_basic
      exact ⟨z, hzW', hzD⟩
    have hresD_inj : Function.Injective resD := hResInj hD_le_O₀ hDenseD
    have hb_eq : algebraMap B Γ(V, O₀) b = s' := hresD_inj hresD_eq
    refine ⟨b, ?_⟩
    change eIso.hom (algebraMap B Γ(V, O₀) b) = s
    rw [hb_eq, hs'eq]
  let j₁ : W₀.toScheme ⟶ U₁ := inv (f₁ ∣_ W₀) ≫ (f₁ ⁻¹ᵁ W₀).ι
  let j₂ : W₀.toScheme ⟶ U₂ := inv (f₂ ∣_ W₀) ≫ (f₂ ⁻¹ᵁ W₀).ι
  have hj₁ : W₀.ι = j₁ ≫ f₁ := by
    dsimp [j₁]
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hj₂ : W₀.ι = j₂ ≫ f₂ := by
    dsimp [j₂]
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have : IsIso (W₀.ι.normalizationDesc j₁ f₁ hj₁) := hNormIso f₁ hDense₁
  have : IsIso (W₀.ι.normalizationDesc j₂ f₂ hj₂) := hNormIso f₂ hDense₂
  let d₁ := asIso (W₀.ι.normalizationDesc j₁ f₁ hj₁)
  let d₂ := asIso (W₀.ι.normalizationDesc j₂ f₂ hj₂)
  refine ⟨d₁.symm ≪≫ d₂, ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, d₂, asIso_hom,
      Scheme.Hom.normalizationDesc_comp]
    rw [← cancel_epi d₁.hom, Iso.hom_inv_id_assoc]
    simp [d₁]
  · intro g hg
    rw [← cancel_epi d₁.hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    apply Scheme.Hom.normalization.hom_ext W₀.ι (d₁.hom ≫ g) d₂.hom f₂
    · rw [← Category.assoc]
      change (W₀.ι.toNormalization ≫ W₀.ι.normalizationDesc j₁ f₁ hj₁) ≫ g =
        W₀.ι.toNormalization ≫ W₀.ι.normalizationDesc j₂ f₂ hj₂
      rw [Scheme.Hom.toNormalization_normalizationDesc, Scheme.Hom.toNormalization_normalizationDesc]
      have hmem : ∀ x : W₀.toScheme, (j₁ ≫ g) x ∈ f₂ ⁻¹ᵁ W₀ := by
        intro x
        change f₂ ((j₁ ≫ g) x) ∈ W₀
        rw [← Scheme.Hom.comp_apply, Category.assoc, hg, ← hj₁]
        exact x.2
      let lift : W₀.toScheme ⟶ (f₂ ⁻¹ᵁ W₀).toScheme :=
        IsOpenImmersion.lift (f₂ ⁻¹ᵁ W₀).ι (j₁ ≫ g) (by
          rintro _ ⟨x, rfl⟩
          exact ⟨⟨(j₁ ≫ g) x, hmem x⟩, rfl⟩)
      have hlift : lift ≫ (f₂ ⁻¹ᵁ W₀).ι = j₁ ≫ g := IsOpenImmersion.lift_fac _ _ _
      have hlift_f₂ : lift ≫ (f₂ ∣_ W₀) = 𝟙 W₀.toScheme := by
        rw [← cancel_mono W₀.ι, Category.assoc, morphismRestrict_ι,
          Category.id_comp, ← Category.assoc, hlift, Category.assoc, hg, ← hj₁]
      have hlift_eq : lift = inv (f₂ ∣_ W₀) := by
        rw [← cancel_mono (f₂ ∣_ W₀), hlift_f₂, IsIso.inv_hom_id]
      rw [← hlift, hlift_eq]
    · rw [Category.assoc, hg]
      exact Scheme.Hom.normalizationDesc_comp W₀.ι j₁ f₁ hj₁
    · exact Scheme.Hom.normalizationDesc_comp W₀.ι j₂ f₂ hj₂

end HodgeAtoms.Stack
