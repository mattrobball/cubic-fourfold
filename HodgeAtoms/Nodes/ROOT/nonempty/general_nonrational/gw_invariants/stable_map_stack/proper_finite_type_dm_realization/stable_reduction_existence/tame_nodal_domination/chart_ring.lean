module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_neighborhood
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_etale_at
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.ChartRing
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocalStructure.OpenCopies
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Construction of the étale monomial chart around a closed special-fibre point from a
monomial factorization of the germ of the uniformizer in the stalk. -/
theorem exists_monomial_chart_of_factorization {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) {π : R} (hπ : Irreducible π) (x : M.total)
    (hxc : IsClosed ({x} : Set M.total))
    (hx : M.toBase x = IsLocalRing.closedPoint R)
    [IsRegularLocalRing (M.total.presheaf.stalk x)]
    (hdim : ringKrullDim (M.total.presheaf.stalk x) = 2)
    (z : Fin 2 → M.total.presheaf.stalk x) (w : (M.total.presheaf.stalk x)ˣ)
    {a b : ℕ} (ha : 0 < a)
    (hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (M.total.presheaf.stalk x))
    (ht : ((Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appTop ≫
        M.total.presheaf.germ ⊤ x trivial).hom π =
        (w : M.total.presheaf.stalk x) * z 0 ^ a * z 1 ^ b) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ M.total)
      (ψ : U ⟶ Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))),
      Etale φ ∧ Etale ψ ∧
        φ ≫ M.toBase = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ∧
        x ∈ Set.range φ := by
  classical
  obtain ⟨V, hVaff, hxV, y0, y1, sw, swi, hunit, hrel, hy0, hy1, hsw, hswi⟩ :=
    exists_affine_open_sections_of_factorization (M := M) (π := π) (x := x) (z := z) (w := w)
      (a := a) (b := b) ha ht
  let S : Type u := Γ(M.total, V)
  let φHom : CommRingCat.of R ⟶ Γ(M.total, V) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appLE ⊤ V (by simp)
  letI : Algebra R S := φHom.hom.toAlgebra
  -- `S` is of finite type over `R`.
  haveI : LocallyOfFiniteType M.toBase := inferInstance
  have hFT_app : (M.toBase.appLE ⊤ V (by simp)).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE M.toBase (isAffineOpen_top _) hVaff (by simp)
  have hFT_φ : φHom.hom.FiniteType :=
    hFT_app.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  haveI : Algebra.FiniteType R S := RingHom.finiteType_algebraMap.mp hFT_φ
  haveI : Nontrivial S := by
    let p0 : PrimeSpectrum S := hVaff.primeIdealOf ⟨x, hxV⟩
    refine ⟨⟨0, 1, fun h01 => p0.isPrime.ne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one]
    rw [← h01]
    exact p0.asIdeal.zero_mem
  -- The adjoin-root extension making the unit a power.
  let P : Polynomial S := Polynomial.X ^ a - Polynomial.C sw
  let T : Type u := AdjoinRoot P
  let W : T := AdjoinRoot.root P
  have hPmonic : P.Monic := by
    simpa [P] using Polynomial.monic_X_pow_sub_C (R := S) sw ha.ne'
  have hPdeg : 0 < P.degree := by
    change 0 < (Polynomial.X ^ a - Polynomial.C sw).degree
    rw [Polynomial.degree_X_pow_sub_C ha]
    exact WithBot.coe_lt_coe.mpr ha
  have hWpow : W ^ a = algebraMap S T sw := by
    simpa [W, T, P] using AdjoinRoot.root_X_pow_sub_C_pow (R := S) a sw
  have hsw_unit : IsUnit sw := isUnit_iff_exists_inv.mpr ⟨swi, hunit⟩
  letI : Algebra ℚ S := ((algebraMap R S).comp (algebraMap ℚ R)).toAlgebra
  have ha_unit_S : IsUnit (a : S) := by
    have hQ : IsUnit (a : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne')
    have hm := hQ.map (algebraMap ℚ S)
    simpa using hm
  haveI hetale_ST : Algebra.Etale S T := by
    simpa [T, P] using
      Stacks.CyclicCover.etale_adjoinRoot (Q := S) (n := a) (u := sw)
        ha.ne' ha_unit_S hsw_unit
  haveI : Algebra.FiniteType R T := inferInstance
  haveI : Algebra.FinitePresentation S T := hetale_ST.finitePresentation
  haveI : Algebra.FiniteType S T := inferInstance
  -- The target plane model.
  let I0 : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}
  let P0 : Type u := MvPolynomial (Fin 2) R ⧸ I0
  let x0P : P0 := Ideal.Quotient.mk I0 (MvPolynomial.X 0)
  let x1P : P0 := Ideal.Quotient.mk I0 (MvPolynomial.X 1)
  -- The algebra map from the plane model to `T`.
  let z0T : T := W * algebraMap S T y0
  let z1T : T := algebraMap S T y1
  let aeval : MvPolynomial (Fin 2) R →ₐ[R] T := MvPolynomial.aeval ![z0T, z1T]
  have hrelT : aeval ((MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b -
      MvPolynomial.C π) = 0 := by
    have hx0eval : aeval (MvPolynomial.X 0) = z0T := by simp [aeval]
    have hx1eval : aeval (MvPolynomial.X 1) = z1T := by simp [aeval]
    have hCeval : aeval (MvPolynomial.C π) = algebraMap R T π := by simp [aeval]
    rw [map_sub, map_mul, map_pow, map_pow, hx0eval, hx1eval, hCeval]
    have hz0pow : z0T ^ a = algebraMap S T sw * algebraMap S T (y0 ^ a) := by
      dsimp only [z0T]
      rw [mul_pow, hWpow, map_pow]
    have hz1pow : z1T ^ b = algebraMap S T (y1 ^ b) := by
      dsimp only [z1T]
      rw [map_pow]
    rw [hz0pow, hz1pow]
    have hπT : algebraMap R T π = algebraMap S T (φHom.hom π) := by
      rw [IsScalarTower.algebraMap_apply R S T]
      rfl
    rw [hπT, ← map_mul, ← map_mul, ← hrel, sub_self]
  have hker : ∀ y ∈ I0, (aeval : MvPolynomial (Fin 2) R →+* T) y = 0 := by
    intro y hy
    change aeval y = 0
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [map_mul, hrelT, mul_zero]
  let f : P0 →ₐ[R] T := Ideal.Quotient.liftₐ I0 aeval hker
  have hfx0 : f x0P = W * algebraMap S T y0 := by
    change Ideal.Quotient.lift I0 (aeval : MvPolynomial (Fin 2) R →+* T) hker
      (Ideal.Quotient.mk I0 (MvPolynomial.X 0)) = z0T
    rw [Ideal.Quotient.lift_mk]
    change (aeval : MvPolynomial (Fin 2) R →+* T) (MvPolynomial.X 0) = z0T
    simp [aeval]
  have hfx1 : f x1P = algebraMap S T y1 := by
    change Ideal.Quotient.lift I0 (aeval : MvPolynomial (Fin 2) R →+* T) hker
      (Ideal.Quotient.mk I0 (MvPolynomial.X 1)) = z1T
    rw [Ideal.Quotient.lift_mk]
    change (aeval : MvPolynomial (Fin 2) R →+* T) (MvPolynomial.X 1) = z1T
    simp [aeval]
  -- The prime of `S` corresponding to `x`.
  let pX : PrimeSpectrum S := hVaff.primeIdealOf ⟨x, hxV⟩
  have hpX_max : pX.asIdeal.IsMaximal :=
    hVaff.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hxc
  have hfromSpec_pX : hVaff.fromSpec pX = x := hVaff.fromSpec_primeIdealOf ⟨x, hxV⟩
  -- The stalk at `x` is the localization of `S` at `pX`.
  let O := M.total.presheaf.stalk x
  let ρ : S →+* O := (M.total.presheaf.germ V x hxV).hom
  letI : Algebra S O := ρ.toAlgebra
  haveI hlocO : IsLocalization.AtPrime O pX.asIdeal := hVaff.isLocalization_stalk ⟨x, hxV⟩
  -- `pX` contains the images of `y0`, `y1`.
  have hy0_alg : algebraMap S O y0 = z 0 := hy0
  have hy1_alg : algebraMap S O y1 = z 1 := hy1
  have hz0_max : z 0 ∈ IsLocalRing.maximalIdeal O := by
    rw [← hspan]
    exact Ideal.subset_span ⟨0, rfl⟩
  have hz1_max : z 1 ∈ IsLocalRing.maximalIdeal O := by
    rw [← hspan]
    exact Ideal.subset_span ⟨1, rfl⟩
  have hy0_p : y0 ∈ pX.asIdeal := by
    have hmem : y0 ∈ Ideal.under S (IsLocalRing.maximalIdeal O) := by
      change algebraMap S O y0 ∈ IsLocalRing.maximalIdeal O
      rw [hy0_alg]
      exact hz0_max
    rw [IsLocalization.AtPrime.under_maximalIdeal (R := S) O pX.asIdeal] at hmem
    exact hmem
  have hy1_p : y1 ∈ pX.asIdeal := by
    have hmem : y1 ∈ Ideal.under S (IsLocalRing.maximalIdeal O) := by
      change algebraMap S O y1 ∈ IsLocalRing.maximalIdeal O
      rw [hy1_alg]
      exact hz1_max
    rw [IsLocalization.AtPrime.under_maximalIdeal (R := S) O pX.asIdeal] at hmem
    exact hmem
  -- Choose a maximal ideal of `T` over `pX`.
  have hinjT : Function.Injective (algebraMap S T) := by
    simpa [T, P] using
      AdjoinRoot.of.injective_of_monic_of_degree_pos (R := S) (f := P) hPmonic hPdeg
  have hkerT : RingHom.ker (algebraMap S T) ≤ pX.asIdeal := by
    intro r hr
    have h0 : algebraMap S T r = algebraMap S T 0 := by
      simpa using (RingHom.mem_ker.mp hr)
    have hr0 : r = 0 := hinjT h0
    rw [hr0]
    exact pX.asIdeal.zero_mem
  haveI hInt_ST : Algebra.IsIntegral S T := by
    simpa [T, P] using AdjoinRoot.isIntegral_of_monic (R := S) (g := P) hPmonic
  obtain ⟨q, hqmax, hqunder⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := S) (S := T) pX.asIdeal hkerT
  let u : Spec (.of T) := ⟨q, hqmax.isPrime⟩
  have hu_max : u.asIdeal.IsMaximal := hqmax
  let ψ0 : Spec (.of T) ⟶ Spec (.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S T))
  have hψ0u : ψ0 u = pX := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap S T) q = pX.asIdeal
    simpa only [Ideal.under] using hqunder
  haveI : Etale ψ0 := by
    dsimp only [ψ0]
    infer_instance
  haveI : Etale hVaff.fromSpec :=
    ((AlgebraicGeometry.isOpenImmersion_iff_etale_and_universallyInjective
      hVaff.fromSpec).mp (inferInstance : IsOpenImmersion hVaff.fromSpec)).1
  haveI : Etale (ψ0 ≫ hVaff.fromSpec) := inferInstance
  have hpt : (ψ0 ≫ hVaff.fromSpec) u = x := by
    change hVaff.fromSpec (ψ0 u) = x
    rw [hψ0u, hfromSpec_pX]
  -- The stalk at `u` is regular of dimension two.
  haveI hreg_u : IsRegularLocalRing ((Spec (.of T)).presheaf.stalk u) := by
    have hiff := Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_etale
      (ψ0 ≫ hVaff.fromSpec) u
    rw [hiff, hpt]
    exact (inferInstance : IsRegularLocalRing O)
  have hdim_u : ringKrullDim ((Spec (.of T)).presheaf.stalk u) = 2 := by
    have h := Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale
      (ψ0 ≫ hVaff.fromSpec) u
    rw [h, hpt, hdim]
  -- Compare the local rings at `x` and at the prime of `Spec S`.
  let pUspec : Spec (.of S) := ψ0 u
  let B0 := (Spec (.of S)).presheaf.stalk pUspec
  let b0Map : S →+* B0 :=
    ((Scheme.ΓSpecIso (.of S)).inv ≫
      (Spec (.of S)).presheaf.germ ⊤ pUspec trivial).hom
  letI : Algebra S B0 := b0Map.toAlgebra
  haveI hlocB0 : IsLocalization.AtPrime B0 pX.asIdeal := by
    have h := isLocalization_atPrime_stalk_Spec (show PrimeSpectrum S from pUspec)
    have hpU : (show PrimeSpectrum S from pUspec) = pX := by
      apply PrimeSpectrum.ext
      exact congrArg (fun z : Spec (.of S) => z.asIdeal) hψ0u
    simpa [hpU] using h
  let eAlg : B0 ≃ₐ[S] O :=
    IsLocalization.algEquiv (pX.asIdeal.primeCompl) B0 O
  let e : B0 ≃+* O := eAlg.toRingEquiv
  have he_comp_alg : (e : B0 →+* O).comp (algebraMap S B0) = algebraMap S O := by
    ext s
    exact eAlg.commutes s
  have hmaxB0 : pX.asIdeal.map (algebraMap S B0) = IsLocalRing.maximalIdeal B0 :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (R := S) pX.asIdeal B0
  have hmaxO : pX.asIdeal.map (algebraMap S O) = IsLocalRing.maximalIdeal O :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (R := S) pX.asIdeal O
  have hmap_max : (IsLocalRing.maximalIdeal B0).map (e : B0 →+* O) =
      IsLocalRing.maximalIdeal O := by
    rw [← hmaxB0, Ideal.map_map, he_comp_alg, hmaxO]
  let J0 : Ideal B0 :=
    Ideal.span {algebraMap S B0 y0, algebraMap S B0 y1}
  have hJmap : J0.map (e : B0 →+* O) = IsLocalRing.maximalIdeal O := by
    dsimp only [J0]
    rw [Ideal.map_span, Set.image_pair]
    have hz0 : (e : B0 →+* O) (algebraMap S B0 y0) = z 0 := by
      change eAlg (algebraMap S B0 y0) = z 0
      rw [eAlg.commutes]
      exact hy0_alg
    have hz1 : (e : B0 →+* O) (algebraMap S B0 y1) = z 1 := by
      change eAlg (algebraMap S B0 y1) = z 1
      rw [eAlg.commutes]
      exact hy1_alg
    rw [hz0, hz1]
    have hrange : Set.range z = {z 0, z 1} := by
      ext t
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrange, hspan]
  have hmap_back (I : Ideal B0) :
      (I.map (e : B0 →+* O)).map (e.symm : O →+* B0) = I := by
    rw [Ideal.map_map]
    have hcomp : (e.symm : O →+* B0).comp (e : B0 →+* O) = RingHom.id B0 := by
      ext t
      simp
    rw [hcomp]
    exact Ideal.map_id I
  have hmax_back :
      (IsLocalRing.maximalIdeal O).map (e.symm : O →+* B0) =
        IsLocalRing.maximalIdeal B0 := by
    rw [← hmap_max, hmap_back]
  have hgen_B0 : J0 = IsLocalRing.maximalIdeal B0 := by
    calc J0 = (J0.map (e : B0 →+* O)).map (e.symm : O →+* B0) := (hmap_back J0).symm
      _ = (IsLocalRing.maximalIdeal O).map (e.symm : O →+* B0) := by rw [hJmap]
      _ = IsLocalRing.maximalIdeal B0 := hmax_back
  -- Compare the local rings of `Spec S` and `Spec T` at `pX` and `u`.
  let B' := (Spec (.of T)).presheaf.stalk u
  let tMap : T →+* B' :=
    ((Scheme.ΓSpecIso (.of T)).inv ≫
      (Spec (.of T)).presheaf.germ ⊤ u trivial).hom
  letI : Algebra T B' := tMap.toAlgebra
  letI : Algebra B0 B' := (ψ0.stalkMap u).hom.toAlgebra
  haveI : LocallyOfFiniteType ψ0 := by
    dsimp only [ψ0]
    exact HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType S T))
  have hEtaleAt_ψ0 : Stacks.AlgebraicGeometry.EtaleAt ψ0 u :=
    (Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt ψ0).mp inferInstance u
  have hUnramAt : Stacks.AlgebraicGeometry.UnramifiedAt ψ0 u :=
    Stacks.Discriminant.unramifiedAt_of_etaleAt ψ0 u hEtaleAt_ψ0
  have hfuHom : (ψ0.stalkMap u).hom.FormallyUnramified :=
    (Stacks.AlgebraicGeometry.unramifiedAt_iff_formallyUnramified_stalkMap ψ0 u).mp hUnramAt
  have : IsLocalHom (algebraMap B0 B') := by
    change IsLocalHom (ψ0.stalkMap u).hom
    infer_instance
  have : Algebra.EssFiniteType B0 B' :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap ψ0 u)
  have hfuAlg : Algebra.FormallyUnramified B0 B' := by
    apply (RingHom.formallyUnramified_algebraMap (R := B0) (S := B')).mp
    change (ψ0.stalkMap u).hom.FormallyUnramified
    exact hfuHom
  have hmax_B0_B' : (IsLocalRing.maximalIdeal B0).map (algebraMap B0 B') =
      IsLocalRing.maximalIdeal B' :=
    (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mp hfuAlg).2
  have hcomm : (algebraMap B0 B').comp b0Map = tMap.comp (algebraMap S T) := by
    have hcat : (Scheme.ΓSpecIso (.of S)).inv ≫
        (Spec (.of S)).presheaf.germ ⊤ pUspec trivial ≫ ψ0.stalkMap u =
        CommRingCat.ofHom (algebraMap S T) ≫
          (Scheme.ΓSpecIso (.of T)).inv ≫
            (Spec (.of T)).presheaf.germ ⊤ u trivial := by
      rw [ψ0.germ_stalkMap ⊤ u trivial]
      change (Scheme.ΓSpecIso (.of S)).inv ≫ ψ0.appTop ≫
          (Spec (.of T)).presheaf.germ ⊤ u trivial = _
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    exact congrArg CommRingCat.Hom.hom hcat
  have hgen_B' :
      Ideal.span {tMap (algebraMap S T y0), tMap (algebraMap S T y1)} =
        IsLocalRing.maximalIdeal B' := by
    rw [← hmax_B0_B', ← hgen_B0]
    dsimp only [J0]
    rw [Ideal.map_span, Set.image_pair]
    have h0 : algebraMap B0 B' (algebraMap S B0 y0) =
        tMap (algebraMap S T y0) := by
      change algebraMap B0 B' (b0Map y0) = _
      exact RingHom.congr_fun hcomm y0
    have h1 : algebraMap B0 B' (algebraMap S B0 y1) =
        tMap (algebraMap S T y1) := by
      change algebraMap B0 B' (b0Map y1) = _
      exact RingHom.congr_fun hcomm y1
    simp only [h0, h1]
  -- The root `W` is a unit in `T`.
  have hW_unit_T : IsUnit W := by
    apply (isUnit_pow_iff ha.ne').mp
    rw [hWpow]
    exact hsw_unit.map (algebraMap S T)
  -- Check the hypotheses of the local étaleness criterion.
  have hq_mem_y0 : algebraMap S T y0 ∈ u.asIdeal := by
    change algebraMap S T y0 ∈ q
    have hmem : y0 ∈ Ideal.under S q := by
      rw [hqunder]
      exact hy0_p
    exact hmem
  have hq_mem_y1 : algebraMap S T y1 ∈ u.asIdeal := by
    change algebraMap S T y1 ∈ q
    have hmem : y1 ∈ Ideal.under S q := by
      rw [hqunder]
      exact hy1_p
    exact hmem
  have hx0_mem : f x0P ∈ u.asIdeal := by
    rw [hfx0]
    exact Ideal.mul_mem_left _ W hq_mem_y0
  have hx1_mem : f x1P ∈ u.asIdeal := by
    rw [hfx1]
    exact hq_mem_y1
  have hgen_u :
      Ideal.span {tMap (f x0P), tMap (f x1P)} =
        IsLocalRing.maximalIdeal ((Spec (.of T)).presheaf.stalk u) := by
    rw [hfx0, hfx1]
    have hWmap : tMap (W * algebraMap S T y0) =
        tMap W * tMap (algebraMap S T y0) := by rw [map_mul]
    rw [hWmap]
    have hspan_root :
        Ideal.span {tMap W * tMap (algebraMap S T y0), tMap (algebraMap S T y1)} =
          Ideal.span {tMap (algebraMap S T y0), tMap (algebraMap S T y1)} := by
      refine le_antisymm ?_ ?_
      · apply Ideal.span_le.mpr
        rintro t (rfl | rfl)
        · exact Ideal.mul_mem_left _ (tMap W) (Ideal.subset_span (by simp))
        · exact Ideal.subset_span (by simp)
      · apply Ideal.span_le.mpr
        rintro t (rfl | rfl)
        · obtain ⟨v, hv⟩ := hW_unit_T.map tMap
          have hmem : tMap W * tMap (algebraMap S T y0) ∈
              Ideal.span {tMap W * tMap (algebraMap S T y0),
                tMap (algebraMap S T y1)} :=
            Ideal.subset_span (by simp)
          have hcalc : ((v⁻¹ : ((B' : Type u)ˣ)) : (B' : Type u)) *
              (tMap W * tMap (algebraMap S T y0)) =
              tMap (algebraMap S T y0) := by
            rw [← hv, ← mul_assoc]
            have hv_inv : ((v⁻¹ : ((B' : Type u)ˣ)) : (B' : Type u)) *
                (v : (B' : Type u)) = 1 := by
              simpa using congrArg (fun w : (B' : Type u)ˣ => (w : (B' : Type u))) v.inv_mul
            rw [hv_inv, one_mul]
          have hmem' : ((v⁻¹ : ((B' : Type u)ˣ)) : (B' : Type u)) *
              (tMap W * tMap (algebraMap S T y0)) ∈
              Ideal.span {tMap W * tMap (algebraMap S T y0),
                tMap (algebraMap S T y1)} :=
            Ideal.mul_mem_left _ ((v⁻¹ : ((B' : Type u)ˣ)) : (B' : Type u)) hmem
          rwa [hcalc] at hmem'
        · exact Ideal.subset_span (by simp)
    rw [hspan_root, hgen_B']
  have hEtaleAt :
      Stacks.AlgebraicGeometry.EtaleAt (Spec.map (CommRingCat.ofHom f.toRingHom)) u :=
    HodgeAtoms.Stack.etaleAt_specMap_monomial
      (R := R) (hπ := hπ) (a := a) (b := b) (ha := ha)
      (T := T) f u hu_max hdim_u hx0_mem hx1_mem hgen_u
  -- Take an étale open neighborhood of `u`.
  obtain ⟨Uop, huU, hEtale_ψ⟩ :=
    Stacks.AlgebraicGeometry.exists_open_etale_of_etaleAt
      (Spec.map (CommRingCat.ofHom f.toRingHom)) hEtaleAt
  let U' : Scheme.{u} := Uop.toScheme
  let ψ' : Spec (.of T) ⟶ Spec (.of P0) := Spec.map (CommRingCat.ofHom f.toRingHom)
  let ψ : U' ⟶ Spec (.of P0) := Uop.ι ≫ ψ'
  let φ : U' ⟶ M.total := Uop.ι ≫ ψ0 ≫ hVaff.fromSpec
  haveI : Etale Uop.ι :=
    ((AlgebraicGeometry.isOpenImmersion_iff_etale_and_universallyInjective
      Uop.ι).mp (inferInstance : IsOpenImmersion Uop.ι)).1
  have hEtale_ψ' : Etale ψ := by
    dsimp only [ψ, ψ']
    exact hEtale_ψ
  have hEtale_φ : Etale φ := by
    dsimp only [φ]
    infer_instance
  have hfromSpec :
      hVaff.fromSpec ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    have h := AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_SpecMap
      (R := CommRingCat.of R) M.toBase hVaff
    rw [h]
    congr 1
  have hmid1 :
      ψ0 ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
        Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    dsimp only [ψ0]
    rw [← Spec.map_comp]
    congr 1
  have hmid2 :
      Spec.map (CommRingCat.ofHom (algebraMap R T)) =
        ψ' ≫ Spec.map (CommRingCat.ofHom (algebraMap R P0)) := by
    dsimp only [ψ']
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact (f.commutes r).symm
  have hcompat :
      φ ≫ M.toBase =
        ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R P0)) := by
    dsimp only [φ, ψ]
    calc Uop.ι ≫ ψ0 ≫ hVaff.fromSpec ≫ M.toBase
        = Uop.ι ≫ ψ0 ≫ (hVaff.fromSpec ≫ M.toBase) := by simp only [Category.assoc]
      _ = Uop.ι ≫ (ψ0 ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
          rw [hfromSpec]
      _ = Uop.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) := by rw [hmid1]
      _ = Uop.ι ≫ (ψ' ≫ Spec.map (CommRingCat.ofHom (algebraMap R P0))) := by rw [hmid2]
      _ = Uop.ι ≫ ψ' ≫ Spec.map (CommRingCat.ofHom (algebraMap R P0)) := by
          simp only [Category.assoc]
  have hx_range : x ∈ Set.range φ := by
    refine ⟨⟨u, huU⟩, ?_⟩
    change hVaff.fromSpec (ψ0 u) = x
    rw [hψ0u, hfromSpec_pX]
  exact ⟨U', φ, ψ, hEtale_φ, hEtale_ψ', hcompat, hx_range⟩

end HodgeAtoms.Stack
