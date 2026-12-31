module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.monomial_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.pullback

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

private instance smoothOfRelativeDimension_pullback_snd_one
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [SmoothOfRelativeDimension 1 f] :
    SmoothOfRelativeDimension 1 (pullback.snd f g) :=
  (AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (IsPullback.of_hasPullback f g) ‹_›

/-- The chart of the normalization pulled back from one monomial chart is at worst nodal of
relative dimension one over the Eisenstein base. The chart etale-covers the locus lying over
the closed point, the normalization over that chart is computed by the plane monomial
calculation, and nodality is preserved under the etale chart base change. -/
theorem atWorstNodal_normalization_chart {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) {π : R} (hπ : Irreducible π)
    (E : TauCeti.FiniteDVRExtension R K) {ρ : E.localRing} {e : ℕ}
    (he : 0 < e) (hρpow : ρ ^ e = algebraMap R E.localRing π) (hρ : Irreducible ρ)
    (M' : TauCeti.Model E.localRing E.extensionField
        (pullback toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))))
        (pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))))
    (q : M'.total ⟶ M.total)
    (hq : IsPullback q M'.toBase M.toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))))
    {a b : ℕ} (U : Scheme.{u}) (φ : U ⟶ M.total)
    (ψ : U ⟶
      Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π})))
    (ha : 0 < a) (hφ : Etale φ) (hψ : Etale ψ)
    (hcompat : φ ≫ M.toBase = ψ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
    (hae : a ∣ e) (hbe : b = 0 ∨ b ∣ e) :
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (pullback.fst M'.genericι.fromNormalization (pullback.snd φ q) ≫
        (M'.genericι.fromNormalization ≫ M'.toBase)) := by
  classical
  -- The chart base-changed to the Eisenstein DVR, mapping down to the monomial chart.
  have htU : (pullback.fst φ q ≫ ψ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))) =
      (pullback.snd φ q ≫ M'.toBase) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) :=
    calc (pullback.fst φ q ≫ ψ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
            Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π})))
        = pullback.fst φ q ≫ (ψ ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
              Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b
                - MvPolynomial.C π})))) := Category.assoc _ _ _
      _ = pullback.fst φ q ≫ (φ ≫ M.toBase) := by rw [hcompat]
      _ = (pullback.fst φ q ≫ φ) ≫ M.toBase := (Category.assoc _ _ _).symm
      _ = (pullback.snd φ q ≫ q) ≫ M.toBase := by rw [pullback.condition]
      _ = pullback.snd φ q ≫ (q ≫ M.toBase) := Category.assoc _ _ _
      _ = pullback.snd φ q ≫ (M'.toBase ≫
            Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) := by rw [hq.w]
      _ = (pullback.snd φ q ≫ M'.toBase) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) :=
            (Category.assoc _ _ _).symm
  let u := pullback.lift (pullback.fst φ q ≫ ψ) (pullback.snd φ q ≫ M'.toBase) htU
  have hu_fst : u ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) =
      pullback.fst φ q ≫ ψ :=
    pullback.lift_fst _ _ _
  have hu_snd : u ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) =
      pullback.snd φ q ≫ M'.toBase :=
    pullback.lift_snd _ _ _
  -- The chart base-change is etale over the monomial chart.
  have hs : IsPullback (pullback.fst φ q) (u ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))))
      (ψ ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
      (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) := by
    have h := IsPullback.paste_vert (IsPullback.of_hasPullback φ q) hq
    rw [hcompat] at h
    rwa [← hu_snd] at h
  have hcomm : IsPullback (pullback.fst φ q) u ψ
      (pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)))) :=
    IsPullback.of_bot hs hu_fst.symm (IsPullback.of_hasPullback _ _)
  haveI : Etale u :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hcomm hψ
  -- The common generic fibre, base-changed to the Eisenstein extension field.
  set WK := pullback M'.genericι (pullback.snd φ q) with hWK
  set tX := pullback.fst M'.genericι (pullback.snd φ q) with htXdef
  set jW := pullback.snd M'.genericι (pullback.snd φ q) with hjWdef
  set sqX := IsPullback.of_hasPullback M'.genericι (pullback.snd φ q) with hsqX
  -- `tZ` lands in the generic fibre of the base-changed monomial chart.
  have htZ : (tX ≫ pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) =
      (jW ≫ u) ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
          Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) := by
    calc (tX ≫ pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
        = tX ≫ (pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))) :=
            Category.assoc _ _ _
      _ = tX ≫ (M'.genericι ≫ M'.toBase) := by
            rw [← TauCeti.Model.genericι_toBase M']
      _ = (tX ≫ M'.genericι) ≫ M'.toBase := (Category.assoc _ _ _).symm
      _ = (jW ≫ pullback.snd φ q) ≫ M'.toBase := by rw [sqX.w]
      _ = jW ≫ (pullback.snd φ q ≫ M'.toBase) := Category.assoc _ _ _
      _ = jW ≫ (u ≫ pullback.snd
            (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
              Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
            (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)))) := by
            rw [← hu_snd]
      _ = (jW ≫ u) ≫ pullback.snd
            (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 2) R ⧸
              Ideal.span {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
            (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) :=
            (Category.assoc _ _ _).symm
  set tZ := pullback.lift
    (tX ≫ pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))))
    (jW ≫ u) htZ with htZdef
  -- The chart of the base-changed monomial model is at worst nodal over the Eisenstein base.
  have hZ : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      ((pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)))
          (pullback.snd (Spec.map (CommRingCat.ofHom
            (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span
              {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
            (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))))).fromNormalization ≫
        pullback.snd (Spec.map (CommRingCat.ofHom
          (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span
            {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
          (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)))) := by
    letI : Algebra ℚ E.localRing :=
      ((algebraMap R E.localRing).comp (algebraMap ℚ R)).toAlgebra
    exact monomial_normalization (R := R) (R' := E.localRing) (K' := E.extensionField)
      hπ hρ ha he hae hbe hρpow
  -- Paste the two etale chart squares and conclude.
  have hpaste : IsPullback
      (tX ≫ pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))) jW
      (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)))
      (pullback.snd φ q ≫ M'.toBase) :=
    IsPullback.paste_horiz sqX M'.isPullback_genericι.flip
  have sqZ : IsPullback tZ jW
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)))
        (pullback.snd (Spec.map (CommRingCat.ofHom
          (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span
            {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))))
          (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))))) u := by
    refine IsPullback.of_right (s := ?_) (p := pullback.lift_snd _ _ _)
      (t := IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hu_snd]
    exact hpaste
  exact atWorstNodal_pullback_fst_fromNormalization sqX sqZ hu_snd.symm hZ

/-- The normalization of the Eisenstein base change of a proper model, over the charts
covering the locus lying over the closed point, together with the generic fibre, is an
etale cover; on each chart nodality holds by the monomial calculation, and on the generic
fibre it holds by smoothness. Hence the normalization is at worst nodal of relative
dimension one. -/
theorem atWorstNodal_normalization_of_charts {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) {π : R} (hπ : Irreducible π)
    (E : TauCeti.FiniteDVRExtension R K) {ρ : E.localRing} {e : ℕ}
    (he : 0 < e) (hρpow : ρ ^ e = algebraMap R E.localRing π) (hρ : Irreducible ρ)
    (M' : TauCeti.Model E.localRing E.extensionField
        (pullback toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))))
        (pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))))
    (q : M'.total ⟶ M.total)
    (hq : IsPullback q M'.toBase M.toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))))
    {ι : Type u} (a b : ι → ℕ) (U : ι → Scheme.{u}) (φ : ∀ i, U i ⟶ M.total)
    (ψ : ∀ i, U i ⟶
      Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a i * (MvPolynomial.X 1) ^ b i - MvPolynomial.C π})))
    (ha : ∀ i, 0 < a i) (hφ : ∀ i, Etale (φ i)) (hψ : ∀ i, Etale (ψ i))
    (hcompat : ∀ i, φ i ≫ M.toBase = ψ i ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a i * (MvPolynomial.X 1) ^ b i - MvPolynomial.C π}))))
    (hcover : ∀ x : M.total, M.toBase x = IsLocalRing.closedPoint R →
      ∃ i, x ∈ Set.range (φ i))
    (hae : ∀ i, a i ∣ e) (hbe : ∀ i, b i = 0 ∨ b i ∣ e) :
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne M'.normalization.toBase := by
  classical
  haveI : IsLocalization.Away ρ E.extensionField :=
    Stacks.IsDiscreteValuationRing.isLocalization_away_of_isFractionRing
      E.localRing E.extensionField hρ
  haveI : Algebra.Etale E.localRing E.extensionField :=
    Algebra.Etale.of_isLocalizationAway ρ
  let N := M'.normalization
  let U' : Option ι → Scheme.{u} := fun j =>
    match j with
    | some i => pullback M'.genericι.fromNormalization (pullback.snd (φ i) q)
    | none => pullback toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))
  let e : ∀ j, U' j ⟶ N.total := fun j =>
    match j with
    | some i => pullback.fst M'.genericι.fromNormalization (pullback.snd (φ i) q)
    | none => N.genericι
  have hEtale : ∀ j, Etale (e j) := by
    intro j
    cases j with
    | some i =>
        show Etale (pullback.fst M'.genericι.fromNormalization (pullback.snd (φ i) q))
        infer_instance
    | none =>
        show Etale N.genericι
        haveI := TauCeti.Model.isOpenImmersion_genericι N
        infer_instance
  haveI : ∀ j, Etale (e j) := hEtale
  have hcov : ∀ y : N.total, ∃ j, y ∈ Set.range (e j) := by
    intro y
    by_cases hy : N.toBase y = IsLocalRing.closedPoint E.localRing
    · have hyclosed : M.toBase (q (M'.normalizationHom.hom y)) = IsLocalRing.closedPoint R := by
        have h1 : N.toBase y = M'.toBase (M'.normalizationHom.hom y) := by
          show M'.normalization.toBase y = M'.toBase (M'.normalizationHom.hom y)
          rw [TauCeti.Model.normalization_toBase M',
            TauCeti.Model.normalizationHom_hom, Scheme.Hom.comp_apply]
        have h2 := congrArg (fun s => s (M'.normalizationHom.hom y)) hq.w
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
        rw [h2, Spec.map_apply, ← h1, hy]
        show PrimeSpectrum.comap (algebraMap R E.localRing)
            (IsLocalRing.closedPoint E.localRing) = IsLocalRing.closedPoint R
        exact IsLocalRing.comap_closedPoint (algebraMap R E.localRing)
      obtain ⟨i, t, ht⟩ := hcover (q (M'.normalizationHom.hom y)) hyclosed
      obtain ⟨p, hp1, hp2⟩ :=
        AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback t (M'.normalizationHom.hom y) ht
      rw [TauCeti.Model.normalizationHom_hom] at hp2
      have htp : M'.genericι.fromNormalization y = pullback.snd (φ i) q p := hp2.symm
      obtain ⟨s, hs1, hs2⟩ :=
        AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y p htp
      exact ⟨some i, Set.mem_range.mpr ⟨s, hs1⟩⟩
    · have hy' : y ∈ Set.range N.genericι := by
        rw [TauCeti.Model.range_genericι_eq_setOf_base_ne_closedPoint]
        exact hy
      exact ⟨none, hy'⟩
  have hcase : ∀ j, TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (e j ≫ N.toBase) := by
    intro j
    cases j with
    | some i =>
        show TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
          (pullback.fst M'.genericι.fromNormalization (pullback.snd (φ i) q) ≫
            (M'.genericι.fromNormalization ≫ M'.toBase))
        exact atWorstNodal_normalization_chart M hπ E he hρpow hρ M' q hq (U i) (φ i) (ψ i)
          (ha i) (hφ i) (hψ i) (hcompat i) (hae i) (hbe i)
    | none =>
        have hSm : SmoothOfRelativeDimension 1 (pullback.snd toK
            (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))) := inferInstance
        have h1 : N.genericι ≫ N.toBase =
            pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) := by
          rw [TauCeti.Model.genericι_normalization M']
          show M'.genericι.toNormalization ≫
              (M'.genericι.fromNormalization ≫ M'.toBase) = _
          rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
            TauCeti.Model.genericι_toBase M']
        rw [h1]
        exact TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.comp_specAlgebraMap
          (TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.of_smooth
            (pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))))
  exact TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.of_etale_cover
    N.toBase e hcov hcase

end HodgeAtoms.Stack
