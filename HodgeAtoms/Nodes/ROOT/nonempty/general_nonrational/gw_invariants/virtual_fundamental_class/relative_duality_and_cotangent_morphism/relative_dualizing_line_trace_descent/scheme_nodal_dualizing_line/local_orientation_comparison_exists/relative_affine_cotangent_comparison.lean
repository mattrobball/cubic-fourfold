module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison.comparison_quasi_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison.common_finite_projective_roof

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.RelativeAffineCotangentComparison

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison"]
theorem relativeAffineCotangentComparison
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (hP : ∀ x : PrimeSpectrum B,
      ∃ g : P.Ring, algebraMap P.Ring B g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap P.Ring (Localization.Away g)) P.ker = Ideal.ofList rs)
    (hQ : ∀ x : PrimeSpectrum B',
      ∃ g : Q.Ring, algebraMap Q.Ring B' g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap Q.Ring (Localization.Away g)) Q.ker = Ideal.ofList rs)
    (φ : P.Hom Q) :
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
    let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
    let cφ : CP ⟶ CQ :=
        HomologicalComplex.mkHomFromDouble hR (by decide)
          (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
            (HomologicalComplex.doubleXIso₀ _ hR).inv)
          (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
            (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
          (by
            rw [HomologicalComplex.double_d _ hR (by decide)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc, ← Category.assoc]
            congr 1
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            induction x using TensorProduct.inductionOn with
            | tmul b y => simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
            | add x y hx hy => simp_all)
        (fun k hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    QuasiIso cφ ∧
    (∀ ψ : P.Hom Q,
      let cψ : CP ⟶ CQ :=
        HomologicalComplex.mkHomFromDouble hR (by decide)
          (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map ψ).liftBaseChange B') ≫
            (HomologicalComplex.doubleXIso₀ _ hR).inv)
          (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B') ≫
            (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
          (by
            rw [HomologicalComplex.double_d _ hR (by decide)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc, ← Category.assoc]
            congr 1
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            induction x using TensorProduct.inductionOn with
            | tmul b y => simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
            | add x y hx hy => simp_all)
        (fun k hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
      ∃ H : Homotopy cφ cψ,
        H.hom 0 (-1) =
          eqToHom (by simp [CP, HomologicalComplex.double]) ≫
            ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') ≫
            eqToHom (by simp [CQ, HomologicalComplex.double])) ∧
    ∀ x : PrimeSpectrum B',
      ∃ f : B', f ∉ x.asIdeal ∧
        let hS : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
        let Cₚ : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ :=
          HomologicalComplex.double
            (ModuleCat.ofHom ((P.cotangentComplex.baseChange B').baseChange
              (Localization.Away f))) hS
        let Cq : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ :=
          HomologicalComplex.double
            (ModuleCat.ofHom (Q.cotangentComplex.baseChange (Localization.Away f))) hS
        let cφloc : Cₚ ⟶ Cq :=
          HomologicalComplex.doubleMap hS (by decide)
            (ModuleCat.ofHom (((Algebra.Extension.Cotangent.map φ).liftBaseChange B').baseChange
              (Localization.Away f)))
            (ModuleCat.ofHom (((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B').baseChange
              (Localization.Away f)))
            (by
              refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
              induction x using TensorProduct.inductionOn with
              | tmul b y =>
                induction y using TensorProduct.inductionOn with
                | tmul b' z =>
                  simp [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
                    Algebra.Extension.CotangentSpace.map_cotangentComplex]
                | add y z hy hz =>
                  simp only [map_add, TensorProduct.tmul_add, hy, hz]
              | add x y hx hy => simp_all [map_add])
        ∃ (T : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ)
          (p : T ⟶ Cₚ) (q : T ⟶ Cq),
          (∀ i : ℤ, Module.Finite (Localization.Away f) (T.X i) ∧
            Module.Projective (Localization.Away f) (T.X i)) ∧
          (∀ i : ℤ, i ≠ -1 → i ≠ 0 → T.X i = ModuleCat.of (Localization.Away f) PUnit) ∧
          (∀ i : ℤ, Function.Surjective (p.f i).hom) ∧
          (∀ i : ℤ, Function.Surjective (q.f i).hom) ∧
          Nonempty (∀ i : ℤ, T.HasHomology i) ∧
          Nonempty (∀ i : ℤ, Cₚ.HasHomology i) ∧
          Nonempty (∀ i : ℤ, Cq.HasHomology i) ∧
          (∀ [hT : ∀ i : ℤ, T.HasHomology i] [hCₚ : ∀ i : ℤ, Cₚ.HasHomology i],
            QuasiIso p) ∧
      (∀ [hT : ∀ i : ℤ, T.HasHomology i] [hCq : ∀ i : ℤ, Cq.HasHomology i],
            QuasiIso q) ∧
          Nonempty (Homotopy (p ≫ cφloc) q) := by
  classical
  have awayRegularToAtPrime
      {A C : Type u} [CommRing A] [CommRing C]
      (f : A →+* C) (I : Ideal A)
      (hIle : ∀ x : PrimeSpectrum C, I ≤ x.asIdeal.comap f)
      (hcover : ∀ x : PrimeSpectrum C,
        ∃ g : A, f g ∉ x.asIdeal ∧
          ∃ rs : List (Localization.Away g),
            RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
            Ideal.map (algebraMap A (Localization.Away g)) I = Ideal.ofList rs) :
      ∀ x : PrimeSpectrum C,
        ∃ rs : List (Localization.AtPrime (x.asIdeal.comap f)),
          RingTheory.Sequence.IsRegular (Localization.AtPrime (x.asIdeal.comap f)) rs ∧
          Ideal.map (algebraMap A (Localization.AtPrime (x.asIdeal.comap f))) I =
            Ideal.ofList rs := by
    intro x
    obtain ⟨g, hg, rs, hrs, hI⟩ := hcover x
    let p : Ideal A := x.asIdeal.comap f
    have hp : p.IsPrime := by infer_instance
    have hgp : g ∉ p := by simpa [p] using hg
    have hgp' : g ∈ p.primeCompl := by simpa using hgp
    have hpow : Submonoid.powers g ≤ p.primeCompl := Submonoid.powers_le.2 hgp'
    have hdisj : Disjoint (Submonoid.powers g : Set A) (p : Set A) := by
      refine Set.disjoint_left.mpr ?_
      intro a haM haP
      have haNotP : a ∉ p := by
        have haPC : a ∈ p.primeCompl := hpow haM
        simpa using haPC
      exact haNotP haP
    let S := Localization.Away g
    let q : Ideal S := Ideal.map (algebraMap A S) p
    have hq : q.IsPrime := by
      dsimp [q, S]
      exact IsLocalization.isPrime_of_isPrime_disjoint
        (Submonoid.powers g) (Localization.Away g) p hp hdisj
    letI : q.IsPrime := hq
    have hqcomap : q.comap (algebraMap A S) = p := by
      dsimp [q, S]
      exact IsLocalization.under_map_of_isPrime_disjoint
        (Submonoid.powers g) (Localization.Away g) hp hdisj
    let T' := Localization.AtPrime q
    have hTprime : IsLocalization.AtPrime T' p := by
      simpa only [hqcomap] using
        (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
          (Submonoid.powers g) T' q)
    letI : IsLocalization.AtPrime T' p := hTprime
    let e : Localization.AtPrime p ≃ₐ[A] T' :=
      IsLocalization.algEquiv p.primeCompl _ _
    have hu : IsUnit (algebraMap A (Localization.AtPrime p) g) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (S := Localization.AtPrime p) p g).2 hgp'
    have hu' : IsUnit (algebraMap A T' g) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (S := T') p g).2 hgp'
    let fT : S →+* Localization.AtPrime p :=
      Localization.awayLift (algebraMap A (Localization.AtPrime p)) g hu
    let fT' : S →+* T' := Localization.awayLift (algebraMap A T') g hu'
    have hcomp : (e.toRingEquiv : Localization.AtPrime p →+* T').comp fT = fT' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      ext a
      simp [fT, fT', e, Localization.awayLift]
    have hseqle : Ideal.ofList rs ≤ q := by
      rw [← hI]
      exact Ideal.map_mono (hIle x)
    have hmem : ∀ r ∈ rs, r ∈ q := by
      intro r hr
      exact hseqle (Ideal.subset_span hr)
    have hweak : RingTheory.Sequence.IsWeaklyRegular S rs := hrs.toIsWeaklyRegular
    have hregular' : RingTheory.Sequence.IsRegular T' (rs.map (algebraMap S T')) :=
      RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalization_of_mem
        (S := T') (p := q) hweak hmem
    have htower : IsScalarTower A S T' := by infer_instance
    letI := htower
    have hfT' : fT' = algebraMap S T' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      ext a
      simp [fT', Localization.awayLift, ← IsScalarTower.algebraMap_apply A S T']
    have hmap : (e.toRingEquiv : Localization.AtPrime p →+* T').comp fT =
        algebraMap S T' := by
      rw [hcomp, hfT']
    have hregular : RingTheory.Sequence.IsRegular (Localization.AtPrime p) (rs.map fT) := by
      letI := RingHomInvPair.of_ringEquiv e.toRingEquiv
      letI := RingHomInvPair.symm (↑e.toRingEquiv : Localization.AtPrime p →+* T')
        (e.toRingEquiv.symm : T' →+* Localization.AtPrime p)
      apply (e.toRingEquiv.toSemilinearEquiv.isRegular_congr' (rs.map fT)).mpr
      have hseq : (rs.map fT).map
          (↑e.toRingEquiv : Localization.AtPrime p →+* T') =
          rs.map (algebraMap S T') := by
        rw [List.map_map]
        apply List.map_congr_left
        intro r hr
        exact DFunLike.congr_fun hmap r
      rw [hseq]
      exact hregular'
    have hcompA : fT.comp (algebraMap A S) = algebraMap A (Localization.AtPrime p) := by
      ext a
      simp [fT, Localization.awayLift]
    have hideal :
        Ideal.map (algebraMap A (Localization.AtPrime p)) I = Ideal.ofList (rs.map fT) := by
      rw [← Ideal.map_ofList fT rs, ← hI, Ideal.map_map, hcompA]
    exact ⟨rs.map fT, hregular, hideal⟩
  refine ⟨?_, ?_, ?_⟩
  · exact HodgeAtoms.RelativeAffineCotangentComparison.comparisonQuasiIsomorphism
      R B B' P Q
      (awayRegularToAtPrime (algebraMap P.Ring B) P.ker
        (fun x a ha => by
          change algebraMap P.Ring B a ∈ x.asIdeal
          have hz : algebraMap P.Ring B a = 0 := RingHom.mem_ker.mp ha
          rw [hz]
          exact x.asIdeal.zero_mem) hP)
      (awayRegularToAtPrime (algebraMap Q.Ring B') Q.ker
        (fun x a ha => by
          change algebraMap Q.Ring B' a ∈ x.asIdeal
          have hz : algebraMap Q.Ring B' a = 0 := RingHom.mem_ker.mp ha
          rw [hz]
          exact x.asIdeal.zero_mem) hQ) φ
  · intro ψ
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
    let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
    let cφ : CP ⟶ CQ :=
      HomologicalComplex.mkHomFromDouble hR (by decide)
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₀ _ hR).inv)
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
        (by
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          induction x using TensorProduct.inductionOn with
          | tmul b y => simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
          | add x y hx hy => simp_all)
        (fun k hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    let cψ : CP ⟶ CQ :=
      HomologicalComplex.mkHomFromDouble hR (by decide)
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map ψ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₀ _ hR).inv)
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
        (by
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          induction x using TensorProduct.inductionOn with
          | tmul b y => simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
          | add x y hx hy => simp_all)
        (fun k hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    let hsub : CP.X 0 ⟶ CQ.X (-1) :=
      (HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR (by decide)).hom ≫
        ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') ≫
        (HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom Q.cotangentComplex) hR).inv
    have hCotangentDiff :
        (Algebra.Extension.Cotangent.map φ).liftBaseChange B' -
          (Algebra.Extension.Cotangent.map ψ).liftBaseChange B' =
            ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B').comp
              (P.cotangentComplex.baseChange B') := by
      calc
        _ = (Algebra.Extension.Cotangent.map φ -
            Algebra.Extension.Cotangent.map ψ).liftBaseChange B' := by
          simp [LinearMap.liftBaseChange]
        _ = ((Algebra.Extension.Hom.sub φ ψ).comp P.cotangentComplex).liftBaseChange B' := by
          rw [Algebra.Extension.Cotangent.map_sub_map]
        _ = _ := LinearMap.liftBaseChange_comp B'
          (Algebra.Extension.Hom.sub φ ψ) P.cotangentComplex
    have hCotangentSpaceDiff :
        (Algebra.Extension.CotangentSpace.map φ).liftBaseChange B' -
          (Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B' =
            Q.cotangentComplex.comp ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') := by
      calc
        _ = (Algebra.Extension.CotangentSpace.map φ -
            Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B' := by
          ext x
          induction x using TensorProduct.inductionOn with
          | tmul b y => simp [LinearMap.liftBaseChange_tmul]
          | add x y hx hy => simp [hx, hy]
        _ = ((Q.cotangentComplex.restrictScalars B).comp
            (Algebra.Extension.Hom.sub φ ψ)).liftBaseChange B' := by
          rw [Algebra.Extension.CotangentSpace.map_sub_map]
        _ = _ := (LinearMap.comp_liftBaseChange B'
          (Algebra.Extension.Hom.sub φ ψ) Q.cotangentComplex).symm
    have hCotangentCatDiff :
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') -
          ModuleCat.ofHom ((Algebra.Extension.Cotangent.map ψ).liftBaseChange B') =
            ModuleCat.ofHom (P.cotangentComplex.baseChange B') ≫
              ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') := by
      apply ModuleCat.hom_ext
      simpa using hCotangentDiff
    have hCotangentSpaceCatDiff :
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') -
          ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map ψ).liftBaseChange B') =
            ModuleCat.ofHom ((Algebra.Extension.Hom.sub φ ψ).liftBaseChange B') ≫
              ModuleCat.ofHom Q.cotangentComplex := by
      apply ModuleCat.hom_ext
      simpa using hCotangentSpaceDiff
    let hom : ∀ i j, CP.X i ⟶ CQ.X j := fun i j => by
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = -1
        · subst j
          exact hsub
        · exact 0
      · exact 0
    have hhom : hom 0 (-1) = hsub := by simp [hom]
    have hprevzero : prevD (-1) hom = 0 := by simp [prevD, hom, ComplexShape.up']
    have hnextzero : dNext 0 hom = 0 := by
      rw [dNext_eq hom (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
      rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.zero_comp]
    refine ⟨⟨hom, ?_, ?_⟩, ?_⟩
    · intro i j hij
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = -1
        · subst j
          exact False.elim (hij hR)
        · simp [hom, hj]
      · simp [hom, hi]
    · intro i
      by_cases hi0 : i = 0
      · subst i
        rw [hnextzero]
        simp only [zero_add]
        rw [prevD_eq hom hR, hhom]
        rw [← sub_eq_iff_eq_add]
        simp only [cφ, cψ, HomologicalComplex.mkHomFromDouble_f₁]
        simp [CQ, ComplexShape.up', HomologicalComplex.double_d, hsub, Category.assoc,
          Iso.inv_hom_id_assoc]
        rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
        simp only [← Category.assoc]
        apply (cancel_mono ((HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom Q.cotangentComplex) hR (by decide)).inv)).2
        simp only [Category.assoc]
        apply (cancel_epi ((HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR (by decide)).hom)).2
        exact hCotangentSpaceCatDiff
      · by_cases him1 : i = -1
        · subst i
          rw [dNext_eq hom hR, hhom, hprevzero]
          simp only [zero_add, add_zero]
          rw [← sub_eq_iff_eq_add]
          simp only [cφ, cψ, HomologicalComplex.mkHomFromDouble_f₀]
          simp [CP, ComplexShape.up', HomologicalComplex.double_d, hsub, Category.assoc,
            Iso.inv_hom_id_assoc]
          rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
          simp only [← Category.assoc]
          apply (cancel_mono ((HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom Q.cotangentComplex) hR).inv)).2
          simp only [Category.assoc]
          apply (cancel_epi ((HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR).hom)).2
          exact hCotangentCatDiff
        · exact (HomologicalComplex.isZero_double_X
            (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR i him1 hi0).eq_of_src _ _
    · rfl
  · exact HodgeAtoms.CommonFiniteProjectiveRoof.commonFiniteProjectiveRoof
      R B B' P Q hP hQ φ

end HodgeAtoms.RelativeAffineCotangentComparison
