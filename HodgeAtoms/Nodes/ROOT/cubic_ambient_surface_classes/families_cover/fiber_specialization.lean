module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.incidence
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.universal_ideal
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.incidence.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import StacksFrontier.RingTheory.FinitePresentation.FiniteTypeDescent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Evaluating the coefficient variables at the coefficients of a tuple of forms gives the
scheme-theoretic common zero subscheme of those forms in the chosen fiber. -/
@[blueprint "projective_universal_generator_fiber"]
theorem universalGeneratorIncidence_fiber {R σ ι : Type} [CommRing R] [Finite σ]
    {B X : Scheme.{0}} (p : B ⟶ Spec (.of R)) (π : X ⟶ B)
    (a : X ⟶ Proj (homogeneousSubmodule σ R)) (ha : a ≫ Proj.projToSpec σ R = π ≫ p)
    (b : Spec (.of R) ⟶ B) (hb : b ≫ p = 𝟙 _) (d : ι → ℕ)
    (g : ∀ j, homogeneousSubmodule σ R (d j))
    (I : HomogeneousIdeal (homogeneousSubmodule σ R))
    (hI : Ideal.span (Set.range fun j => (g j).1) = I.toIdeal) :
    let A := MvPolynomial (Σ j, {m : σ →₀ ℕ // m.degree = d j}) R
    let c := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let q := pullback.fst p c
    let W := universalGeneratorIncidence p π a ha d
    let f := W.hom ≫ pullback.fst q π
    ∃ t : Spec (.of R) ⟶ pullback p c, t ≫ q = b ∧
      t ≫ pullback.snd p c =
        Spec.map (CommRingCat.ofHom (eval fun v => (g v.1).1.coeff v.2.1)) ∧
      ∃ (u : pullback f t ⟶ pullback π b) (v : pullback f t ⟶ Proj I.quotientGrading),
        u ≫ pullback.fst π b = pullback.fst f t ≫ W.hom ≫ pullback.snd q π ∧
        u ≫ pullback.snd π b = pullback.snd f t ∧
        IsPullback u v (pullback.fst π b ≫ a) (projectiveHomogeneousQuotientImmersion I) := by
  intro A c q W f
  let ε : A →+* R := eval fun v => (g v.1).1.coeff v.2.1
  let coefficientPoint := Spec.map (CommRingCat.ofHom ε)
  have hcoefficientPoint : coefficientPoint ≫ c = 𝟙 _ := by
    dsimp only [coefficientPoint, c]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    exact eval_C r
  let t := pullback.lift b coefficientPoint (hb.trans hcoefficientPoint.symm)
  have ht : t ≫ q = b := pullback.lift_fst _ _ _
  have hX : (pullback.fst f t ≫ W.hom ≫ pullback.snd q π) ≫ π =
      pullback.snd f t ≫ b := by
    calc
      _ = pullback.fst f t ≫ f ≫ q := by simp only [f, Category.assoc, pullback.condition]
      _ = (pullback.snd f t ≫ t) ≫ q := by rw [← Category.assoc, pullback.condition]
      _ = _ := by simp only [Category.assoc, ht]
  let u := pullback.lift _ _ hX
  have hcart : ∃ v : pullback f t ⟶ Proj I.quotientGrading,
      IsPullback u v (pullback.fst π b ≫ a) (projectiveHomogeneousQuotientImmersion I) := by
    have hspecialized : (universalGeneratorIdeal (σ := σ) R d).toIdeal.map (map ε) = I.toIdeal :=
      (universalGeneratorIdeal_map_eval d g).trans hI
    let J := universalGeneratorIdeal (σ := σ) R d
    letI : Algebra A R := ε.toAlgebra
    let mkJg : homogeneousSubmodule σ A →+*ᵍ J.quotientGrading :=
      { toRingHom := Ideal.Quotient.mk J.toIdeal
        map_mem := fun hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx }
    let mkIg : homogeneousSubmodule σ R →+*ᵍ I.quotientGrading :=
      { toRingHom := Ideal.Quotient.mk I.toIdeal
        map_mem := fun hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx }
    have hiJ : projectiveHomogeneousQuotientImmersion J = Proj.map mkJg
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective) :=
      projectiveHomogeneousQuotientImmersion_eq_map J
    have hiI : projectiveHomogeneousQuotientImmersion I = Proj.map mkIg
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective) :=
      projectiveHomogeneousQuotientImmersion_eq_map I
    have hprojToSpec : ∀ S : Type, ∀ [CommRing S],
        Proj.projToSpec σ S = Proj.toSpecCoeff (homogeneousSubmodule σ S) := by
      intro S _
      rw [Proj.toSpecCoeff_def]
      unfold Proj.projToSpec
      rfl
    have h0J : ∀ r : A, mkJg.gradedZeroRingHom
          (algebraMap A (homogeneousSubmodule σ A 0) r) =
        algebraMap A (J.quotientGrading 0) r := by
      intro r
      apply Subtype.ext
      rw [GradedRingHom.gradedZeroRingHom_apply_coe]
      rfl
    have h0I : ∀ r : R, mkIg.gradedZeroRingHom
          (algebraMap R (homogeneousSubmodule σ R 0) r) =
        algebraMap R (I.quotientGrading 0) r := by
      intro r
      apply Subtype.ext
      rw [GradedRingHom.gradedZeroRingHom_apply_coe]
      rfl
    have hiJ_over : projectiveHomogeneousQuotientImmersion J ≫ Proj.projToSpec σ A =
        Proj.toSpecCoeff J.quotientGrading := by
      rw [hiJ, hprojToSpec A]
      exact Proj.map_toSpecCoeff _ _ _ h0J
    have hiI_over : projectiveHomogeneousQuotientImmersion I ≫ Proj.projToSpec σ R =
        Proj.toSpecCoeff I.quotientGrading := by
      rw [hiI, hprojToSpec R]
      exact Proj.map_toSpecCoeff _ _ _ h0I
    have hQSgen : ∀ I' : HomogeneousIdeal (homogeneousSubmodule σ R),
        J.toIdeal.map (map ε) = I'.toIdeal →
        ∃ (φ : J.quotientGrading →+*ᵍ I'.quotientGrading)
          (ψ : Proj I'.quotientGrading ⟶ Proj J.quotientGrading),
          (∀ x : MvPolynomial σ A, φ (Ideal.Quotient.mk J.toIdeal x) =
            Ideal.Quotient.mk I'.toIdeal (map ε x)) ∧
          (∃ h : HomogeneousIdeal.irrelevant I'.quotientGrading ≤
            (HomogeneousIdeal.irrelevant J.quotientGrading).map φ, ψ = Proj.map φ h) ∧
          IsPullback ψ (Proj.toSpecCoeff I'.quotientGrading)
            (Proj.toSpecCoeff J.quotientGrading)
            (Spec.map (CommRingCat.ofHom ε)) := by
      intro I' hI'
      obtain ⟨I₀, hI₀⟩ := I'
      have hI'' : J.toIdeal.map (map ε) = I₀ := hI'
      subst hI''
      letI : Algebra (MvPolynomial σ A) (MvPolynomial σ R) :=
        MvPolynomial.algebraMvPolynomial
      letI := Stacks.isScalarTower_quotient_mvPolynomial A R J.toIdeal
      let IK : HomogeneousIdeal (homogeneousSubmodule σ R) :=
        ⟨J.toIdeal.map (map ε), hI₀⟩
      letI : GradedAlgebra IK.quotientGrading :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ R)
          IK.toIdeal IK.isHomogeneous
      let φ : J.quotientGrading →+*ᵍ IK.quotientGrading :=
        { toRingHom := Ideal.Quotient.lift J.toIdeal
            ((Ideal.Quotient.mk _).comp (map ε))
            (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
          map_mem := by
            intro n y hy
            obtain ⟨z, hz, rfl⟩ :=
              (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
            rw [Ideal.Quotient.lift_mk]
            exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
              ((mem_homogeneousSubmodule _ _).mpr
                (((mem_homogeneousSubmodule _ _).mp hz).map ε)) }
      have hφmk : ∀ x : MvPolynomial σ A, φ (Ideal.Quotient.mk J.toIdeal x) =
          Ideal.Quotient.mk (J.toIdeal.map (map ε)) (map ε x) := fun x =>
        Ideal.Quotient.lift_mk _ _ _
      have halg : algebraMap (MvPolynomial σ A) (MvPolynomial σ R) = map ε := rfl
      have hφR' : ∀ r : A, φ (algebraMap A (MvPolynomial σ A ⧸ J.toIdeal) r) =
          algebraMap A (MvPolynomial σ R ⧸ J.toIdeal.map (map ε)) r := by
        intro r
        show φ (Ideal.Quotient.mk J.toIdeal (MvPolynomial.C r)) =
          algebraMap A (MvPolynomial σ R ⧸ J.toIdeal.map (map ε)) r
        rw [hφmk, MvPolynomial.map_C, IsScalarTower.algebraMap_apply A R _]
        rfl
      let φAlg : MvPolynomial σ A ⧸ J.toIdeal →ₐ[A]
          MvPolynomial σ R ⧸ J.toIdeal.map (map ε) :=
        { toRingHom := φ.toRingHom
          commutes' := hφR'
          map_smul' := fun r x => by
            rw [Algebra.smul_def, Algebra.smul_def]
            exact (map_mul φ.toRingHom _ _).trans
              (congrArg (· * φ.toRingHom x) (hφR' r)) }
      have hf : IsBaseChange R φAlg.toLinearMap := by
        have hout := (Stacks.Algebra.isPushout_quotient_mvPolynomial A R J.toIdeal).out
        have hlin : φAlg.toLinearMap =
            (IsScalarTower.toAlgHom A (MvPolynomial σ A ⧸ J.toIdeal)
              (MvPolynomial σ R ⧸ J.toIdeal.map
                (algebraMap (MvPolynomial σ A) (MvPolynomial σ R)))).toLinearMap := by
          ext x
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          show φ (Ideal.Quotient.mk J.toIdeal y) = _
          rw [hφmk]
          rfl
        rw [hlin]
        exact hout
      have hQS' := Proj.isPullback_map_of_isBaseChange J.quotientGrading φ hφR' hf
      refine ⟨φ, Proj.map φ
        (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ φ hφR' hf),
        hφmk, ⟨_, rfl⟩, ?_⟩
      exact hQS'
    obtain ⟨φ, ψ, hφmk, ⟨hψproof, hψ⟩, hQS⟩ := hQSgen I hspecialized
    have hprojMapAR : Proj.projMap σ A R = Proj.map (Proj.gradedMap A R)
        (Proj.irrelevant_le_map_gradedMap σ A R) := rfl
    have hprojMapRA : Proj.projMap σ R A = Proj.map (Proj.gradedMap R A)
        (Proj.irrelevant_le_map_gradedMap σ R A) := rfl
    have hcomm2 : ψ ≫ projectiveHomogeneousQuotientImmersion J =
        projectiveHomogeneousQuotientImmersion I ≫ Proj.projMap σ A R := by
      rw [hψ, hiJ, hiI, hprojMapAR, ← Proj.map_comp, ← Proj.map_comp]
      apply Proj.map_congr
      apply GradedRingHom.ext
      intro x
      show φ (Ideal.Quotient.mk J.toIdeal x) =
        Ideal.Quotient.mk I.toIdeal (map (algebraMap A R) x)
      rw [hφmk]
      rfl
    have hρ_id : Proj.projMap σ A R ≫ Proj.projMap σ R A =
        𝟙 (Proj (homogeneousSubmodule σ R)) := by
      rw [hprojMapAR, hprojMapRA, ← Proj.map_comp]
      have hid : (Proj.gradedMap A R).comp (Proj.gradedMap R A) =
          GradedRingHom.id (homogeneousSubmodule σ R) := by
        apply GradedRingHom.ext
        intro x
        simp only [GradedRingHom.comp_apply, Proj.gradedMap_apply]
        rw [MvPolynomial.map_map]
        have hcomp : (algebraMap A R).comp (algebraMap R A) = RingHom.id R := by
          ext r
          exact eval_C r
        rw [hcomp]
        exact MvPolynomial.map_id x
      exact (Proj.map_congr hid _ _).trans Proj.map_id
    have hiI_eq : ψ ≫ projectiveHomogeneousQuotientImmersion J ≫ Proj.projMap σ R A =
        projectiveHomogeneousQuotientImmersion I := by
      rw [← Category.assoc, hcomm2]
      simp only [Category.assoc, hρ_id, Category.comp_id]
    let Yfst : pullback q π ⟶ pullback p c := pullback.fst q π
    let Ysnd : pullback q π ⟶ X := pullback.snd q π
    have hspec := universalGeneratorIncidence_spec p π a ha d
    obtain ⟨a', wJ, hSW, ha'1, ha'2⟩ := hspec
    have ha'1' : a' ≫ Proj.projToSpec σ A = Yfst ≫ pullback.snd p c := ha'1
    have ha'2' : a' ≫ Proj.projMap σ R A = Ysnd ≫ a := ha'2
    have hSW' : IsPullback W.hom wJ a' (projectiveHomogeneousQuotientImmersion J) := hSW
    let vJ : pullback f t ⟶ Proj J.quotientGrading := pullback.fst f t ≫ wJ
    let k : pullback π b ⟶ pullback q π :=
      pullback.lift (pullback.snd π b ≫ t) (pullback.fst π b) (by
        rw [Category.assoc, ht]
        exact (pullback.condition (f := π) (g := b)).symm)
    have hk_l : k ≫ Yfst = pullback.snd π b ≫ t := pullback.lift_fst _ _ _
    have hk_x : k ≫ Ysnd = pullback.fst π b := pullback.lift_snd _ _ _
    have hu_snd : u ≫ pullback.snd π b = pullback.snd f t := pullback.lift_snd _ _ _
    have hu_fst : u ≫ pullback.fst π b = pullback.fst f t ≫ W.hom ≫ Ysnd :=
      pullback.lift_fst _ _ _
    have ht_e : t ≫ pullback.snd p c = Spec.map (CommRingCat.ofHom ε) :=
      pullback.lift_snd _ _ _
    have hY : u ≫ k = pullback.fst f t ≫ W.hom := by
      apply pullback.hom_ext
      · calc u ≫ k ≫ Yfst = u ≫ (pullback.snd π b ≫ t) := by
              rw [hk_l]
          _ = pullback.snd f t ≫ t := by
              rw [← Category.assoc, hu_snd]
          _ = pullback.fst f t ≫ W.hom ≫ Yfst := (pullback.condition (f := f) (g := t)).symm
      · calc u ≫ k ≫ Ysnd = u ≫ pullback.fst π b := by
              rw [hk_x]
          _ = pullback.fst f t ≫ W.hom ≫ Ysnd := hu_fst
    have hθ : IsPullback u (pullback.fst f t) k W.hom := by
      let Lθ : ∀ s : PullbackCone k W.hom, s.pt ⟶ pullback f t :=
        fun s => pullback.lift s.snd (s.fst ≫ pullback.snd π b) (by
          calc s.snd ≫ f = s.snd ≫ W.hom ≫ Yfst := rfl
            _ = s.fst ≫ k ≫ Yfst := by
                rw [← Category.assoc s.snd W.hom Yfst, ← s.condition, Category.assoc]
            _ = s.fst ≫ (pullback.snd π b ≫ t) := by rw [hk_l]
            _ = (s.fst ≫ pullback.snd π b) ≫ t := (Category.assoc _ _ _).symm)
      have hLθ1 : ∀ s : PullbackCone k W.hom, Lθ s ≫ pullback.fst f t = s.snd :=
        fun s => pullback.lift_fst _ _ _
      have hLθ2 : ∀ s : PullbackCone k W.hom,
          Lθ s ≫ pullback.snd f t = s.fst ≫ pullback.snd π b :=
        fun s => pullback.lift_snd _ _ _
      refine ⟨⟨hY⟩, ⟨PullbackCone.IsLimit.mk hY Lθ ?_ (fun s => hLθ1 s) ?_⟩⟩
      · intro s
        apply pullback.hom_ext
        · calc (Lθ s ≫ u) ≫ pullback.fst π b
              = Lθ s ≫ pullback.fst f t ≫ W.hom ≫ Ysnd := by
                rw [Category.assoc, hu_fst]
            _ = s.snd ≫ W.hom ≫ Ysnd := by
                rw [← Category.assoc, hLθ1]
            _ = s.fst ≫ k ≫ Ysnd := by
                rw [← Category.assoc s.snd W.hom Ysnd, ← s.condition, Category.assoc]
            _ = s.fst ≫ pullback.fst π b := by rw [hk_x]
        · rw [Category.assoc, hu_snd, hLθ2]
      · intro s m hm1 hm2
        apply pullback.hom_ext
        · rw [hm2, hLθ1]
        · calc m ≫ pullback.snd f t = m ≫ u ≫ pullback.snd π b := congrArg (fun z => m ≫ z) hu_snd.symm
            _ = s.fst ≫ pullback.snd π b := by
                rw [← Category.assoc, hm1]
            _ = Lθ s ≫ pullback.snd f t := (hLθ2 s).symm
    have hδ : IsPullback u vJ (k ≫ a') (projectiveHomogeneousQuotientImmersion J) := by
      have h := hθ.flip.paste_horiz hSW'.flip
      exact h.flip
    have ha_b_over : (pullback.fst π b ≫ a) ≫ Proj.projToSpec σ R =
        pullback.snd π b := by
      calc (pullback.fst π b ≫ a) ≫ Proj.projToSpec σ R
          = pullback.fst π b ≫ π ≫ p := by rw [Category.assoc, ha]
        _ = pullback.snd π b ≫ b ≫ p := by
            rw [← Category.assoc, pullback.condition, Category.assoc]
        _ = pullback.snd π b := by rw [hb, Category.comp_id]
    have hPS_AR : IsPullback (Proj.projMap σ A R) (Proj.projToSpec σ R)
        (Proj.projToSpec σ A) (Spec.map (CommRingCat.ofHom ε)) :=
      (Proj.isPullback_projMap σ A R).flip
    have ha_bA : k ≫ a' = (pullback.fst π b ≫ a) ≫ Proj.projMap σ A R := by
      apply (Proj.isPullback_projMap σ R A).hom_ext
      · calc (k ≫ a') ≫ Proj.projToSpec σ A
            = pullback.snd π b ≫ t ≫ pullback.snd p c := by
              rw [Category.assoc, ha'1', ← Category.assoc, hk_l, Category.assoc]
          _ = pullback.snd π b ≫ Spec.map (CommRingCat.ofHom ε) := by
              rw [ht_e]
          _ = ((pullback.fst π b ≫ a) ≫ Proj.projMap σ A R) ≫ Proj.projToSpec σ A := by
              rw [Category.assoc, hPS_AR.w, ← Category.assoc, ha_b_over]
      · calc (k ≫ a') ≫ Proj.projMap σ R A = pullback.fst π b ≫ a := by
              rw [Category.assoc, ha'2', ← Category.assoc, hk_x]
          _ = ((pullback.fst π b ≫ a) ≫ Proj.projMap σ A R) ≫ Proj.projMap σ R A := by
              rw [Category.assoc, hρ_id, Category.comp_id]
    rw [ha_bA] at hδ
    have hwJspec : wJ ≫ Proj.toSpecCoeff J.quotientGrading =
        (W.hom ≫ Yfst) ≫ pullback.snd p c := by
      calc wJ ≫ Proj.toSpecCoeff J.quotientGrading
          = (wJ ≫ projectiveHomogeneousQuotientImmersion J) ≫ Proj.projToSpec σ A := by
            rw [← hiJ_over, Category.assoc]
        _ = (W.hom ≫ a') ≫ Proj.projToSpec σ A := by
            rw [← hSW'.w]
        _ = W.hom ≫ (a' ≫ Proj.projToSpec σ A) := Category.assoc _ _ _
        _ = W.hom ≫ (Yfst ≫ pullback.snd p c) := by rw [ha'1']
        _ = (W.hom ≫ Yfst) ≫ pullback.snd p c := (Category.assoc _ _ _).symm
    have hvJspec : vJ ≫ Proj.toSpecCoeff J.quotientGrading =
        pullback.snd f t ≫ Spec.map (CommRingCat.ofHom ε) := by
      calc vJ ≫ Proj.toSpecCoeff J.quotientGrading
          = pullback.fst f t ≫ (wJ ≫ Proj.toSpecCoeff J.quotientGrading) :=
            Category.assoc _ _ _
        _ = pullback.fst f t ≫ ((W.hom ≫ Yfst) ≫ pullback.snd p c) := by rw [hwJspec]
        _ = pullback.snd f t ≫ Spec.map (CommRingCat.ofHom ε) := by
            rw [← Category.assoc, pullback.condition, Category.assoc, ht_e]
    let v : pullback f t ⟶ Proj I.quotientGrading :=
      hQS.lift vJ (pullback.snd f t) hvJspec
    have hvψ : v ≫ ψ = vJ := hQS.lift_fst _ _ _
    have hv_snd : v ≫ Proj.toSpecCoeff I.quotientGrading = pullback.snd f t :=
      hQS.lift_snd _ _ _
    have hv_iI : v ≫ projectiveHomogeneousQuotientImmersion I =
        u ≫ (pullback.fst π b ≫ a) := by
      calc v ≫ projectiveHomogeneousQuotientImmersion I
          = vJ ≫ projectiveHomogeneousQuotientImmersion J ≫ Proj.projMap σ R A := by
            simp only [← hiI_eq, ← Category.assoc, hvψ]
        _ = u ≫ ((pullback.fst π b ≫ a) ≫ Proj.projMap σ A R) ≫ Proj.projMap σ R A := by
            simp only [← Category.assoc, ← hδ.w]
        _ = u ≫ (pullback.fst π b ≫ a) := by
            simp only [Category.assoc, hρ_id, Category.comp_id]
    have hτ : IsPullback u v (pullback.fst π b ≫ a)
        (projectiveHomogeneousQuotientImmersion I) := by
      let Lτ : ∀ s : PullbackCone (pullback.fst π b ≫ a)
          (projectiveHomogeneousQuotientImmersion I), s.pt ⟶ pullback f t :=
        fun s => hδ.lift s.fst (s.snd ≫ ψ) (by
          calc s.fst ≫ ((pullback.fst π b ≫ a) ≫ Proj.projMap σ A R)
              = (s.snd ≫ projectiveHomogeneousQuotientImmersion I) ≫
                  Proj.projMap σ A R := by
                rw [← Category.assoc, s.condition]
            _ = s.snd ≫ ψ ≫ projectiveHomogeneousQuotientImmersion J := by
                simp only [Category.assoc, hcomm2]
            _ = (s.snd ≫ ψ) ≫ projectiveHomogeneousQuotientImmersion J :=
                (Category.assoc _ _ _).symm)
      have hLτ1 : ∀ s : PullbackCone (pullback.fst π b ≫ a)
          (projectiveHomogeneousQuotientImmersion I), Lτ s ≫ u = s.fst :=
        fun s => hδ.lift_fst _ _ _
      have hLτ2 : ∀ s : PullbackCone (pullback.fst π b ≫ a)
          (projectiveHomogeneousQuotientImmersion I),
          Lτ s ≫ vJ = s.snd ≫ ψ := fun s => hδ.lift_snd _ _ _
      refine ⟨⟨hv_iI.symm⟩, ⟨PullbackCone.IsLimit.mk hv_iI.symm Lτ
        (fun s => hLτ1 s) ?_ ?_⟩⟩
      · intro s
        apply hQS.hom_ext
        · calc (Lτ s ≫ v) ≫ ψ = Lτ s ≫ vJ := by
                rw [Category.assoc, hvψ]
            _ = s.snd ≫ ψ := hLτ2 s
        · calc (Lτ s ≫ v) ≫ Proj.toSpecCoeff I.quotientGrading
              = s.fst ≫ pullback.snd π b := by
                rw [Category.assoc, hv_snd, ← hu_snd, ← Category.assoc, hLτ1]
            _ = s.snd ≫ Proj.toSpecCoeff I.quotientGrading := by
                rw [← hiI_over, ← Category.assoc, ← s.condition, Category.assoc, ha_b_over]
      · intro s m hm1 hm2
        apply hδ.hom_ext
        · rw [hm1, hLτ1]
        · calc m ≫ vJ = m ≫ v ≫ ψ := congrArg (fun z => m ≫ z) hvψ.symm
            _ = s.snd ≫ ψ := by rw [← Category.assoc, hm2]
            _ = Lτ s ≫ vJ := (hLτ2 s).symm
    exact ⟨v, hτ⟩
  obtain ⟨v, hv⟩ := hcart
  exact ⟨t, ht, pullback.lift_snd _ _ _, u, v,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, hv⟩

end HodgeAtoms
