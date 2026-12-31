module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.binary_homogeneous_aeval_one_X_eq_zero_iff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.GradedAlgebra.Quotient

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- From the vanishing of the four binary cubic coefficients of `F(x + T y)` on an affine
normalized patch (`x i = 1`, `d = y j - x j * y i` a unit), the normalized basis vectors
`b = d⁻¹ (y - y i • x)` and `a = x - x j • b` satisfy the normalization and span equations
and both chart evaluations `F(a + X b)` and `F(b + X a)` vanish in `Polynomial A`. -/
theorem incidence_coeff_vanish_imp_ab_vanish
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (x y : Fin 6 → A) (i j : Fin 6) (hxi : x i = 1)
    (d : Aˣ) (hd : (d : A) = y j - x j * y i)
    (hcoeff : ∀ k : Fin 4,
      MvPolynomial.aeval (Sum.elim x y)
        ((MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
          (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
            Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F).coeff k) = 0) :
    let b : Fin 6 → A := fun k => ((d⁻¹ : Aˣ) : A) * (y k - y i * x k)
    let a : Fin 6 → A := fun k => x k - x j * b k
    (a i = 1 ∧ a j = 0 ∧ b i = 0 ∧ b j = 1) ∧
    (∀ k, x k = a k + x j * b k ∧ y k = y i * a k + y j * b k) ∧
    MvPolynomial.aeval (fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)) F = 0 ∧
    MvPolynomial.aeval (fun k => Polynomial.C (b k) + Polynomial.X * Polynomial.C (a k)) F = 0 := by
  intro b a
  have hdb : ∀ k, (d : A) * b k = y k - y i * x k := by
    intro k
    dsimp only [b]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hbi : b i = 0 := by
    dsimp only [b]
    rw [hxi, mul_one, sub_self, mul_zero]
  have hbj : b j = 1 := by
    dsimp only [b]
    rw [show y j - y i * x j = (d : A) by rw [hd]; ring]
    exact Units.inv_mul d
  have hai : a i = 1 := by
    dsimp only [a]
    rw [hxi, hbi, mul_zero, sub_zero]
  have haj : a j = 0 := by
    dsimp only [a]
    rw [hbj, mul_one, sub_self]
  have hxy : ∀ k, x k = a k + x j * b k ∧ y k = y i * a k + y j * b k := by
    intro k
    constructor
    · dsimp only [a]; ring
    · have h1 : y i * a k + y j * b k = y i * x k + (d : A) * b k := by
        dsimp only [a]; rw [hd]; ring
      rw [h1, hdb k]
      ring
  have ha_formula : ∀ k, a k = ((d⁻¹ : Aˣ) : A) * (y j * x k - x j * y k) := by
    intro k
    have hmul : (d : A) * a k = y j * x k - x j * y k := by
      have h1 : (d : A) * a k = (d : A) * x k - x j * ((d : A) * b k) := by
        dsimp only [a]; ring
      rw [h1, hdb k, hd]
      ring
    calc
      a k = (((d⁻¹ : Aˣ) : A) * (d : A)) * a k := by rw [Units.inv_mul, one_mul]
      _ = ((d⁻¹ : Aˣ) : A) * ((d : A) * a k) := by rw [mul_assoc]
      _ = ((d⁻¹ : Aˣ) : A) * (y j * x k - x j * y k) := by rw [hmul]
  have hFhom : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  let H : MvPolynomial (Fin 2) A :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap ℂ A))
      (fun r => MvPolynomial.C (x r) * MvPolynomial.X 0 + MvPolynomial.C (y r) * MvPolynomial.X 1) F
  have hH_hom : H.IsHomogeneous 3 := by
    have h1 : H.IsHomogeneous (1 * 3) :=
      hFhom.eval₂ _ _ (fun r => MvPolynomial.isHomogeneous_C _ _) (fun r =>
        (MvPolynomial.isHomogeneous_C_mul_X (x r) 0).add
          (MvPolynomial.isHomogeneous_C_mul_X (y r) 1))
    simpa only [one_mul] using h1
  let P : Polynomial A :=
    MvPolynomial.aeval (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) F
  have hHP : MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X] H = P := by
    dsimp only [H, P]
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    change (MvPolynomial.eval₂Hom (algebraMap A (Polynomial A))
      ![(1 : Polynomial A), Polynomial.X]) (MvPolynomial.eval₂ _ _ F) = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c
      simp [Polynomial.algebraMap_eq]
    · ext r
      simp [Polynomial.algebraMap_eq]
  have hP_zero : P = 0 := by
    let U : Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :=
      MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F
    have hmapU : Polynomial.map (MvPolynomial.aeval (Sum.elim x y)).toRingHom U = P := by
      dsimp only [U, P]
      change Polynomial.mapRingHom (MvPolynomial.aeval (Sum.elim x y)).toRingHom
        (MvPolynomial.eval₂ _ _ F) = MvPolynomial.aeval _ F
      rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
      congr 1
      · ext c
        simp
      · ext r
        simp
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 4
    · rw [← hmapU, Polynomial.coeff_map]
      exact hcoeff ⟨n, hn⟩
    · rw [← hHP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun e he => ?_
      have he3 : Finsupp.weight 1 e = 3 := hH_hom (MvPolynomial.mem_support_iff.mp he)
      have he01 : e 0 + e 1 = 3 := by
        rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at he3
        simpa using he3
      have hprod : ∏ s ∈ e.support, (![(1 : Polynomial A), Polynomial.X] s) ^ e s =
          Polynomial.X ^ e 1 := by
        rw [Finset.prod_subset (Finset.subset_univ e.support) (fun s _ hs => by
          rw [Finsupp.notMem_support_iff.mp hs, pow_zero])]
        rw [Fin.prod_univ_two]
        simp
      rw [hprod, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
      have hne : n ≠ e 1 := by omega
      simp [hne]
  have hH_zero : H = 0 :=
    (binaryHomogeneous_aeval_one_X_eq_zero_iff hH_hom).mp (hHP.trans hP_zero)
  have hsub : ∀ (S T : Polynomial A),
      MvPolynomial.aeval (fun r => Polynomial.C (x r) * S + Polynomial.C (y r) * T) F = 0 := by
    intro S T
    have h0 : MvPolynomial.aeval ![S, T] H = 0 := by rw [hH_zero, map_zero]
    rw [← h0]
    dsimp only [H]
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    change _ = (MvPolynomial.eval₂Hom (algebraMap A (Polynomial A)) ![S, T])
      (MvPolynomial.eval₂ _ _ F)
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c
      simp [Polynomial.algebraMap_eq]
    · ext r
      simp [Polynomial.algebraMap_eq]
  have hF0 :
      MvPolynomial.aeval (fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)) F = 0 := by
    let S : Polynomial A :=
      Polynomial.C (((d⁻¹ : Aˣ) : A) * y j) - Polynomial.C (((d⁻¹ : Aˣ) : A) * y i) * Polynomial.X
    let T : Polynomial A :=
      -Polynomial.C (((d⁻¹ : Aˣ) : A) * x j) + Polynomial.C ((d⁻¹ : Aˣ) : A) * Polynomial.X
    have heq : (fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)) =
        (fun r => Polynomial.C (x r) * S + Polynomial.C (y r) * T) := by
      funext k
      rw [ha_formula k]
      dsimp only [b, S, T]
      simp only [map_mul, map_sub]
      ring
    rw [heq]
    exact hsub S T
  have hF1 :
      MvPolynomial.aeval (fun k => Polynomial.C (b k) + Polynomial.X * Polynomial.C (a k)) F = 0 := by
    let S : Polynomial A :=
      -Polynomial.C (((d⁻¹ : Aˣ) : A) * y i) + Polynomial.C (((d⁻¹ : Aˣ) : A) * y j) * Polynomial.X
    let T : Polynomial A :=
      Polynomial.C ((d⁻¹ : Aˣ) : A) - Polynomial.C (((d⁻¹ : Aˣ) : A) * x j) * Polynomial.X
    have heq : (fun k => Polynomial.C (b k) + Polynomial.X * Polynomial.C (a k)) =
        (fun r => Polynomial.C (x r) * S + Polynomial.C (y r) * T) := by
      funext k
      rw [ha_formula k]
      dsimp only [b, S, T]
      simp only [map_mul, map_sub]
      ring
    rw [heq]
    exact hsub S T
  exact ⟨⟨hai, haj, hbi, hbj⟩, hxy, hF0, hF1⟩

/-- The standard projective comparison isomorphism in dimension 5 agrees with
`projectiveSpaceProjIso (Fin 6) ℂ`. -/
theorem standardProjectiveComparison_eq_projectiveSpaceProjIso :
    (standardProjectiveComparison 5).hom = (projectiveSpaceProjIso (Fin 6) ℂ).hom := by
  apply pullback.hom_ext
  · change (standardProjectiveComparison 5).hom ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      (projectiveSpaceProjIso (Fin 6) ℂ).hom ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    rw [projectiveSpaceProjIso_hom_toBase]
    exact IsPullback.isoPullback_hom_fst _
  · have h1 : (standardProjectiveComparison 5).hom ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)))) =
        @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra :=
      IsPullback.isoPullback_hom_snd _
    exact h1.trans (projectiveSpaceProjIso_hom_snd (Fin 6) ℂ).symm

/-- A projective coordinate point over a `ℂ`-algebra `B` with a coordinate equal to `1` on which
`F` vanishes factors through the cubic hypersurface of `F`. -/
theorem projectiveCoordinatePoint_factors_cubic
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (z : Fin 6 → B) (hz : Ideal.span (Set.range z) = ⊤)
    (s : Fin 6) (hzs : z s = 1) (hFz : MvPolynomial.aeval z F = 0) :
    ∃ f : Spec (CommRingCat.of B) ⟶
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      f ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom =
        projectiveCoordinatePoint (R := ℂ) z hz := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
    Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
  let q : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}) :=
    Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  let : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  have hXs : (MvPolynomial.X s : MvPolynomial (Fin 6) ℂ) ∈ 𝒜 1 := Proj.X_mem_one ℂ s
  have hqXs : q (MvPolynomial.X s) ∈ ℬ 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hXs
  let ζ : (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}) →+* B :=
    Ideal.Quotient.lift (Ideal.span {F}) (MvPolynomial.aeval z).toRingHom (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      simp [hFz])
  have hζq : ∀ m : MvPolynomial (Fin 6) ℂ, ζ (q m) = MvPolynomial.aeval z m := fun m => rfl
  have hunit : IsUnit (ζ (q (MvPolynomial.X s))) := by
    rw [hζq, MvPolynomial.aeval_X, hzs]
    exact isUnit_one
  have hunit_eq : hunit.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec, hζq, MvPolynomial.aeval_X, hzs, Units.val_one]
  let ψ : Away ℬ (q (MvPolynomial.X s)) →+* B := Away.lift ℬ ζ hunit
  let f : Spec (CommRingCat.of B) ⟶
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left :=
    Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos
  refine ⟨f, ?_⟩
  rw [standardProjectiveComparison_eq_projectiveSpaceProjIso, ← Category.assoc,
    ← Iso.eq_comp_inv, projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv z hz]
  obtain ⟨e, happ⟩ := cubicHypersurfaceInclusion_awayToSection_appLE F hF hhom
    (MvPolynomial.X s) one_pos hXs
  let inc : Proj ℬ ⟶ Proj 𝒜 := cubicHypersurfaceInclusion F hF hhom
  let U : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X s)
  let V : (Proj ℬ).Opens := Proj.basicOpen ℬ (q (MvPolynomial.X s))
  have he : V ≤ inc ⁻¹ᵁ U := e.ge
  let α : CommRingCat.of (Away 𝒜 (MvPolynomial.X s)) ⟶
      CommRingCat.of (Away ℬ (q (MvPolynomial.X s))) :=
    (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom ≫
      inc.appLE U V he ≫
      (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv
  have hres_toSpecΓ : inc.resLE U V he ≫ U.toSpecΓ = V.toSpecΓ ≫ Spec.map (inc.appLE U V he) := by
    dsimp only [Scheme.Opens.toSpecΓ]
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, Category.assoc, ← Spec.map_comp]
    congr 2
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]
  have hSpec_α : (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
      inc.resLE U V he ≫ (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X s) hXs one_pos).hom =
      Spec.map α := by
    rw [Iso.inv_comp_eq]
    dsimp only [α]
    rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenIsoSpec_hom]
    dsimp only [Proj.basicOpenToSpec]
    have hspec : Spec.map ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom ≫
          inc.appLE U V he ≫
          (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv) =
        Spec.map (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
          Spec.map (inc.appLE U V he) ≫
          Spec.map (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom := by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc]
    have hcancel : Spec.map (Proj.awayToSection ℬ (q (MvPolynomial.X s))) ≫
        Spec.map (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv = 𝟙 _ := by
      rw [← Spec.map_comp, ← Proj.basicOpenIsoAway_hom ℬ (q (MvPolynomial.X s)) hqXs one_pos,
        Iso.inv_hom_id, Spec.map_id]
    rw [Category.assoc, hspec, reassoc_of% hcancel, Proj.basicOpenIsoAway_hom,
      reassoc_of% hres_toSpecΓ]
  have haway_comp : Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos ≫ inc =
      Spec.map α ≫ Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
    calc
      Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos ≫ inc
          = (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫ V.ι ≫ inc := by
              rw [Proj.awayι, Category.assoc]
      _ = (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
            inc.resLE U V he ≫ U.ι := by
              rw [Scheme.Hom.resLE_comp_ι]
      _ = (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
            inc.resLE U V he ≫
            (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X s) hXs one_pos).hom ≫
            Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
              rw [Proj.awayι, Iso.hom_inv_id_assoc]
      _ = ((Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
            inc.resLE U V he ≫
            (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X s) hXs one_pos).hom) ≫
            Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
              rw [Category.assoc, Category.assoc]
      _ = Spec.map α ≫ Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by rw [hSpec_α]
  let ev : MvPolynomial (Fin 6) ℂ →+* B := MvPolynomial.eval₂Hom (algebraMap ℂ B) z
  have hev_top : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map ev = ⊤ := by
    have hmem : (1 : B) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map ev := by
      have hXs_irrel : (MvPolynomial.X s : MvPolynomial (Fin 6) ℂ) ∈
          (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hXs
      have hevXs : ev (MvPolynomial.X s) = 1 := by simp [ev, hzs]
      rw [← hevXs]
      exact Ideal.mem_map_of_mem ev hXs_irrel
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hunitA : IsUnit (ev (MvPolynomial.X s)) := by
    simp [ev, hzs]
  have hunitA_eq : hunitA.unit = 1 := by
    apply Units.ext
    simp [ev, hzs]
  have hrhs : Proj.fromOfGlobalSections 𝒜
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ev)
        (irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) z hz) =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA)) ≫
        Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos :=
    Proj.fromOfGlobalSections_Spec_eq_awayLift ev hev_top one_pos hXs hunitA
  dsimp only [f]
  change (Spec.map (CommRingCat.ofHom ψ) ≫
      Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos) ≫ inc = _
  rw [Category.assoc, haway_comp, ← Category.assoc, ← Spec.map_comp, hrhs]
  congr 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun w => ?_
  obtain ⟨k, m, hm, rfl⟩ := Away.mk_surjective 𝒜 hXs w
  have hqm : q m ∈ ℬ (k • 1) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm
  have happ' : (inc.appLE U V he).hom
        ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom.hom
          (Away.mk 𝒜 hXs k m hm)) =
      (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).hom.hom
        (Away.mk ℬ hqXs k (q m) hqm) :=
    happ k m hm
  have hαm : α.hom (Away.mk 𝒜 hXs k m hm) = Away.mk ℬ hqXs k (q m) hqm := by
    dsimp only [α]
    change (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv.hom
      ((inc.appLE U V he).hom
        ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom.hom _)) = _
    rw [happ']
    exact ConcreteCategory.congr_hom
      (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).hom_inv_id _
  change ψ (α.hom (Away.mk 𝒜 hXs k m hm)) = Away.lift 𝒜 ev hunitA (Away.mk 𝒜 hXs k m hm)
  rw [hαm]
  dsimp only [ψ]
  rw [Away.lift_mk ζ hunit hqXs k (q m) hqm, Away.lift_mk ev hunitA hXs k m hm,
    hζq, hunit_eq, hunitA_eq, MvPolynomial.aeval_def]
  rfl

/-- A line map `l : ℙ¹_A ⟶ ℙ⁵_ℂ` given by normalized coordinate vectors `a, b : Fin 6 → A`
factors through the cubic hypersurface of `F` whenever `F(a + X b) = 0` and `F(b + X a) = 0`. -/
theorem line_factors_cubic
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (a b : Fin 6 → A) (i j : Fin 6)
    (hai : a i = 1) (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 1)
    (l : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶
      ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)))
    (hl : ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
      (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ l =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw)
    (hF0 : MvPolynomial.aeval (fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)) F = 0)
    (hF1 : MvPolynomial.aeval (fun k => Polynomial.C (b k) + Polynomial.X * Polynomial.C (a k)) F = 0) :
    ∃ lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      lV ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom = l := by
  let z0 : Fin 6 → Polynomial A := fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)
  let z1 : Fin 6 → Polynomial A := fun k => Polynomial.C (b k) + Polynomial.X * Polynomial.C (a k)
  have hz0i : z0 i = 1 := by simp [z0, hai, hbi]
  have hz1j : z1 j = 1 := by simp [z1, haj, hbj]
  have hz0 : Ideal.span (Set.range z0) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hz0i⟩) isUnit_one
  have hz1 : Ideal.span (Set.range z1) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, hz1j⟩) isUnit_one
  obtain ⟨f0, hf0⟩ := projectiveCoordinatePoint_factors_cubic F hF hhom z0 hz0 i hz0i hF0
  obtain ⟨f1, hf1⟩ := projectiveCoordinatePoint_factors_cubic F hF hhom z1 hz1 j hz1j hF1
  have hv0 : Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, by simp⟩) isUnit_one
  have hv1 : Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, by simp⟩) isUnit_one
  have hchart0 : p1Chart0 A ≫ l = projectiveCoordinatePoint (R := ℂ) z0 hz0 := by
    rw [p1Chart0_eq A]
    have hcoord : (fun k => (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 *
          algebraMap A (Polynomial A) (a k) +
          (![1, Polynomial.X] : Fin 2 → Polynomial A) 1 *
          algebraMap A (Polynomial A) (b k)) = z0 := by
      funext k
      simp [z0, Polynomial.algebraMap_eq]
    have hw0 : Ideal.span (Set.range fun k =>
        (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 * algebraMap A (Polynomial A) (a k) +
        (![1, Polynomial.X] : Fin 2 → Polynomial A) 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
      rw [hcoord]; exact hz0
    have h := hl (Polynomial A) ![1, Polynomial.X] hv0 hw0
    simpa only [hcoord] using h
  have hchart1 : p1Chart1 A ≫ l = projectiveCoordinatePoint (R := ℂ) z1 hz1 := by
    rw [p1Chart1_eq A]
    have hcoord : (fun k => (![Polynomial.X, 1] : Fin 2 → Polynomial A) 0 *
          algebraMap A (Polynomial A) (a k) +
          (![Polynomial.X, 1] : Fin 2 → Polynomial A) 1 *
          algebraMap A (Polynomial A) (b k)) = z1 := by
      funext k
      simp [z1, Polynomial.algebraMap_eq, add_comm]
    have hw1 : Ideal.span (Set.range fun k =>
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) 0 * algebraMap A (Polynomial A) (a k) +
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) 1 * algebraMap A (Polynomial A) (b k)) = ⊤ := by
      rw [hcoord]; exact hz1
    have h := hl (Polynomial A) ![Polynomial.X, 1] hv1 hw1
    simpa only [hcoord] using h
  have hf0' : f0 ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom =
      p1Chart0 A ≫ l := hf0.trans hchart0.symm
  have hf1' : f1 ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom =
      p1Chart1 A ≫ l := hf1.trans hchart1.symm
  have : IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom) :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hcompat : pullback.fst (p1Chart0 A) (p1Chart1 A) ≫ f0 =
      pullback.snd (p1Chart0 A) (p1Chart1 A) ≫ f1 := by
    have hf0'' : f0 ≫ cubicHypersurfaceInclusion F hF hhom ≫
        (projectiveSpaceProjIso (Fin 6) ℂ).hom = p1Chart0 A ≫ l := by
      rw [← standardProjectiveComparison_eq_projectiveSpaceProjIso]
      exact hf0'
    have hf1'' : f1 ≫ cubicHypersurfaceInclusion F hF hhom ≫
        (projectiveSpaceProjIso (Fin 6) ℂ).hom = p1Chart1 A ≫ l := by
      rw [← standardProjectiveComparison_eq_projectiveSpaceProjIso]
      exact hf1'
    apply (cancel_mono (cubicHypersurfaceInclusion F hF hhom)).mp
    apply (Iso.cancel_iso_hom_right _ _ (projectiveSpaceProjIso (Fin 6) ℂ)).mp
    simp only [Category.assoc]
    rw [hf0'', hf1'', ← Category.assoc, ← Category.assoc, pullback.condition]
  refine ⟨p1Glue f0 f1 hcompat, ?_⟩
  apply p1_hom_ext
  · rw [← Category.assoc, p1Glue_zero, hf0']
  · rw [← Category.assoc, p1Glue_one, hf1']

end HodgeAtoms
