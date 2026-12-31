module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_poly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_s
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_kernel_s
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_strict_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_chart_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.tensor_polynomial.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a_poly
public import Hironaka.Scheme.BlowUp.Composite.ChartIdeal
public import Hironaka.Scheme.BlowUpSequence.Remark33Iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- The pullback of a supremum of ideals along a bijective ring map is the supremum of the
pullbacks. -/
theorem ideal_comap_sup_of_bijective {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Bijective f) (I J : Ideal T) :
    (I ⊔ J).comap f = I.comap f ⊔ J.comap f := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a', rfl⟩ := hf.surjective a
    obtain ⟨b', rfl⟩ := hf.surjective b
    have hx' : x = a' + b' := hf.injective (by rw [map_add, hab])
    rw [hx']
    exact Submodule.add_mem_sup (Ideal.mem_comap.mpr ha) (Ideal.mem_comap.mpr hb)
  · intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    rw [← hab]
    rw [Ideal.mem_comap, map_add]
    exact Submodule.add_mem_sup (Ideal.mem_comap.mp ha) (Ideal.mem_comap.mp hb)

/-- In the `s`-chart (`gam = s`), the chart ideal of the closed piece `cc` (strict transform of
`Z × ℙ¹` together with the exceptional divisor) is killed by any twist-invariant ring map to a
ring where `2` is invertible. -/
theorem chartPsiKillsOfSUChartIdeal
    (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (hγiso : prodChartRingIso X A gamUA = chartSU X A)
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) (chartSU X A))
    (he : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) (chartSU X A)) (prodChartRingIso X A x))
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) (chartSU X A) →+* B)
    (hpsi : psi.comp (chartNuLift X Z A (chartSU X A)
      (chartSU_mem_J X Z A) (Or.inr (chartNuU_sU X A))) = psi) :
    Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) cc.left.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi := by
  let L : Type := Γ(X.left, A.1)
  let R : Type := L ⊗[ℂ] Γ((PL).left, D0)
  let K : Ideal L := chartZA X Z A
  have hK : K = Z.ideal A := chartZA_def X Z A
  let J : Ideal R := chartJ X Z A
  let U : (X ⊗ PL).left.affineOpens := ⟨UA[X,A], prodChartUIsAffineOpen X A⟩
  let B0ker : (X ⊗ PL).left.IdealSheafData :=
    ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker
  let At := affineBlowUpAlgebra J (chartSU X A)
  let galg : At := algebraMap R At (chartSU X A)
  have hpsi_galg : psi galg = 0 := (chartPsiKillsOfSU X Z A h2 psi hpsi).1
  have hpsi_frac : ∀ (a : Γ(X.left, A.1)) (ha : a ∈ chartZA X Z A),
      psi (affineBlowUpAlgebra.frac (I := J) (a := chartSU X A)
        (chartTmulOne_mem_J X Z A ha)) = 0 :=
    (chartPsiKillsOfSU X Z A h2 psi hpsi).2
  have hchart_sup : ∀ (J1 J2 : (Cn[X,Z]).blowUp.IdealSheafData),
      AlgebraicGeometry.chartIdeal (Cn[X,Z]) (J1 ⊔ J2) U ⟨gamUA, hγ⟩ =
        AlgebraicGeometry.chartIdeal (Cn[X,Z]) J1 U ⟨gamUA, hγ⟩ ⊔
          AlgebraicGeometry.chartIdeal (Cn[X,Z]) J2 U ⟨gamUA, hγ⟩ := by
    intro J1 J2
    unfold AlgebraicGeometry.chartIdeal
    rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.ideal_sup]
    have hbij : Function.Bijective
        (Scheme.ΓSpecIso (CommRingCat.of (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal U) gamUA))).inv.hom :=
      (Scheme.ΓSpecIso (CommRingCat.of (affineBlowUpAlgebra
        ((Cn[X,Z]).ideal U) gamUA))).symm.commRingCatIsoToRingEquiv.bijective
    exact ideal_comap_sup_of_bijective _ hbij _ _
  have hchart_cc : AlgebraicGeometry.chartIdeal (Cn[X,Z]) cc.left.ker U ⟨gamUA, hγ⟩ =
      AlgebraicGeometry.chartIdeal (Cn[X,Z]) (B0ker.strictTransform (Cn[X,Z])) U ⟨gamUA, hγ⟩ ⊔
        AlgebraicGeometry.chartIdeal (Cn[X,Z]) (Cn[X,Z]).exceptionalDivisor U ⟨gamUA, hγ⟩ := by
    rw [← hccker, hchart_sup]
  have hB0ideal : (B0ker.ideal U).map (prodChartRingIso X A).toRingHom =
      Ideal.span ((fun b : L => b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑K) := by
    have hb : (Z.comap (pullback.fst X.hom (PL).hom)) = B0ker :=
      (tensorSub_ker_eq X Z).symm
    rw [← hb]
    rw [hK]
    exact fstComap_ideal_map X Z A
  have hstrict := chartIdeal_strictTransform (I := Cn[X,Z]) (J := B0ker) U ⟨gamUA, hγ⟩
  -- polynomial isomorphism of the tensor chart ring
  let eS : Polynomial ℂ ≃ₐ[ℂ] Γ((PL).left, D0) :=
    AlgEquiv.ofBijective (Polynomial.aeval plChartS0) plChartS0_aeval_bijective_prod
  let eT : R ≃+* (L ⊗[ℂ] Polynomial ℂ) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℂ] L) eS).symm.toRingEquiv
  let eR : R ≃+* Polynomial L := eT.trans (tensorPolynomialEquiv L)
  have heSX : eS Polynomial.X = plChartS0 := by
    change Polynomial.aeval plChartS0 Polynomial.X = plChartS0
    simp
  have heS_s0 : eS.symm plChartS0 = Polynomial.X :=
    (eS.symm_apply_eq).mpr heSX.symm
  have heR_tmul_one : ∀ b : L, eR (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
      Polynomial.C b := by
    intro b
    change (tensorPolynomialEquiv L) (eT (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) =
      Polynomial.C b
    have h1 : eT (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
        b ⊗ₜ[ℂ] (1 : Polynomial ℂ) := by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℂ] L) eS).symm
        (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) = b ⊗ₜ[ℂ] (1 : Polynomial ℂ)
      rw [Algebra.TensorProduct.congr_symm_apply]
      simp [Algebra.TensorProduct.map_tmul]
    rw [h1, tensorPolynomialEquiv_tmul_one L b]
  have heR_s : eR (chartSU X A) = Polynomial.X := by
    rw [chartSU_def]
    change (tensorPolynomialEquiv L) (eT ((1 : L) ⊗ₜ[ℂ] plChartS0)) = Polynomial.X
    have h1 : eT ((1 : L) ⊗ₜ[ℂ] plChartS0) =
        (1 : L) ⊗ₜ[ℂ] Polynomial.X := by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℂ] L) eS).symm
        ((1 : L) ⊗ₜ[ℂ] plChartS0) = (1 : L) ⊗ₜ[ℂ] Polynomial.X
      rw [Algebra.TensorProduct.congr_symm_apply]
      simp [Algebra.TensorProduct.map_tmul, heS_s0]
    rw [h1, tensorPolynomialEquiv_one_X L]
  have hspanC : Ideal.span ((fun b : L => Polynomial.C b) '' ↑(Z.ideal A)) =
      (Z.ideal A).map Polynomial.C := by
    rw [← Ideal.map_span]
    congr 2
    ext b
    simp
  have hJpoly : J.map eR.toRingHom =
      K.map Polynomial.C ⊔ Ideal.span {(Polynomial.X : Polynomial L)} := by
    change (chartJ X Z A).map eR.toRingHom =
      (chartZA X Z A).map Polynomial.C ⊔ Ideal.span {(Polynomial.X : Polynomial L)}
    rw [chartJ_def]
    rw [Ideal.map_span]
    have himg : eR.toRingHom '' (insert ((1 : L) ⊗ₜ[ℂ] plChartS0)
        ((fun b : L => b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑(Z.ideal A))) =
        insert (Polynomial.X : Polynomial L)
          ((fun b : L => Polynomial.C b) '' ↑(Z.ideal A)) := by
      rw [Set.image_insert_eq, Set.image_image]
      have hs : eR.toRingHom ((1 : L) ⊗ₜ[ℂ] plChartS0) = Polynomial.X := by
        rw [← chartSU_def]
        exact heR_s
      have hf : (fun b : L => eR.toRingHom (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) =
          (fun b : L => Polynomial.C b) := by
        funext b
        exact heR_tmul_one b
      rw [hs, hf]
    rw [himg]
    rw [Ideal.span_insert, hspanC, sup_comm]
    rw [chartZA_def]
  let Jpoly : Ideal (Polynomial L) := K.map Polynomial.C ⊔ Ideal.span {(Polynomial.X : Polynomial L)}
  let gpoly : Polynomial L := eR (chartSU X A)
  let Ap := affineBlowUpAlgebra Jpoly gpoly
  obtain ⟨ePoly, hePoly⟩ :=
    affineBlowUpAlgebra_ringEquivOfRingEquiv (J := J) (J' := Jpoly) eR hJpoly
      (chartSU_mem_J X Z A)
  have hePoly_alg : ∀ x : R, ePoly (algebraMap R At x) = algebraMap (Polynomial L) Ap (eR x) := hePoly
  have hJpoly' : Jpoly = J.map eR.toRingHom := hJpoly.symm
  have hgpoly_mem : gpoly ∈ Jpoly := by
    rw [hJpoly']
    exact Ideal.mem_map_of_mem eR.toRingHom (chartSU_mem_J X Z A)
  have hePoly_galg : ePoly galg = algebraMap (Polynomial L) Ap gpoly := by
    rw [show galg = algebraMap R At (chartSU X A) from rfl, hePoly_alg]
  let I_Z : Ideal R :=
    Ideal.span ((fun b : L => b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑K)
  let I_At : Ideal At := I_Z.map (algebraMap R At)
  let SAt : Ideal At := ⨆ i : ℕ, I_At.colon {(galg) ^ i}
  let RHS_poly : Ideal Ap :=
    Ideal.span (Set.range fun k : K =>
      affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
        (show Polynomial.C k.1 ∈ Jpoly from
          Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2)))
  have hIzeR : Ideal.map eR.toRingHom I_Z = K.map Polynomial.C := by
    change Ideal.map eR.toRingHom (Ideal.span
      ((fun b : L => b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑K)) = K.map Polynomial.C
    rw [Ideal.map_span]
    have himg : eR.toRingHom '' ((fun b : L =>
        b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' (↑K : Set L)) =
        (fun b : L => Polynomial.C b) '' (↑K : Set L) := by
      rw [Set.image_image]
      congr 1
      funext b
      exact heR_tmul_one b
    rw [himg, hK, hspanC]
  have hI_At_map : Ideal.map ePoly.toRingHom I_At =
      (K.map Polynomial.C).map (algebraMap (Polynomial L) Ap) := by
    change Ideal.map ePoly.toRingHom (Ideal.map (algebraMap R At) I_Z) = _
    rw [Ideal.map_map]
    have hcomp : ePoly.toRingHom.comp (algebraMap R At) =
        (algebraMap (Polynomial L) Ap).comp eR.toRingHom := by
      apply RingHom.ext
      intro x
      exact hePoly_alg x
    rw [hcomp, ← Ideal.map_map, hIzeR]
  have hIe : Ideal.map e.toRingHom (Ideal.map (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal U) gamUA)) (B0ker.ideal U)) = I_At := by
    have hcomp : e.toRingHom.comp (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA)) =
        (algebraMap R At).comp (prodChartRingIso X A).toRingHom := by
      apply RingHom.ext
      intro x
      exact he x
    calc Ideal.map e.toRingHom (Ideal.map (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA)) (B0ker.ideal U))
        = Ideal.map (e.toRingHom.comp (algebraMap Γ((X ⊗ PL).left, UA[X,A])
            (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA))) (B0ker.ideal U) :=
          Ideal.map_map (I := B0ker.ideal U)
            (algebraMap Γ((X ⊗ PL).left, UA[X,A])
              (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA)) e.toRingHom
      _ = Ideal.map ((algebraMap R At).comp (prodChartRingIso X A).toRingHom)
            (B0ker.ideal U) := by rw [hcomp]
      _ = Ideal.map (algebraMap R At)
            (Ideal.map (prodChartRingIso X A).toRingHom (B0ker.ideal U)) :=
          (Ideal.map_map (I := B0ker.ideal U)
            (prodChartRingIso X A).toRingHom (algebraMap R At)).symm
      _ = Ideal.map (algebraMap R At) I_Z := by rw [hB0ideal]
      _ = I_At := rfl
  have hgd : e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
      (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA) gamUA) = galg := by
    rw [he gamUA, hγiso]
  let xU : affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA :=
    algebraMap Γ((X ⊗ PL).left, UA[X,A])
      (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA) gamUA
  have hgd_x : e xU = galg := hgd
  have hcolon : ∀ i : ℕ,
      Ideal.map e ((((B0ker.ideal U).map (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA))).colon
        {xU ^ i})) =
        I_At.colon {(galg) ^ i} := by
    intro i
    have hcL : (((B0ker.ideal U).map (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA))).colon {xU ^ i}) =
        (((B0ker.ideal U).map (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA))).colon
          ↑(Ideal.span {xU} ^ i)) := by
      rw [← Ideal.colon_span, ← Ideal.span_singleton_pow]
    have hcR : I_At.colon {galg ^ i} =
        I_At.colon ↑(Ideal.span {galg} ^ i) := by
      rw [← Ideal.colon_span, ← Ideal.span_singleton_pow]
    rw [hcL, hcR]
    change Ideal.map e.toRingHom (((B0ker.ideal U).map
      (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA))).colon
        ↑(Ideal.span {xU} ^ i)) =
      I_At.colon ↑(Ideal.span {galg} ^ i)
    rw [Ideal.map_colon_of_bijective e.toRingHom e.bijective _
      (Ideal.span {xU} ^ i)]
    have hJmap : Ideal.map e.toRingHom (Ideal.span {xU}) =
        Ideal.span {galg} := by
      rw [Ideal.map_span]
      simp only [Set.image_singleton]
      exact congrArg Ideal.span (congrArg singleton hgd_x)
    rw [Ideal.map_pow]
    change (Ideal.map e.toRingHom (Ideal.map
      (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA)) (B0ker.ideal U))).colon
        ↑(Ideal.map e.toRingHom (Ideal.span {xU}) ^ i) =
      I_At.colon ↑(Ideal.span {galg} ^ i)
    rw [hIe, hJmap]
  have hmap_strict : Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z])
      (B0ker.strictTransform (Cn[X,Z])) U ⟨gamUA, hγ⟩) = SAt := by
    change Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z])
      (B0ker.strictTransform (Cn[X,Z])) U ⟨gamUA, hγ⟩) =
      ⨆ i : ℕ, I_At.colon {(galg) ^ i}
    rw [hstrict]
    rw [Ideal.map_iSup]
    apply congrArg iSup
    funext i
    exact hcolon i
  have hexc : AlgebraicGeometry.chartIdeal (Cn[X,Z]) (Cn[X,Z]).exceptionalDivisor U ⟨gamUA, hγ⟩ =
      Ideal.span {(algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA) gamUA)} := by
    apply specIdealSheaf_inj
    rw [← comap_chart_eq_specIdealSheaf]
    exact Scheme.IdealSheafData.blowUp.comap_exceptionalDivisor_chart
      (I := Cn[X,Z]) U ⟨gamUA, hγ⟩
  have hmap_exc : Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z])
      (Cn[X,Z]).exceptionalDivisor U ⟨gamUA, hγ⟩) = Ideal.span {galg} := by
    rw [hexc, Ideal.map_span]
    simp only [Set.image_singleton]
    exact congrArg Ideal.span (congrArg singleton hgd)
  have hpoly_gen : ∀ (g : Polynomial L), g = Polynomial.X →
      (⨆ i : ℕ,
        ((((K.map Polynomial.C).map
          (algebraMap (Polynomial L)
            (affineBlowUpAlgebra (K.map Polynomial.C ⊔
              Ideal.span {(Polynomial.X : Polynomial L)}) g))).colon
          {(algebraMap (Polynomial L)
            (affineBlowUpAlgebra (K.map Polynomial.C ⊔
              Ideal.span {(Polynomial.X : Polynomial L)}) g) g) ^ i})) ≤
        Ideal.span (Set.range fun k : K =>
          affineBlowUpAlgebra.frac (I := K.map Polynomial.C ⊔
              Ideal.span {(Polynomial.X : Polynomial L)})
            (a := g)
            (show Polynomial.C k.1 ∈ K.map Polynomial.C ⊔
                Ideal.span {(Polynomial.X : Polynomial L)} from
              Ideal.mem_sup_left (Ideal.mem_map_of_mem
                (Polynomial.C : L →+* Polynomial L) k.2)))) := by
    intro g hg
    subst g
    exact chartJPoly_saturate_le L K
  have hpoly : (⨆ i : ℕ,
        ((((K.map Polynomial.C).map
          (algebraMap (Polynomial L) Ap))).colon
          {(algebraMap (Polynomial L) Ap gpoly) ^ i})) ≤
      Ideal.span (Set.range fun k : K =>
        affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
          (show Polynomial.C k.1 ∈ Jpoly from
            Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2))) := by
    simpa [Jpoly, Ap] using hpoly_gen gpoly heR_s
  have hcolon_poly : ∀ i : ℕ,
      Ideal.map ePoly.toRingHom (I_At.colon {(galg) ^ i}) =
        (((K.map Polynomial.C).map (algebraMap (Polynomial L) Ap))).colon
          {(algebraMap (Polynomial L) Ap gpoly) ^ i} := by
    intro i
    have hcL : I_At.colon {galg ^ i} =
        I_At.colon ↑(Ideal.span {galg} ^ i) := by
      rw [← Ideal.colon_span, ← Ideal.span_singleton_pow]
    have hcR : (((K.map Polynomial.C).map (algebraMap (Polynomial L) Ap))).colon
          {(algebraMap (Polynomial L) Ap gpoly) ^ i} =
        (((K.map Polynomial.C).map (algebraMap (Polynomial L) Ap))).colon
          ↑(Ideal.span {algebraMap (Polynomial L) Ap gpoly} ^ i) := by
      rw [← Ideal.colon_span, ← Ideal.span_singleton_pow]
    rw [hcL, hcR]
    rw [Ideal.map_colon_of_bijective ePoly.toRingHom ePoly.bijective _
      (Ideal.span {galg} ^ i)]
    have hJmap : Ideal.map ePoly.toRingHom (Ideal.span {galg}) =
        Ideal.span {algebraMap (Polynomial L) Ap gpoly} := by
      rw [Ideal.map_span]
      simp only [Set.image_singleton]
      exact congrArg Ideal.span (congrArg singleton hePoly_galg)
    rw [Ideal.map_pow, hI_At_map, hJmap]
  have hmap_SAt : Ideal.map ePoly.toRingHom SAt =
      ⨆ i : ℕ,
        ((((K.map Polynomial.C).map (algebraMap (Polynomial L) Ap))).colon
          {(algebraMap (Polynomial L) Ap gpoly) ^ i}) := by
    change Ideal.map ePoly.toRingHom (⨆ i : ℕ, I_At.colon {(galg) ^ i}) = _
    rw [Ideal.map_iSup]
    apply congrArg iSup
    funext i
    exact hcolon_poly i
  have hePoly_frac : ∀ (k : K),
      ePoly (affineBlowUpAlgebra.frac (I := J) (a := chartSU X A)
        (chartTmulOne_mem_J X Z A k.2)) =
        affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
          (show Polynomial.C k.1 ∈ Jpoly from
            Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2)) := by
    intro k
    let f_t := affineBlowUpAlgebra.frac (I := J) (a := chartSU X A)
      (chartTmulOne_mem_J X Z A k.2)
    let f_p := affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
      (show Polynomial.C k.1 ∈ Jpoly from
        Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2))
    have hft : algebraMap R At (chartSU X A) * f_t =
        algebraMap R At (k.1 ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) :=
      affineBlowUpGenMulFrac (J := J) (g := chartSU X A)
        (chartTmulOne_mem_J X Z A k.2)
    have hfp : algebraMap (Polynomial L) Ap gpoly * f_p =
        algebraMap (Polynomial L) Ap (Polynomial.C k.1) :=
      affineBlowUpGenMulFrac (J := Jpoly) (g := gpoly)
        (show Polynomial.C k.1 ∈ Jpoly from
          Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2))
    have h1 := congrArg ePoly hft
    rw [map_mul, hePoly_alg, hePoly_alg, heR_tmul_one] at h1
    have hnzd : algebraMap (Polynomial L) Ap gpoly ∈ nonZeroDivisors Ap :=
      affineBlowUpGenMemNonZeroDivisors Jpoly gpoly
    have hcancel : algebraMap (Polynomial L) Ap gpoly * (ePoly f_t - f_p) = 0 := by
      calc algebraMap (Polynomial L) Ap gpoly * (ePoly f_t - f_p)
          = algebraMap (Polynomial L) Ap gpoly * ePoly f_t -
              algebraMap (Polynomial L) Ap gpoly * f_p := by ring
        _ = 0 := by rw [h1, hfp, sub_self]
    have heq := (mem_nonZeroDivisors_iff.mp hnzd).1 _ hcancel
    exact sub_eq_zero.mp heq
  have hRHS_le_ker : Ideal.map ePoly.symm.toRingHom RHS_poly ≤ RingHom.ker psi := by
    change Ideal.map ePoly.symm.toRingHom (Ideal.span (Set.range fun k : K =>
      affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
        (show Polynomial.C k.1 ∈ Jpoly from
          Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2)))) ≤
      RingHom.ker psi
    rw [Ideal.map_span, Ideal.span_le]
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := hz
    apply RingHom.mem_ker.mpr
    have hs := congrArg ePoly.symm (hePoly_frac k)
    rw [RingEquiv.symm_apply_apply] at hs
    change psi (ePoly.symm (affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
        (show Polynomial.C k.1 ∈ Jpoly from
          Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2)))) = 0
    rw [show ePoly.symm (affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
        (show Polynomial.C k.1 ∈ Jpoly from
          Ideal.mem_sup_left (Ideal.mem_map_of_mem (Polynomial.C : L →+* Polynomial L) k.2))) =
        affineBlowUpAlgebra.frac (I := J) (a := chartSU X A)
          (chartTmulOne_mem_J X Z A k.2) from hs.symm]
    exact hpsi_frac k.1 k.2
  have hSAt_le_ker : SAt ≤ RingHom.ker psi := by
    have hmap_le : Ideal.map ePoly.toRingHom SAt ≤ RHS_poly := by
      rw [hmap_SAt]
      exact hpoly
    intro x hx
    have hxmem : ePoly x ∈ RHS_poly :=
      hmap_le (Ideal.mem_map_of_mem ePoly.toRingHom hx)
    have hx' : x = ePoly.symm (ePoly x) := (ePoly.symm_apply_apply x).symm
    rw [hx']
    exact hRHS_le_ker (Ideal.mem_map_of_mem ePoly.symm.toRingHom hxmem)
  rw [hchart_cc, Ideal.map_sup]
  apply sup_le
  · rw [hmap_strict]
    exact hSAt_le_ker
  · rw [hmap_exc]
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (chartPsiKillsOfSU X Z A h2 psi hpsi).1

end HodgeAtoms
