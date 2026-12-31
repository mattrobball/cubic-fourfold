module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import SymplecticGeometry.AlgebraicTopology.Cohomology.LinearCongr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
public import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.HolomorphicEmbedding
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Complex.EulerClass
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.dual_class_coeff_change
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.cap_general
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_apply
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.NormalOrientation
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Structure
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Orientation
import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit
import TauCeti.Geometry.Symplectic.Manifold.Orientation

public noncomputable section

attribute [local instance high] ModuleCat.instLinear

open AlgebraicTopology.Singular
open CategoryTheory Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

set_option quotPrecheck false

/-- **Gysin-of-one restriction for holomorphic embeddings of compact complex manifolds.**
Let `f : D → X` be a holomorphic smooth embedding of compact complex manifolds of positive
complex dimensions `d + 1` and `d + r + 1 + 1` (complex codimension `r + 1 ≥ 1`).
Pulling back along `f` the Betti oriented Gysin pushforward of `1` (with respect to the
holomorphic-chart orientations `complexChartTauOrientation`) yields `(-1)^(r + 1)` times the
complex image of the complex Euler class of the normal bundle of `f` equipped with its induced
complex structure. -/
theorem bettiOrientedGysinPushforward_complexChart_zero_one_pullback
    (d r : ℕ) (D X : Type)
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin (d + 1) → ℂ) D] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin (d + r + 1 + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ω X]
    (f : TauCeti.SmoothEmbedding 𝓘(ℂ, Fin (d + 1) → ℂ)
      𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ω D X) :
    letI := (complexChartTauOrientation (d + 1) D).choose
    letI := (complexChartTauOrientation (d + r + 1 + 1) X).choose
    letI : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ∞ D := IsManifold.of_le le_top
    letI : IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ∞ X := IsManifold.of_le le_top
    let fR := f.restrictScalars ℝ (n := ∞) le_top (by simp)
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let P := Fin (r + 1) → ℂ
    let hdim : Module.finrank ℝ P =
        Module.finrank ℝ (Fin (d + r + 1 + 1) → ℂ) -
          Module.finrank ℝ (Fin (d + 1) → ℂ) := by
      simp only [P, finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
      omega
    letI := fR.normalSpaceFiberBundle hn hdim
    letI := fR.normalSpaceVectorBundle hn hdim
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin (d + r + 1 + 1) → ℂ) X
    let hJ := f.mapsTo_ofComplexManifold_tangentRange_restrictScalars (n := ∞) le_top (by simp) hn
    let JN := fR.normalComplexStructure hn J hdim hJ
    letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
      ⟨finrank_real_eq_two_mul_finrank_complex⟩
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) (2 * r + 2)).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + 1)) (2 * (d + r + 1 + 1)) D X
        (complexChartTauOrientation (d + 1) D).choose_spec.choose
        (complexChartTauOrientation (d + r + 1 + 1) X).choose_spec.choose
        (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) 0 (2 * r + 2) (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))) =
    (-1 : ℂ) ^ (r + 1) •
      ((HomologicalComplex.homologyMapIso
          (singularCochainULiftIso ℂ (TopCat.of D)).1 (2 * r + 2)).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of D)).1.2 (2 * r + 2)).hom
          (TopCat.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            (TopCat.of D) (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
            (2 * r + 2)
            (TauCeti.complexEulerClass P JN.Fiber
              (Module.finrank_fin_fun ℂ : Module.finrank ℂ P = r + 1))))) := by
  dsimp only
  letI : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ∞ D := IsManifold.of_le le_top
  letI : IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ∞ X := IsManifold.of_le le_top
  letI : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) 1 D := IsManifold.of_le le_top
  letI : IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) 1 X := IsManifold.of_le le_top
  let fR := f.restrictScalars ℝ (n := ∞) le_top (by simp)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let P := Fin (r + 1) → ℂ
  have hE : Module.finrank ℝ (Fin (d + 1) → ℂ) = 2 * d + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]; omega
  have hP : Module.finrank ℝ P = 2 * r + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]; omega
  have hV : Module.finrank ℝ (Fin (d + r + 1 + 1) → ℂ) = 2 * (d + r + 1) + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]; omega
  have hdim : Module.finrank ℝ P =
      Module.finrank ℝ (Fin (d + r + 1 + 1) → ℂ) -
        Module.finrank ℝ (Fin (d + 1) → ℂ) := by
    rw [hP, hV, hE]; omega
  have hD_fin : 2 * Module.finrank ℂ (Fin (d + 1) → ℂ) = 2 * d + 1 + 1 := by
    rw [Module.finrank_fin_fun]; omega
  have hX_fin : 2 * Module.finrank ℂ (Fin (d + r + 1 + 1) → ℂ) =
      (2 * d + 1 + 1) + Module.finrank ℝ P := by
    rw [Module.finrank_fin_fun, hP]; omega
  have hX_fin' : 2 * Module.finrank ℂ (Fin (d + r + 1 + 1) → ℂ) =
      2 * (d + r + 1) + 1 + 1 := by
    rw [Module.finrank_fin_fun]; omega
  have hsum : (2 * d + 1 + 1) + Module.finrank ℝ P = 2 * (d + r + 1) + 1 + 1 := by
    rw [hP]; omega
  have hproof : Module.finrank ℝ P + (2 * d + 1 + 1) = 2 * (d + r + 1) + 1 + 1 := by
    rw [hP]; omega
  have hshift : 0 + 2 * (d + r + 1 + 1) = (2 * r + 2) + 2 * (d + 1) := by omega
  have hf_closed : IsClosed (range fR) := (isCompact_range fR.isEmbedding.continuous).isClosed
  letI := fR.normalSpaceFiberBundle hn hdim
  letI := fR.normalSpaceVectorBundle hn hdim
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin (d + r + 1 + 1) → ℂ) X
  let hJ := f.mapsTo_ofComplexManifold_tangentRange_restrictScalars (n := ∞) le_top (by simp) hn
  let JN := fR.normalComplexStructure hn J hdim hJ
  haveI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
    ⟨finrank_real_eq_two_mul_finrank_complex⟩
  let oD_cplx : Manifold.Orientation 𝓘(ℝ, Fin (d + 1) → ℂ) D (Fin (2 * d + 1 + 1)) :=
    (complexManifoldOrientation (Fin (d + 1) → ℂ) D).reindex (finCongr hD_fin)
  let oX_cplx : Manifold.Orientation 𝓘(ℝ, Fin (d + r + 1 + 1) → ℂ) X
      (Fin ((2 * d + 1 + 1) + Module.finrank ℝ P)) :=
    (complexManifoldOrientation (Fin (d + r + 1 + 1) → ℂ) X).reindex (finCongr hX_fin)
  let o := fR.normalOrientation hn hdim oX_cplx oD_cplx
  let PT := thomPair P (fun x => fR.isImmersion.NormalSpace x hn)
  let uℂ : PT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ P) :=
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ) PT).1.2
        (Module.finrank ℝ P)).hom
      (TopPair.singularCohomologyLinearCongr
        (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
        PT (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Module.finrank ℝ P) (o.canonicalThomClass rfl)))
  let jTop : TopCat.of D ⟶ TopCat.of X := TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩
  let jTopR : TopCat.of D ⟶ TopCat.of X := TopCat.ofHom ⟨fR, fR.isEmbedding.continuous⟩
  have hjTop : jTopR = jTop := by
    ext x
    exact congrFun (TauCeti.SmoothEmbedding.coe_restrictScalars (𝕜 := ℝ) (f := f)
      (n := ∞) le_top (by simp)) x
  -- Step 1: Identify the Gysin pushforward of `1` with `(-1)^(r + 1) • fR.dualClassOf uℂ`.
  letI := (complexChartTauOrientation (d + 1) D).choose
  letI := (complexChartTauOrientation (d + r + 1 + 1) X).choose
  let oD_H := (complexChartTauOrientation (d + 1) D).choose_spec.choose
  let oX_H := (complexChartTauOrientation (d + r + 1 + 1) X).choose_spec.choose
  let α : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (2 * r + 2) :=
    bettiOrientedGysinPushforward ℂ (2 * (d + 1)) (2 * (d + r + 1 + 1)) D X
      oD_H oX_H jTop 0 (2 * r + 2) hshift
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))
  have hP_eq : Module.finrank ℝ P = 2 * r + 2 := hP
  let β : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (2 * r + 2) :=
    hP_eq ▸ fR.dualClassOf hn hdim hf_closed uℂ
  have hα_eq : α = (-1 : ℂ) ^ (r + 1) • β := by
    -- Cap α with [X]_chart gives f_* [D]_chart.
    have hcap1 := bettiOrientedGysin_cap (2 * (d + 1)) (2 * (d + r + 1 + 1)) D X
      oD_H oX_H jTop 0 (2 * r + 2) hshift (Nat.zero_le _)
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))
    have hcapD : (complexCoefficientCap (TopCat.of D) 0 (2 * (d + 1)) (2 * (d + 1))
          (Nat.zero_add _)
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))).hom
          (coefficientFundamentalClass ℂ (2 * (d + 1)) D oD_H) =
        coefficientFundamentalClass ℂ (2 * (d + 1)) D oD_H := by
      simp only [complexCoefficientCap, TopCat.singularCohomologyZeroOne_def]
      simpa only [ModuleCat.hom_id, LinearMap.id_apply] using
        congrArg (fun g => (ModuleCat.Hom.hom g)
          (coefficientFundamentalClass ℂ (2 * (d + 1)) D oD_H))
          (TauCeti.singularCap_unit (X := TopCat.of D) (C := ModuleCat.{0} ℂ)
            (k := ℂ) (S := ModuleCat.of ℂ ℂ) (2 * (d + 1)))
    have hcapα : (complexCoefficientCap (TopCat.of X) (2 * r + 2) (2 * (d + 1))
          (2 * (d + r + 1 + 1)) (by omega) α).hom
          (coefficientFundamentalClass ℂ (2 * (d + r + 1 + 1)) X oX_H) =
        homologyMap ℂ (2 * (d + 1)) jTop
          (coefficientFundamentalClass ℂ (2 * (d + 1)) D oD_H) := by
      have h1 := hcap1
      simp only [Nat.sub_zero] at h1
      rw [hcapD] at h1
      exact h1.symm
    -- Cap fR.dualClassOf uℂ with [X]_cplx gives f_* [D]_cplx.
    have hdual := complexDualClass_cap_fundamentalClass
      (f := fR) (hn := hn) (hdim := hdim) (hf := hf_closed)
      (m := 2 * d + 1) (r := 2 * r + 1) (d := 2 * (d + r + 1) + 1)
      (hE := hE) (hP := hP) (hV := hV) (h := hproof) (h' := hsum)
      (heven := by rw [hP]; exact ⟨r + 1, by omega⟩)
      (oX := oX_cplx) (oZ := oD_cplx)
    have hreind : oX_cplx.reindex (finCongr hsum) =
        (complexManifoldOrientation (Fin (d + r + 1 + 1) → ℂ) X).reindex
          (finCongr hX_fin') := by
      dsimp only [oX_cplx]
      rw [TauCeti.Manifold.Orientation.reindex_finCongr_reindex_finCongr]
    rw [hreind] at hdual
    -- Transport hdual across hP_eq : finrank ℝ P = 2 * r + 2.
    have hcapβ_cplx : (complexCoefficientCap (TopCat.of X) (2 * r + 2) (2 * (d + 1))
          (2 * (d + r + 1 + 1)) (by omega) β).hom
          ((((complexManifoldOrientation (Fin (d + r + 1 + 1) → ℂ) X).reindex
            (finCongr hX_fin')).toHomologicalOrientation hV).fundamentalClassOver hV ℂ) =
        homologyMap ℂ (2 * (d + 1)) jTop
          ((oD_cplx.toHomologicalOrientation hE).fundamentalClassOver hE ℂ) := by
      have hcast_cap : ∀ (p : ℕ) (hp : Module.finrank ℝ P = p)
          (hpq : p + 2 * (d + 1) = 2 * (d + r + 1 + 1))
          (c : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
            (Module.finrank ℝ P)),
          (complexCoefficientCap (TopCat.of X) p (2 * (d + 1))
            (2 * (d + r + 1 + 1)) hpq (hp ▸ c)).hom =
          (complexCoefficientCap (TopCat.of X) (Module.finrank ℝ P) (2 * (d + 1))
            (2 * (d + r + 1 + 1)) hproof c).hom := by
        intro p hp hpq c
        subst hp
        rfl
      rw [show β = hP_eq ▸ fR.dualClassOf hn hdim hf_closed uℂ from rfl,
        hcast_cap (2 * r + 2) hP_eq (by omega)]
      refine hdual.trans ?_
      have hmap : (TopCat.ofHom ⟨fR, fR.isEmbedding.continuous⟩ :
          TopCat.of D ⟶ TopCat.of X) = jTop := by
        simpa only [jTopR] using hjTop
      rw [hmap]
      rfl
    -- Relate chart fundamental classes to complex manifold fundamental classes.
    have hD_sign := coefficientFundamentalClass_complexChart_succ d D hD_fin hE
    have hX_sign := coefficientFundamentalClass_complexChart_succ (d + r + 1) X hX_fin' hV
    have hcapβ_chart : (complexCoefficientCap (TopCat.of X) (2 * r + 2) (2 * (d + 1))
          (2 * (d + r + 1 + 1)) (by omega) ((-1 : ℂ) ^ (r + 1) • β)).hom
          (coefficientFundamentalClass ℂ (2 * (d + r + 1 + 1)) X oX_H) =
        homologyMap ℂ (2 * (d + 1)) jTop
          (coefficientFundamentalClass ℂ (2 * (d + 1)) D oD_H) := by
      simp only [complexCoefficientCap, map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
      rw [hX_sign, hD_sign]
      simp only [LinearMap.smul_apply, map_smul, ModuleCat.hom_smul, hcapβ_cplx, smul_smul]
      congr 1
      rw [← pow_add]
      have hexp : (r + 1) + (d + r + 1 + 1) = (d + 1) + 2 * (r + 1) := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    -- Conclude α = (-1)^(r+1) • β by Poincaré duality on X.
    let eX := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
      (2 * r + 2)).mapIso (bettiHcCochainIso ℂ (TopCat.of X))).toLinearEquiv
    have compareX (n : ℕ) (hn_eq : (2 * r + 2) + 2 * (d + 1) = n)
        (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) n).obj
          (ModuleCat.of ℂ ℂ)).obj (TopCat.of X))
        (γ : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (2 * r + 2)) :
        (complexCoefficientCap (TopCat.of X) (2 * r + 2) (2 * (d + 1)) n hn_eq γ).hom z =
          standardCapCohomologyLinear ℂ (TopCat.of X) (2 * r + 2) (2 * (d + 1))
            (eX γ)
            (cast (congrArg (fun i => (Homology ℂ (TopCat.of X) i : Type)) hn_eq.symm) z) := by
      subst n
      exact singularCapCohomologyModelComparison_bettiHcCochainIso ℂ (TopCat.of X)
        (2 * r + 2) (2 * (d + 1)) γ z
    have hcapfund :
        capFundamentalClass ℂ (2 * (d + r + 1 + 1)) X oX_H (2 * r + 2) (2 * (d + 1))
          (by omega) (eX α) =
        capFundamentalClass ℂ (2 * (d + r + 1 + 1)) X oX_H (2 * r + 2) (2 * (d + 1))
          (by omega) (eX ((-1 : ℂ) ^ (r + 1) • β)) := by
      rw [capFundamentalClass_standard, capFundamentalClass_standard]
      rw [← compareX (2 * (d + r + 1 + 1)) (by omega)
          (coefficientFundamentalClass ℂ (2 * (d + r + 1 + 1)) X oX_H) α,
        ← compareX (2 * (d + r + 1 + 1)) (by omega)
          (coefficientFundamentalClass ℂ (2 * (d + r + 1 + 1)) X oX_H)
          ((-1 : ℂ) ^ (r + 1) • β), hcapα, hcapβ_chart]
    exact eX.injective ((capFundamentalClass_bijective ℂ (2 * (d + r + 1 + 1)) X oX_H
      (2 * r + 2) (2 * (d + 1)) (by omega)).1 hcapfund)
  -- Step 2: Pull back α = (-1)^(r+1) • β along f, and identify f^* β with the Euler class.
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      jTop (2 * r + 2)).hom α = _
  rw [hα_eq, map_smul]
  congr 1
  -- Transport pullback across hP_eq : finrank ℝ P = 2 * r + 2.
  have hpull_cast :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        jTop (2 * r + 2)).hom β =
      hP_eq ▸ ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) jTopR (Module.finrank ℝ P)).hom
          (fR.dualClassOf hn hdim hf_closed uℂ)) := by
    rw [hjTop]
    have key : ∀ (p : ℕ) (hp : Module.finrank ℝ P = p)
        (c : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (Module.finrank ℝ P)),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          jTop p).hom (hp ▸ c) =
        hp ▸ ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) jTop (Module.finrank ℝ P)).hom c) := by
      intro p hp c; subst hp; rfl
    exact key (2 * r + 2) hP_eq _
  rw [hpull_cast]
  -- Apply dualClassOf_restrict to turn f^* (dualClassOf uℂ) into eulerClass uℂ.
  have hrest := fR.dualClassOf_restrict (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) hn hdim hf_closed uℂ
  -- Commute eulerClass with singularRelativeCoefficientChange and LinearCongr.
  have heuler_coeff := eulerClass_hom_singularRelativeCoefficientChange_apply
    (B := D) (F := P) (E := fun x => fR.isImmersion.NormalSpace x hn)
    (Int.castRingHom ℂ) (Module.finrank ℝ P)
    (TopPair.singularCohomologyLinearCongr
      (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
      PT (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (Module.finrank ℝ P) (o.canonicalThomClass rfl))
  have heuler_congr :
      (@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
          (ModuleCat.of ℤ (ULift.{0} ℤ)) D _ P _ _
          (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _ (Module.finrank ℝ P)).hom
        (TopPair.singularCohomologyLinearCongr
          (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
          PT (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ P) (o.canonicalThomClass rfl)) =
      TopCat.singularCohomologyLinearCongr
        (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
        (TopCat.of D) (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Module.finrank ℝ P)
        ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing
            Linear.preadditiveIntLinear
            (ModuleCat.of ℤ (ULift.{0} ℤ)) D _ P _ _
            (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _ (Module.finrank ℝ P)).hom
          (o.canonicalThomClass rfl)) := by
    have key : ∀ (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (e : L₁ = L₂)
        (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ PT
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L₁ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ P)),
        (@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L₂ (ModuleCat.of ℤ (ULift.{0} ℤ))
            D _ P _ _ (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _
            (Module.finrank ℝ P)).hom
          (TopPair.singularCohomologyLinearCongr e PT _ _ _ α) =
        TopCat.singularCohomologyLinearCongr e (TopCat.of D) _ _ _
          ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
              (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L₁ (ModuleCat.of ℤ (ULift.{0} ℤ))
              D _ P _ _ (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _
              (Module.finrank ℝ P)).hom α) := by
      intro L₁ L₂ e α
      subst e
      simp only [TopPair.singularCohomologyLinearCongr_refl,
        TopCat.singularCohomologyLinearCongr_refl]
      rfl
    exact key _ _ _ _
  -- Identify o with JN.orientation rfl via normalOrientation_eq_orientation_normalComplexStructure.
  have ho_eq : o = JN.orientation rfl := by
    refine fR.normalOrientation_eq_orientation_normalComplexStructure (hk := hE) hdim J hJ ?_ ?_
    · intro c
      have hor := SmoothAlmostComplexStructure.orientation_ofComplexManifold
        (E := Fin (d + r + 1 + 1) → ℂ) (M := X)
      have h1 : oX_cplx = J.orientation (by rw [hV]; omega) := by
        dsimp only [oX_cplx, J]
        ext x
        rw [Manifold.Orientation.orientationAt_reindex,
          SmoothAlmostComplexStructure.orientationAt_orientation]
        rw [← hor]
        rw [SmoothAlmostComplexStructure.orientationAt_orientation]
        let Jx := (SmoothAlmostComplexStructure.ofComplexManifold
          (Fin (d + r + 1 + 1) → ℂ) X).almostComplexStructureAt x
        calc Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + r + 1 + 1) → ℂ) x)
              (finCongr hX_fin)
              (Jx.orientation (finrank_real_of_complex (Fin (d + r + 1 + 1) → ℂ)))
            = Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + r + 1 + 1) → ℂ) x)
                (finCongr hX_fin)
                (Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + r + 1 + 1) → ℂ) x)
                  (finCongr (finrank_real_of_complex (Fin (d + r + 1 + 1) → ℂ)))
                  (Jx.orientation rfl)) :=
                congrArg (fun o => Orientation.reindex ℝ
                  (TangentSpace 𝓘(ℝ, Fin (d + r + 1 + 1) → ℂ) x) (finCongr hX_fin) o)
                  (AlmostComplexStructure.orientation_eq_reindex Jx _)
          _ = Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + r + 1 + 1) → ℂ) x)
                (finCongr ((finrank_real_of_complex (Fin (d + r + 1 + 1) → ℂ)).trans hX_fin))
                (Jx.orientation rfl) := by
                  rw [Orientation.reindex_finCongr_reindex_finCongr]
          _ = Jx.orientation (by
                change Module.finrank ℝ (Fin (d + r + 1 + 1) → ℂ) =
                  2 * d + 1 + 1 + Module.finrank ℝ P
                rw [hV, hP]
                omega) :=
                (AlmostComplexStructure.orientation_eq_reindex Jx _).symm
      rw [h1, SmoothAlmostComplexStructure.orientationAt_orientation]
    · intro c
      have hres : J.restrict fR hJ =
          SmoothAlmostComplexStructure.ofComplexManifold (Fin (d + 1) → ℂ) D :=
        f.restrict_ofComplexManifold le_top
      rw [hres]
      have hor := SmoothAlmostComplexStructure.orientation_ofComplexManifold
        (E := Fin (d + 1) → ℂ) (M := D)
      dsimp only [oD_cplx]
      rw [← hor, Manifold.Orientation.orientationAt_reindex,
        SmoothAlmostComplexStructure.orientationAt_orientation]
      let Jc := (SmoothAlmostComplexStructure.ofComplexManifold
        (Fin (d + 1) → ℂ) D).almostComplexStructureAt c
      calc Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) c) (finCongr hD_fin)
            (Jc.orientation (finrank_real_of_complex (Fin (d + 1) → ℂ)))
          = Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) c) (finCongr hD_fin)
              (Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) c)
                (finCongr (finrank_real_of_complex (Fin (d + 1) → ℂ)))
                (Jc.orientation rfl)) :=
              congrArg (fun o => Orientation.reindex ℝ
                (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) c) (finCongr hD_fin) o)
                (AlmostComplexStructure.orientation_eq_reindex Jc _)
        _ = Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) c)
              (finCongr ((finrank_real_of_complex (Fin (d + 1) → ℂ)).trans hD_fin))
              (Jc.orientation rfl) := by
                rw [Orientation.reindex_finCongr_reindex_finCongr]
        _ = Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) c) (finCongr hE)
              (Jc.orientation rfl) := rfl
  -- Step 3: Put together the cast from `finrank ℝ P` to `2 * r + 2` and `complexEulerClass_fiber_eq_eulerClass`.
  have hcast_final : ∀ (p : ℕ) (hp : Module.finrank ℝ P = p)
      (z : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ Linear.preadditiveIntLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of D) (Module.finrank ℝ P)),
      hp ▸ ((HomologicalComplex.homologyMapIso
          (singularCochainULiftIso ℂ (TopCat.of D)).1 (Module.finrank ℝ P)).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of D)).1.2
          (Module.finrank ℝ P)).hom
          (TopCat.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            (TopCat.of D) (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
            (Module.finrank ℝ P) z))) =
      (HomologicalComplex.homologyMapIso
          (singularCochainULiftIso ℂ (TopCat.of D)).1 p).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of D)).1.2 p).hom
          (TopCat.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            (TopCat.of D) (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
            p (hp ▸ z))) := by
    intro p hp z
    subst hp
    rfl
  rw [hrest, heuler_coeff, heuler_congr, hcast_final (2 * r + 2) hP_eq]
  congr 3
  -- Compare the cast Euler class with `complexEulerClass P JN.Fiber`.
  have heuler_cast_canonical : ∀ (k : ℕ) (hk : Module.finrank ℝ P = k),
      hk ▸ ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ Linear.preadditiveIntLinear
          (ModuleCat.of ℤ (ULift.{0} ℤ)) D _ P _ _
          (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _ (Module.finrank ℝ P)).hom
        ((JN.orientation rfl).canonicalThomClass rfl)) =
      (@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ Linear.preadditiveIntLinear
          (ModuleCat.of ℤ (ULift.{0} ℤ)) D _ P _ _
          (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _ k).hom
        ((JN.orientation hk).canonicalThomClass hk) := by
    intro k hk
    subst hk
    rfl
  have hthom : hP_eq ▸ ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ Linear.preadditiveIntLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) D _ P _ _
        (fun x => fR.isImmersion.NormalSpace x hn) _ _ _ _ _ _ (Module.finrank ℝ P)).hom
      ((JN.orientation rfl).canonicalThomClass rfl)) =
    (JN.orientation hP_eq).eulerClass hP_eq := by
    rw [heuler_cast_canonical (2 * r + 2) hP_eq]
    rw [VectorBundleOrientation.canonicalThomClass_eq_thomClass _ hP_eq]
    exact (VectorBundleOrientation.eulerClass_def (JN.orientation hP_eq) hP_eq).symm
  have hce := JN.complexEulerClass_fiber_eq_eulerClass (G := P) (r := r)
    (Module.finrank_fin_fun ℂ) hP_eq
  rw [ho_eq, hthom]
  exact hce.symm

end HodgeAtoms
