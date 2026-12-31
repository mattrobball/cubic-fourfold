module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.residueCubicTensorCoeff
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.residueCubicFiberSpan
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.chart_multiplication_injective
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.range_from_ratios
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.chart_ring_bijective
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.chart_generator_injective
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula_public.residueCubicCoefficientMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

attribute [local instance] MvPolynomial.gradedAlgebra

public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators ChangeOfRings TensorProduct

namespace HodgeAtoms


/-- The actual pulled-back coefficient sections distinguish algebraic dual
functionals on the residue fiber of `O(1)`. Thus `LinearEquiv.ofInjective`
identifies that dual fiber with the image of the coefficient map. This is
`O(1)` dualized, not an identification of `O(1)` itself with the cubic line. -/
@[blueprint "change.62ec03955c1b4b56852cf584"]
theorem residueCubicCoefficientMap_injective
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left) :
    Function.Injective (residueCubicCoefficientMap y) := by
  classical
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let K := PV.left.residueField y
  let r := PV.left.fromSpecResidueField y
  let a : ℂ →+* K :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (r ≫ PV.hom).appTop ≫
      (Scheme.ΓSpecIso K).hom).hom
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let 𝒜 := (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
  letI : GradedRing 𝒜 :=
    (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
  let M := (Scheme.Modules.pullback r).obj (Proj.twistingSheaf 𝒜 1)
  let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
  letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  let s (d : E) : (moduleSpecΓFunctor (R := K)).obj M :=
    (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤)
      (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
        ⟨SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)
            ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)), by
          change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)) ^ (1 : ℕ)
          rw [pow_one]
          exact LinearMap.mem_range_self _ _⟩)
  let v (d : E) : V :=
    ⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩
  letI : Module ℂ K := Module.compHom K a
  have hQ : ∀ g, residueCubicCoefficientMap y g =
      ∑ d : E, (g (s d)) ⊗ₜ[ℂ, a] (v d) := by
    intro g
    rfl
  have hcoeff : ∀ (g : Module.Dual K ((moduleSpecΓFunctor (R := K)).obj M)),
      residueCubicCoefficientMap y g = 0 → ∀ e, g (s e) = 0 := by
    intro g hQ0
    have hQg : residueCubicCoefficientMap y g =
        ∑ d : E, (g (s d)) ⊗ₜ[ℂ, a] (v d) := hQ g
    have hsum0 : (∑ d : E, (g (s d)) ⊗ₜ[ℂ] (v d) : K ⊗[ℂ] V) = 0 := by
      have h := hQg.symm.trans hQ0
      exact h
    have hφ_all : ∀ e d,
        ((MvPolynomial.lcoeff ℂ e.1).comp (Submodule.subtype _)) (v d) =
          if d = e then (1 : ℂ) else 0 := by
      intro e d
      by_cases hde : d = e
      · have hd : d.1 = e.1 := congrArg Subtype.val hde
        have hrfl : ((MvPolynomial.lcoeff ℂ e.1).comp (Submodule.subtype _)) (v d) =
            (MvPolynomial.lcoeff ℂ e.1) (MvPolynomial.monomial d.1 (1 : ℂ)) := rfl
        rw [hrfl]
        simp [MvPolynomial.lcoeff, MvPolynomial.coeff_monomial, hde]
      · have hd : d.1 ≠ e.1 := fun h => hde (Subtype.ext h)
        have hrfl : ((MvPolynomial.lcoeff ℂ e.1).comp (Submodule.subtype _)) (v d) =
            (MvPolynomial.lcoeff ℂ e.1) (MvPolynomial.monomial d.1 (1 : ℂ)) := rfl
        rw [hrfl]
        simp [MvPolynomial.lcoeff, MvPolynomial.coeff_monomial, hd, hde]
    exact residueCubicTensorCoeff (R := ℂ) (fun d => g (s d)) (fun d => v d)
      (fun e => (MvPolynomial.lcoeff ℂ e.1).comp (Submodule.subtype _))
      hφ_all hsum0
  have hspan : ∀ (g : Module.Dual K ((moduleSpecΓFunctor (R := K)).obj M)),
      (∀ e, g (s e) = 0) → g = 0 := residueCubicFiberSpan y
  intro g h hgh
  have hsub : residueCubicCoefficientMap y (g - h) = 0 := by
    rw [map_sub, hgh, sub_self]
  exact sub_eq_zero.mp (hspan _ (hcoeff _ hsub))

section

variable
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
    (e e' : Module.Basis Unit
      ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
      ((moduleSpecΓFunctor (R :=
          («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).obj
        ((Scheme.Modules.pullback
          ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y)).obj
          (@Proj.twistingSheaf _ _ _ _ _
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
            (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))))

/-- Changing the basis of the actual `O(1)` residue fiber leaves the native
projective class of its dual coefficient vector unchanged. -/
@[blueprint "change.37f16b65bdf45d6862a797cf"]
theorem residueCubicCoefficientLine_basis_independent
    (he : residueCubicCoefficientMap y (e.dualBasis ()) ≠ 0)
    (he' : residueCubicCoefficientMap y (e'.dualBasis ()) ≠ 0) :
    Projectivization.mk
        ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
        (residueCubicCoefficientMap y (e.dualBasis ())) he =
      Projectivization.mk
        ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
        (residueCubicCoefficientMap y (e'.dualBasis ())) he' := by
  apply (Projectivization.mk_eq_mk_iff' _ _ _ he he').mpr
  refine ⟨e'.dualBasis.repr (e.dualBasis ()) (), ?_⟩
  have h := e'.dualBasis.sum_repr (e.dualBasis ())
  simpa only [Fintype.sum_unique, map_smul] using
    congrArg (residueCubicCoefficientMap y) h


/-- For a nonzero representative in the actual coefficient image, invert its
canonical dual functional evaluated on the chosen basis of the actual `O(1)`
fiber. The result is a unit, hence one nonzero scalar for all spatial charts. -/
@[blueprint "change.f52faaf82c685ff0182fe135"]
def residueCubicBasisScalar
    (F : (residueCubicCoefficientMap y).range) (hF : F ≠ 0) :
    ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)ˣ := by
  let j := LinearEquiv.ofInjective (residueCubicCoefficientMap y)
    (residueCubicCoefficientMap_injective y)
  let g := j.symm F
  have hg : g ≠ 0 := by
    intro hg
    apply hF
    apply j.symm.injective
    simpa only [map_zero] using hg
  have hvalue : g (e ()) ≠ 0 := by
    intro hvalue
    apply hg
    ext m
    have hm : e.repr m () • e () = m := by
      simpa only [Fintype.sum_unique] using e.sum_repr m
    calc
      g m = g (e.repr m () • e ()) := congrArg g hm.symm
      _ = 0 := by rw [map_smul, hvalue, smul_zero]
  exact (Units.mk0 (g (e ())) hvalue)⁻¹

/-- The dual basis of the actual `O(1)` fiber gives precisely the representative
rescaled by the canonical unit above. All coefficients come from the actual
pulled-back degree-one sections used in the existing universal section. -/
@[blueprint "change.059dd1edd73ae913524cf693"]
theorem residueCubicCoefficientMap_dual_fiber_formula
    (F : (residueCubicCoefficientMap y).range) (hF : F ≠ 0) :
    residueCubicCoefficientMap y (e.dualBasis ()) =
      (residueCubicBasisScalar y e F hF :
        («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y) •
        F.1 := by
  let j := LinearEquiv.ofInjective (residueCubicCoefficientMap y)
    (residueCubicCoefficientMap_injective y)
  let g := j.symm F
  have hg : g = g (e ()) • e.dualBasis () := by
    simpa only [Fintype.sum_unique, Module.Basis.dualBasis_repr] using
      (e.dualBasis.sum_repr g).symm
  have hmap : residueCubicCoefficientMap y g = F.1 :=
    LinearEquiv.ofInjective_symm_apply (residueCubicCoefficientMap y) F
  have hrep : F.1 = g (e ()) • residueCubicCoefficientMap y (e.dualBasis ()) := by
    calc
      F.1 = residueCubicCoefficientMap y g := hmap.symm
      _ = _ := by
        simpa only [map_smul] using congrArg (residueCubicCoefficientMap y) hg
  have hvalue : g (e ()) ≠ 0 := by
    intro hvalue
    apply hF
    apply Subtype.ext
    simpa only [hvalue, zero_smul, Submodule.coe_zero] using hrep
  have hc : (residueCubicBasisScalar y e F hF :
      («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y) =
      (g (e ()))⁻¹ := rfl
  rw [hc, hrep, smul_smul, inv_mul_cancel₀ hvalue, one_smul]

end

/-- Fiber-section chart formula. Let `y` be a scheme point of `PV`, `K = κ(y)`,
`F_y` a nonzero cubic over `K` representing `y` (its evaluations on every
standard chart `D_+(ψ₀)` of `PV` containing `y` agree with `y`'s own
homogeneous coordinates), `e` a basis of the actual `O(1)` residue fiber at
`y`, and `i` a standard chart index of `P^5`. Then: (1) the representative
itself lies in the range of `Q_y = residueCubicCoefficientMap y`, and
`Q_y (e.dualBasis ())` is a unit scalar multiple of that same representative
`F_y`; (2) the actual restricted fiber section `σ_y`, restricted to the
preimage `W` of `D_+(x_i)`, equals the universal section restricted there;
and (3) on the fiber chart `U = D_+(x_i)` the chart coordinate of `σ_y`
after applying `e.dualBasis ()` and the `x_i^3` trivialization of `O(3)` is
exactly `φ c • (sA ⊗ tB)`, where `φ` is the canonical chart homomorphism
compatible with `K`-scalars along `p_base` and with the fractions
`x_j / x_i`, `x^d / x_i^3` along `p_proj`, `c = F / x_i^3` is the degree-zero
fraction of the coefficient polynomial `F` of `Q_y (e.dualBasis ())`, and
`c.val = F / x_i^3` in the localization; and (4) multiplication by the local section
`σ_y|_U` on `Γ(Y, U)` is injective exactly when multiplication by `c = F / x_i^3` on the chart
ring is injective. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula»
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
    (F_y : ↥((ModuleCat.extendScalars
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y) ≫
          («def.parameter_space_of_cubics.projective_space_of_forms»).hom).appTop ≫
        (Scheme.ΓSpecIso
          ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).hom).hom)).obj
      (ModuleCat.of ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3))))
    (e : Module.Basis Unit
        ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
        ((moduleSpecΓFunctor (R :=
          («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).obj
          ((Scheme.Modules.pullback
            ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y)).obj
            (@Proj.twistingSheaf _ _ _ _ _
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
              (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))))
    (i : Fin 6) :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»;
    let K := PV.left.residueField y;
    let r_y := PV.left.fromSpecResidueField y;
    let a : ℂ →+* K :=
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (r_y ≫ PV.hom).appTop ≫
        (Scheme.ΓSpecIso K).hom).hom;
    letI : Module ℂ K := Module.compHom K a;
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3);
    let Vdual := V →ₗ[ℂ] ℂ;
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual;
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual;
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ;
    let ℬ_K := MvPolynomial.homogeneousSubmodule (Fin 6) K;
    let O1 := @Proj.twistingSheaf _ _ _ _ _ 𝒜 (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) 1;
    let O3 := @Proj.twistingSheaf _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra 3;
    let P5 := @relativeProjOverComplex ℂ _ (MvPolynomial (Fin 6) ℂ) _ _ ℬ MvPolynomial.gradedAlgebra;
    let p1 := CategoryTheory.Limits.pullback.fst PV.hom P5.hom;
    let p2 := CategoryTheory.Limits.pullback.snd PV.hom P5.hom;
    let Y := CategoryTheory.Limits.pullback r_y p1;
    let p_base : Y ⟶ Spec (CommRingCat.of K) := CategoryTheory.Limits.pullback.fst r_y p1;
    let p_fiber := CategoryTheory.Limits.pullback.snd r_y p1;
    let p_proj : Y ⟶ P5.left := p_fiber ≫ p2;
    let U_P5 := Proj.basicOpen ℬ (MvPolynomial.X i);
    let W := p2 ⁻¹ᵁ U_P5;
    let U : Y.Opens := p_proj ⁻¹ᵁ U_P5;
    let AwayK := HomogeneousLocalization.Away ℬ_K (MvPolynomial.X i);
    let memX_K : (MvPolynomial.X (R := K) i) ∈ ℬ_K 1 := MvPolynomial.isHomogeneous_X K i;
    let memX_C : (MvPolynomial.X (R := ℂ) i) ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ i;
    let memS1 (ψ : Vdual) : SymmetricAlgebra.ι ℂ Vdual ψ ∈ 𝒜 1 :=
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ;
    let eval_form (ψ : Vdual) := ((ModuleCat.extendScalars a).map (ModuleCat.ofHom ψ)) F_y;
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3};
    letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype;
    let O1_y := (Scheme.Modules.pullback r_y).obj O1;
    let O1_base := (Scheme.Modules.pullback p_base).obj O1_y;
    let O3_proj := (Scheme.Modules.pullback p_proj).obj O3;
    let A : Y.Modules := (Scheme.Modules.pullback p_fiber).obj ((Scheme.Modules.pullback p1).obj O1);
    let B : Y.Modules := (Scheme.Modules.pullback p_fiber).obj ((Scheme.Modules.pullback p2).obj O3);
    let eval_sec := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section»;
    let σ_y := (((Scheme.Modules.pullbackPushforwardAdjunction p_fiber).unit.app eval_sec.1).app ⊤ eval_sec.2);
    ((F_y ≠ 0 ∧ ∀ (ψ ψ₀ : Vdual)
        (hy : y ∈ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)),
        eval_form ψ =
          ((PV.left.evaluation (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)) y hy).hom
            ((Proj.awayToSection 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)).hom
              (HomogeneousLocalization.Away.mk 𝒜 (memS1 ψ₀) 1
                (SymmetricAlgebra.ι ℂ Vdual ψ) (memS1 ψ)))) •
          eval_form ψ₀) →
      (F_y ∈ LinearMap.range (HodgeAtoms.residueCubicCoefficientMap y) ∧
        ∃ u : Kˣ, HodgeAtoms.residueCubicCoefficientMap y (e.dualBasis ()) = (u : K) • F_y)) ∧
    (((Scheme.Modules.pushforward p_fiber).obj ((Scheme.Modules.pullback p_fiber).obj eval_sec.1)).presheaf.map
      (homOfLE le_top : W ⟶ ⊤).op σ_y =
    (((Scheme.Modules.pullbackPushforwardAdjunction p_fiber).unit.app eval_sec.1).app W)
      (eval_sec.1.presheaf.map (homOfLE le_top : W ⟶ ⊤).op eval_sec.2) ∧
    ∃ (φ : AwayK →+* ↥(Y.presheaf.obj (Opposite.op U))),
      (∀ b : K,
        φ (((fromZeroRingHom ℬ_K (.powers (MvPolynomial.X i))).comp (algebraMap K (ℬ_K 0))) b) =
          Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
            (p_base.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv b))) ∧
      (∀ j : Fin 6,
        φ (HomogeneousLocalization.Away.mk ℬ_K memX_K 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X K j)) =
          p_proj.app U_P5 ((Proj.awayToSection ℬ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk ℬ memX_C 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)))) ∧
      (∀ (d : Fin 6 →₀ ℕ) (hd : d.degree = 3),
        φ (HomogeneousLocalization.Away.mk ℬ_K memX_K 3 (MvPolynomial.monomial d (1 : K)) (MvPolynomial.isHomogeneous_monomial (1 : K) hd)) =
          p_proj.app U_P5 ((Proj.awayToSection ℬ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk ℬ memX_C 3 (MvPolynomial.monomial d (1 : ℂ)) (MvPolynomial.isHomogeneous_monomial (1 : ℂ) hd)))) ∧
      ∃ (F : MvPolynomial (Fin 6) K)
        (hF : F ∈ ℬ_K 3)
        (c : AwayK),
        (∀ d : Fin 6 →₀ ℕ, d.degree = 3 →
          (MvPolynomial.lcoeff _ d) F =
            e.dualBasis ()
              ((((Scheme.Modules.pullbackPushforwardAdjunction r_y).unit.app O1).app ⊤)
              (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ 𝒜 (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) _ 1 rfl ⊤
                ⟨SymmetricAlgebra.ι ℂ Vdual ((MvPolynomial.lcoeff ℂ d).comp (Submodule.subtype _)),
                  memS1 ((MvPolynomial.lcoeff ℂ d).comp (Submodule.subtype _))⟩))) ∧
        (HodgeAtoms.residueCubicCoefficientMap y (e.dualBasis ()) =
          ∑ d : E,
            ((MvPolynomial.lcoeff _ d.1) F) ⊗ₜ[ℂ, a]
              (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V)) ∧
        c = HomogeneousLocalization.Away.mk ℬ_K memX_K 3 F hF ∧
        c.val = Localization.mk F (⟨(MvPolynomial.X i) ^ 3, ⟨3, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X i)) ∧
        ((((Scheme.Modules.pushforward p_fiber).obj ((Scheme.Modules.pullback p_fiber).obj eval_sec.1)).presheaf.map
          (homOfLE le_top : W ⟶ ⊤).op σ_y) =
          φ c • (
            let sA : Γ(A, U) := (((((Scheme.Modules.pullbackComp p_base r_y).app O1) ≪≫
              ((Scheme.Modules.pullbackCongr CategoryTheory.Limits.pullback.condition).app O1) ≪≫
              ((Scheme.Modules.pullbackComp p_fiber p1).app O1).symm) :
              O1_base ≅ A).hom.app U
              ((O1_base.presheaf.map
                (homOfLE (fun _ _ => trivial : U ≤ p_base ⁻¹ᵁ ⊤)).op
                (((Scheme.Modules.pullbackPushforwardAdjunction p_base).unit.app O1_y).app ⊤ (e ()) :
                  Γ(O1_base, p_base ⁻¹ᵁ ⊤)))));
            let tB : Γ(B, U) := ((((Scheme.Modules.pullbackComp p_fiber p2).app O3) :
              B ≅ O3_proj).symm.hom.app U
              ((O3_proj.presheaf.map
                (homOfLE (fun _ _ => trivial : U ≤ p_proj ⁻¹ᵁ ⊤)).op
                (((Scheme.Modules.pullbackPushforwardAdjunction p_proj).unit.app O3).app ⊤
                  (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra _ 3 rfl ⊤
                    ⟨MvPolynomial.X i ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩) :
                  Γ(O3_proj, p_proj ⁻¹ᵁ ⊤)))));
            let P : PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) :=
              (CategoryTheory.MonoidalCategory.tensorObj
                (show PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from A.val)
                (show PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from B.val));
            let h : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P = TauCeti.SheafOfModules.tensorProduct Y.sheaf A B := by
              have e := TauCeti.SheafOfModules.tensorProduct_val Y.sheaf A B;
              revert e; generalize TauCeti.SheafOfModules.tensorProduct Y.sheaf A B = T;
              obtain ⟨_, _⟩ := T; intro e; cases e; rfl;
            ((Classical.choose («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
              p_fiber ((Scheme.Modules.pullback p1).obj O1) ((Scheme.Modules.pullback p2).obj O3))).inv.app U
              (Scheme.Modules.Hom.app (X := Y) (eqToHom h) U
                (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P).app (Opposite.op U)
                  (sA ⊗ₜ[Γ(Y, U)] tB)))))) ∧
        F = ∑ d ∈ F.support, (MvPolynomial.lcoeff _ d) F • MvPolynomial.monomial d 1 ∧
        -- (4) multiplication by the local section `σ_y|_U` is injective exactly when
        -- multiplication by `c = F / x_i^3` on the chart ring is injective
        (Function.Injective (fun g : ↥(Y.presheaf.obj (Opposite.op U)) =>
            g • (show Γ((Scheme.Modules.pullback p_fiber).obj eval_sec.1, U) from
              ((Scheme.Modules.pushforward p_fiber).obj
                ((Scheme.Modules.pullback p_fiber).obj eval_sec.1)).presheaf.map
                  (homOfLE le_top : W ⟶ ⊤).op σ_y)) ↔
          Function.Injective (fun g : AwayK => c * g))) := by
  classical
  intro PV K r_y a V Vdual 𝒜 ℬ ℬ_K O1 O3 P5 p1 p2 Y p_base p_fiber p_proj
    U_P5 W U AwayK memX_K memX_C memS1 eval_form E O1_y O1_base O3_proj A B
    eval_sec σ_y
  let _ : Module ℂ K := Module.compHom K a
  let _ : Algebra ℂ K := a.toAlgebra
  let _ : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  have hchart := «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart» y e i
  obtain ⟨hres_c, φ, hscalar, hvariable, hmonomial, F, hF, c, hcoeff, hcval_c, hσ, hexpand⟩ :=
    hchart
  have hQ_eq : HodgeAtoms.residueCubicCoefficientMap y (e.dualBasis ()) =
      ∑ d : E, ((MvPolynomial.lcoeff _ d.1) F) ⊗ₜ[ℂ, a]
        (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V) := by
    have hQ : HodgeAtoms.residueCubicCoefficientMap y (e.dualBasis ()) =
        ∑ d : E, e.dualBasis ()
          ((((Scheme.Modules.pullbackPushforwardAdjunction r_y).unit.app O1).app ⊤)
            (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ 𝒜
              (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) _ 1 rfl ⊤
              ⟨SymmetricAlgebra.ι ℂ Vdual ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)),
                memS1 ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _))⟩)) ⊗ₜ[ℂ, a]
          (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V) := rfl
    rw [hQ]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hcoeff d.1 d.2]
  have hceq : c = HomogeneousLocalization.Away.mk ℬ_K memX_K 3 F hF := by
    apply HomogeneousLocalization.val_injective
    rw [hcval_c]
    rfl
  refine ⟨?_, hres_c, φ, hscalar, hvariable, hmonomial, F, hF, c, hcoeff, hQ_eq, hceq, hcval_c, hσ, hexpand, ?_⟩
  · intro h
    obtain ⟨hF0, hratio⟩ := h
    obtain ⟨c₀, hc₀⟩ := fiberSectionChartFormula_range_from_ratios y F_y e hratio
    have hrange : F_y ∈ LinearMap.range (HodgeAtoms.residueCubicCoefficientMap y) := by
      refine ⟨c₀ • e.dualBasis (), ?_⟩
      rw [map_smul]
      exact hc₀.symm
    have hF' : (⟨F_y, hrange⟩ : LinearMap.range (HodgeAtoms.residueCubicCoefficientMap y)) ≠ 0 := by
      intro hz
      apply hF0
      simpa using congrArg Subtype.val hz
    exact ⟨hrange, residueCubicBasisScalar y e ⟨F_y, hrange⟩ hF',
      residueCubicCoefficientMap_dual_fiber_formula y e ⟨F_y, hrange⟩ hF'⟩
  · have hF_ne : (⟨F, hF⟩ : ↥(ℬ_K 3)) ≠ 0 := by
      intro hF0
      have hF0' : F = 0 := congrArg Subtype.val hF0
      have hQe0 : HodgeAtoms.residueCubicCoefficientMap y (e.dualBasis ()) = 0 := by
        rw [hQ_eq, hF0']
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [map_zero]
        exact TensorProduct.zero_tmul _ _
      have he0 : e.dualBasis () = 0 :=
        residueCubicCoefficientMap_injective y (hQe0.trans (map_zero _).symm)
      have h10 : (1 : K) = 0 := by
        have := congrArg (fun f : Module.Dual K _ => f (e ())) he0
        simp at this
      exact one_ne_zero h10
    have hc_inj : Function.Injective (fun g : AwayK => c * g) := by
      rw [hceq]
      exact «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.chart_multiplication_injective» K ⟨F, hF⟩ hF_ne i
    have hφ_bi : Function.Bijective φ :=
      fiberSectionChartFormula_chart_ring_bijective y i φ hscalar hvariable
    have htransfer {M : Type} [AddCommMonoid M] [Module Γ(Y, U) M] (s t : M)
        (hs : s = φ c • t) (ht : Function.Injective (fun g : Γ(Y, U) => g • t)) :
        Function.Injective (fun g : Γ(Y, U) => g • s) := by
      subst s
      intro g₁ g₂ hg
      have hmul : g₁ * φ c = g₂ * φ c :=
        ht ((mul_smul g₁ (φ c) t).trans (hg.trans (mul_smul g₂ (φ c) t).symm))
      obtain ⟨a₁, rfl⟩ := hφ_bi.2 g₁
      obtain ⟨a₂, rfl⟩ := hφ_bi.2 g₂
      have hmap : φ (c * a₁) = φ (c * a₂) := calc
        φ (c * a₁) = φ a₁ * φ c := (map_mul φ c a₁).trans (mul_comm _ _)
        _ = φ a₂ * φ c := hmul
        _ = φ (c * a₂) := (mul_comm _ _).trans (map_mul φ c a₂).symm
      exact congrArg φ (hc_inj (hφ_bi.1 hmap))
    refine iff_of_true ?_ hc_inj
    exact htransfer _ _ hσ (fiberSectionChartFormula_chart_generator_injective y e i)

end HodgeAtoms
