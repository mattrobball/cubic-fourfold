module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart.coefficient_polynomial
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart_coordinate
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Assemble the chart formula from the coefficient polynomial and the coordinates
of its individual evaluation summands. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart»
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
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
    (i : Fin 6)
    : let PV := «def.parameter_space_of_cubics.projective_space_of_forms»;
      let K := PV.left.residueField y;
      let P5 := @relativeProjOverComplex ℂ _ (MvPolynomial (Fin 6) ℂ) _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra;
      let Y := CategoryTheory.Limits.pullback (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom);
      let p_base : Y ⟶ Spec (CommRingCat.of K) := CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom);
      let p_proj : Y ⟶ P5.left := (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom);
      let U_P5 := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i);
      let U : Y.Opens := p_proj ⁻¹ᵁ U_P5;
      let AwayK := HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) K) (MvPolynomial.X i);
      let _AwayC := HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i);
      let memX_K : (MvPolynomial.X (R := K) i) ∈ MvPolynomial.homogeneousSubmodule (Fin 6) K 1 := MvPolynomial.isHomogeneous_X K i;
      let memX_C : (MvPolynomial.X (R := ℂ) i) ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 := MvPolynomial.isHomogeneous_X ℂ i;
      let σ_y :=
            (((Scheme.Modules.pullbackPushforwardAdjunction
              (CategoryTheory.Limits.pullback.snd
                (PV.left.fromSpecResidueField y)
                (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).unit.app
              («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1)).app ⊤
            («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2));

    ((Scheme.Modules.pushforward (CategoryTheory.Limits.pullback.snd
      (PV.left.fromSpecResidueField y)
      (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj
      ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd
        (PV.left.fromSpecResidueField y)
        (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1)).presheaf.map
      (homOfLE le_top : (CategoryTheory.Limits.pullback.snd PV.hom P5.hom) ⁻¹ᵁ U_P5 ⟶ ⊤).op σ_y =
    (((Scheme.Modules.pullbackPushforwardAdjunction
      (CategoryTheory.Limits.pullback.snd
        (PV.left.fromSpecResidueField y)
        (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).unit.app
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1)).app
      ((CategoryTheory.Limits.pullback.snd PV.hom P5.hom) ⁻¹ᵁ U_P5))
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1.presheaf.map
        (homOfLE le_top : (CategoryTheory.Limits.pullback.snd PV.hom P5.hom) ⁻¹ᵁ U_P5 ⟶ ⊤).op
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2) ∧

    ∃ (φ : AwayK →+* ↥(Y.presheaf.obj (Opposite.op U))),
      (∀ a : K, φ (((fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 6) K) (.powers (MvPolynomial.X i))).comp (algebraMap K ((MvPolynomial.homogeneousSubmodule (Fin 6) K) 0))) a) =
        Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (p_base.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a))) ∧
      (∀ j : Fin 6,
        φ (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) K) memX_K 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X K j)) =
        p_proj.app U_P5 ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)).hom
          (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) memX_C 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)))) ∧
      (∀ (d : Fin 6 →₀ ℕ) (hd : d.degree = 3),
        φ (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) K) memX_K 3 (MvPolynomial.monomial d (1 : K)) (MvPolynomial.isHomogeneous_monomial (1 : K) hd)) =
        p_proj.app U_P5 ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)).hom
          (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) memX_C 3 (MvPolynomial.monomial d (1 : ℂ)) (MvPolynomial.isHomogeneous_monomial (1 : ℂ) hd)))) ∧
      ∃ (F : MvPolynomial (Fin 6) K)
        (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) K 3)
        (c : AwayK),
        (∀ d : Fin 6 →₀ ℕ, d.degree = 3 →
          (MvPolynomial.lcoeff _ d) F =
            e.dualBasis ()
              ((((Scheme.Modules.pullbackPushforwardAdjunction
                (PV.left.fromSpecResidueField y)).unit.app
                (@Proj.twistingSheaf _ _ _ _ _
                  (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
                  (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)).app ⊤)
              (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _
                (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                  ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
                (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                  ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) _ 1 rfl ⊤
                ⟨SymmetricAlgebra.ι ℂ
                  ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)
                  ((MvPolynomial.lcoeff ℂ d).comp (Submodule.subtype _)), by
                  change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ
                    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) ^ (1 : ℕ)
                  rw [pow_one]
                  exact LinearMap.mem_range_self _ _⟩))) ∧
        c.val = Localization.mk F ⟨(MvPolynomial.X i) ^ 3, by use 3⟩ ∧
        ((((Scheme.Modules.pushforward (CategoryTheory.Limits.pullback.snd
          (PV.left.fromSpecResidueField y)
          (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj
          ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd
            (PV.left.fromSpecResidueField y)
            (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj
            «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1)).presheaf.map
          (homOfLE le_top : (CategoryTheory.Limits.pullback.snd PV.hom P5.hom) ⁻¹ᵁ U_P5 ⟶ ⊤).op σ_y) =
          φ c • (let A := (show Y.Modules from ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)))); let B := (show Y.Modules from ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd PV.hom P5.hom)).obj (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3)))); let sA := (show Γ(A, U) from (((((Scheme.Modules.pullbackComp (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) (PV.left.fromSpecResidueField y)).app (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)) ≪≫ ((Scheme.Modules.pullbackCongr CategoryTheory.Limits.pullback.condition).app (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)) ≪≫ ((Scheme.Modules.pullbackComp (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)).app (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)).symm) : ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (PV.left.fromSpecResidueField y)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))) ≅ ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)))).hom.app U (((((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (PV.left.fromSpecResidueField y)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)))).presheaf.map (homOfLE (by simp [U] : U ≤ (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ⁻¹ᵁ ⊤)).op (((Scheme.Modules.pullbackPushforwardAdjunction (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).unit.app ((Scheme.Modules.pullback (PV.left.fromSpecResidueField y)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))).app ⊤ (e ()) : Γ(((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (PV.left.fromSpecResidueField y)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))), (CategoryTheory.Limits.pullback.fst (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ⁻¹ᵁ ⊤)))))); let tB := (show Γ(B, U) from ((((Scheme.Modules.pullbackComp (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) (CategoryTheory.Limits.pullback.snd PV.hom P5.hom)).app (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3)) : ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom))).obj ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd PV.hom P5.hom)).obj (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3))) ≅ ((Scheme.Modules.pullback ((CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom))).obj (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3))).symm.hom.app U (((((Scheme.Modules.pullback ((CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom))).obj (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3))).presheaf.map (homOfLE (by simp [U] : U ≤ ((CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom)) ⁻¹ᵁ ⊤)).op (((Scheme.Modules.pullbackPushforwardAdjunction ((CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom))).unit.app (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3)).app ⊤ (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra _ 3 rfl ⊤ ⟨MvPolynomial.X i ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩) : Γ(((Scheme.Modules.pullback ((CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom))).obj (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3)), ((CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ≫ (CategoryTheory.Limits.pullback.snd PV.hom P5.hom)) ⁻¹ᵁ ⊤)))))); let P : PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) := (CategoryTheory.MonoidalCategory.tensorObj (show PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from A.val) (show PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from B.val)); let h := (show (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P = TauCeti.SheafOfModules.tensorProduct Y.sheaf A B from by have e := TauCeti.SheafOfModules.tensorProduct_val Y.sheaf A B; revert e; generalize TauCeti.SheafOfModules.tensorProduct Y.sheaf A B = T; obtain ⟨_, _⟩ := T; intro e; cases e; rfl); ((Classical.choose («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor» (CategoryTheory.Limits.pullback.snd (PV.left.fromSpecResidueField y) (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)) ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst PV.hom P5.hom)).obj (@Proj.twistingSheaf _ _ _ _ _ (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)) ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd PV.hom P5.hom)).obj (@Proj.twistingSheaf _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) MvPolynomial.gradedAlgebra 3)))).inv.app U (Scheme.Modules.Hom.app (X := Y) (eqToHom h) U (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P).app (Opposite.op U) (sA ⊗ₜ[Γ(Y, U)] tB)))))) ∧
        F = ∑ d ∈ F.support, (MvPolynomial.lcoeff _ d) F • MvPolynomial.monomial d 1 := by
  classical
  intro PV K P5 Y p_base p_proj U_P5 U AwayK AwayC memX_K memX_C σ_y
  let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section»
  let g := Limits.pullback.snd (PV.left.fromSpecResidueField y) (Limits.pullback.fst PV.hom P5.hom)
  let η := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app σ.1
  let W := Limits.pullback.snd PV.hom P5.hom ⁻¹ᵁ U_P5
  have hres :
      ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pullback g).obj σ.1)).presheaf.map
        (homOfLE le_top : W ⟶ ⊤).op σ_y =
      η.app W (σ.1.presheaf.map (homOfLE le_top : W ⟶ ⊤).op σ.2) := by
    exact (ConcreteCategory.congr_hom
      (η.mapPresheaf.naturality (homOfLE le_top : W ⟶ ⊤).op) σ.2).symm
  have hp := coefficientPolynomial K 3 (fun d =>
            e.dualBasis ()
              ((((Scheme.Modules.pullbackPushforwardAdjunction
                (PV.left.fromSpecResidueField y)).unit.app
                (@Proj.twistingSheaf _ _ _ _ _
                  (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
                  (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)).app ⊤)
              (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _
                (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                  ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
                (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                  ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) _ 1 rfl ⊤
                ⟨SymmetricAlgebra.ι ℂ
                  ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)
                  ((MvPolynomial.lcoeff ℂ d).comp (Submodule.subtype _)), by
                  change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ
                    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) ^ (1 : ℕ)
                  rw [pow_one]
                  exact LinearMap.mem_range_self _ _⟩)) )
  obtain ⟨F, hF, hcoeff⟩ := hp
  let c : AwayK := Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) K) memX_K 3 F hF
  have hc : c.val = Localization.mk F ⟨(MvPolynomial.X i) ^ 3, by use 3⟩ := rfl
  have hexpand : F = ∑ d ∈ F.support, (MvPolynomial.lcoeff _ d) F • MvPolynomial.monomial d 1 := by
    simpa only [MvPolynomial.lcoeff_apply, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      using F.as_sum
  let R := Γ(Y, U)
  let 𝒜K := MvPolynomial.homogeneousSubmodule (Fin 6) K
  let 𝒜C := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let base : K →+* R :=
    (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      ((p_base.app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
  let chart : AwayC →+* R :=
    (p_proj.app U_P5).hom.comp (Proj.awayToSection 𝒜C (MvPolynomial.X i)).hom
  let x (j : Fin 6) : AwayC :=
    Away.mk 𝒜C memX_C 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)
  let den : Submonoid.powers (MvPolynomial.X (R := ℂ) i) :=
    ⟨MvPolynomial.X i, Submonoid.mem_powers _⟩
  have hxval (j : Fin 6) : (x j).val = Localization.mk (MvPolynomial.X j) den :=
    (Away.val_mk 𝒜C 1 memX_C _ _).trans
      (congrArg (Localization.mk _) (Subtype.ext (pow_one _)))
  have hxi : x i = 1 := by
    apply HomogeneousLocalization.val_injective
    exact (hxval i).trans ((Localization.mk_self den).trans HomogeneousLocalization.val_one.symm)
  let eval : MvPolynomial (Fin 6) K →+* R := MvPolynomial.eval₂Hom base (chart ∘ x)
  have hevali : eval (MvPolynomial.X i) = 1 := by
    simp [eval, Function.comp_apply, hxi]
  have hunit : IsUnit (eval (MvPolynomial.X i)) := hevali.symm ▸ isUnit_one
  let φ : AwayK →+* R := Away.lift 𝒜K eval hunit
  have hlift (n : ℕ) (p : MvPolynomial (Fin 6) K) (hp : p ∈ 𝒜K (n • 1)) :
      φ (Away.mk 𝒜K memX_K n p hp) = eval p := by
    have hu : hunit.unit = 1 := Units.ext (hunit.unit_spec.trans hevali)
    rw [show φ = Away.lift 𝒜K eval hunit from rfl, Away.lift_mk, hu]
    simp
  have hscalar (a : K) :
      φ ((fromZeroRingHom 𝒜K (.powers (MvPolynomial.X i))).comp (algebraMap K (𝒜K 0)) a) =
      base a := by
    rw [RingHom.comp_apply, ← HomogeneousLocalization.algebraMap_eq]
    change Away.lift 𝒜K eval hunit (algebraMap (𝒜K 0) _ (algebraMap K (𝒜K 0) a)) = _
    rw [Away.lift_algebraMap]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hvariable (j : Fin 6) :
      φ (Away.mk 𝒜K memX_K 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X K j)) =
        chart (x j) :=
    (hlift _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have hmonomial (d : Fin 6 →₀ ℕ) (hd : d.degree = 3) :
      φ (Away.mk 𝒜K memX_K 3 (MvPolynomial.monomial d (1 : K))
        (MvPolynomial.isHomogeneous_monomial 1 hd)) =
      chart (Away.mk 𝒜C memX_C 3 (MvPolynomial.monomial d (1 : ℂ))
        (MvPolynomial.isHomogeneous_monomial 1 hd)) := by
    refine (hlift 3 _ _).trans ?_
    change MvPolynomial.eval₂Hom base (chart ∘ x) _ = chart _
    rw [MvPolynomial.eval₂Hom_monomial, map_one, one_mul]
    simp only [Finsupp.prod, Function.comp_apply, ← map_pow, ← map_prod]
    apply congrArg chart
    apply HomogeneousLocalization.val_injective
    change (∏ j ∈ d.support, (x j) ^ d j).val = _
    refine Eq.trans ?_ (Away.val_mk 𝒜C 3 memX_C _ _).symm
    simp only [← HomogeneousLocalization.algebraMap_apply, map_prod, map_pow]
    simp only [HomogeneousLocalization.algebraMap_apply, hxval]
    rw [MvPolynomial.monic_monomial_eq, Finsupp.prod]
    simp only [Localization.mk_pow, Localization.mk_prod, Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_apply, hd]
    rfl
  let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
  let : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  let a (d : Fin 6 →₀ ℕ) : K := (MvPolynomial.lcoeff K d) F
  let m (d : E) : AwayC := Away.mk 𝒜C memX_C 3 (MvPolynomial.monomial d.1 1)
    (MvPolynomial.isHomogeneous_monomial 1 d.2)
  have hFsum : F = ∑ d : E, MvPolynomial.monomial d.1 (a d.1) := by
    let D := Finset.univ.map (Function.Embedding.subtype (fun d : Fin 6 →₀ ℕ => d.degree = 3))
    have hD (d : Fin 6 →₀ ℕ) : d ∈ D ↔ d.degree = 3 := by
      simp [D]
    calc
      F = ∑ d ∈ F.support, MvPolynomial.monomial d (a d) := F.as_sum
      _ = ∑ d ∈ D, MvPolynomial.monomial d (a d) := by
        refine Finset.sum_subset (fun d hd => (hD d).2 ?_) (fun d _ hd => ?_)
        · simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hF (MvPolynomial.mem_support_iff.mp hd)
        · have hz : F.coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hd
          simp [a, hz]
      _ = ∑ d : E, MvPolynomial.monomial d.1 (a d.1) := Finset.sum_subtype D hD _
  have hcoord : φ c = ∑ d : E, base (a d.1) * chart (m d) := by
    calc
      φ c = eval F := hlift 3 _ _
      _ = ∑ d : E, eval (MvPolynomial.monomial d.1 (a d.1)) := by
        exact (congrArg eval hFsum).trans (map_sum _ _ _)
      _ = ∑ d : E, base (a d.1) * chart (m d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have h := (hlift 3 (MvPolynomial.monomial d.1 (1 : K))
          (MvPolynomial.isHomogeneous_monomial 1 d.2)).symm.trans (hmonomial d.1 d.2)
        rw [show MvPolynomial.monomial d.1 (a d.1) =
          MvPolynomial.C (a d.1) * MvPolynomial.monomial d.1 1 by
            rw [MvPolynomial.C_mul_monomial, mul_one], map_mul]
        exact congrArg₂ (· * ·) (MvPolynomial.eval₂Hom_C _ _ _) h

  let P := Limits.pullback PV.hom P5.hom
  let p1 : P ⟶ PV.left := Limits.pullback.fst PV.hom P5.hom
  let p2 : P ⟶ P5.left := Limits.pullback.snd PV.hom P5.hom
  let ySpec := PV.left.fromSpecResidueField y
  let S := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
    ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)
  let L := Proj.twistingSheaf S 1
  let M := Proj.twistingSheaf 𝒜C 3
  let pull {X Z : Scheme} (f : Z ⟶ X) (N : X.Modules) (V : X.Opens) :
      Γ(N, V) ⟶ Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ V) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
  let Lp := (Scheme.Modules.pullback p1).obj L
  let Mp := (Scheme.Modules.pullback p2).obj M
  let Ly := (Scheme.Modules.pullback g).obj Lp
  let My := (Scheme.Modules.pullback g).obj Mp
  let T := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» P Lp Mp
  let Ty := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y Ly My
  have θdata := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor» g Lp Mp
  let θ := Classical.choose θdata
  let lc (d : E) : Γ(L, ⊤) :=
    Proj.toTwistingSheaf S (j := 1) rfl ⊤
      ⟨SymmetricAlgebra.ι ℂ _ ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)), by
        change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ _) ^ (1 : ℕ)
        rw [pow_one]
        exact LinearMap.mem_range_self _ _⟩
  let mc (d : E) : Γ(M, ⊤) :=
    Proj.toTwistingSheaf 𝒜C (j := 3) rfl ⊤
      ⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩
  have hmap : ∀ d : E, (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d.1).toLinearMap =
      (MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _) := by
    intro d
    apply LinearMap.ext
    intro p
    exact TauCeti.homogeneousCoeffCLM_apply d.1 p
  let lcC (d : E) : Γ(L, ⊤) :=
    Proj.toTwistingSheaf S (j := 1) rfl ⊤
      ⟨SymmetricAlgebra.ι ℂ _ ((TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d.1).toLinearMap), by
        change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ _) ^ (1 : ℕ)
        rw [pow_one]
        exact LinearMap.mem_range_self _ _⟩
  have hlc_eq : ∀ d : E, lcC d = lc d := by
    intro d
    unfold lcC lc
    rw [hmap d]
  have hσsum : σ.2 = ∑ d : E, T.2 ⊤ (pull p1 L ⊤ (lc d)) (pull p2 M ⊤ (mc d)) := by
    have hσsumC : σ.2 = ∑ d : E, T.2 ⊤ (pull p1 L ⊤ (lcC d)) (pull p2 M ⊤ (mc d)) := rfl
    rw [hσsumC]
    apply Finset.sum_congr rfl
    intro d _
    rw [hlc_eq d]
  let res {X : Scheme} (N : X.Modules) {V V' : X.Opens} (h : V ≤ V') :=
    N.presheaf.map (homOfLE h).op
  let L₀ := (Scheme.Modules.pullback ySpec).obj L
  let Lb := (Scheme.Modules.pullback p_base).obj L₀
  let Me := (Scheme.Modules.pullback p_proj).obj M
  let ι₁ := (Scheme.Modules.pullbackComp p_base ySpec).app L ≪≫
    (Scheme.Modules.pullbackCongr (show p_base ≫ ySpec = g ≫ p1 from
      Limits.pullback.condition)).app L ≪≫ ((Scheme.Modules.pullbackComp g p1).app L).symm
  let ι₂ := ((Scheme.Modules.pullbackComp g p2).app M).symm
  let gen : Γ(M, ⊤) := Proj.toTwistingSheaf 𝒜C (j := 3) rfl ⊤
    ⟨MvPolynomial.X i ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩
  let sA : Γ(Ly, U) := ι₁.hom.app U (res Lb le_top (pull p_base L₀ ⊤ (e ())))
  let tB : Γ(My, U) := ι₂.hom.app U (res Me le_top (pull p_proj M ⊤ gen))
  refine ⟨hres, φ, hscalar, hvariable, hmonomial, F, hF, c, hcoeff, hc, ?_, hexpand⟩
  change res ((Scheme.Modules.pullback g).obj T.1) le_top σ_y =
    φ c • θ.inv.app U (Ty.2 U sA tB)
  have hcancel :
      θ.hom.app U (θ.inv.app U (Ty.2 U sA tB)) = Ty.2 U sA tB :=
    congrArg (fun u : Ty.1 ⟶ Ty.1 => u.app U (Ty.2 U sA tB)) θ.inv_hom_id
  apply (ConcreteCategory.bijective_of_isIso (θ.hom.app U)).injective
  rw [Scheme.Modules.Hom.app_smul, hcancel, hcoord, Finset.sum_smul]
  let f : Γ(T.1, ⊤) ⟶ Γ(Ty.1, U) :=
    pull g T.1 ⊤ ≫ res ((Scheme.Modules.pullback g).obj T.1) (le_top : U ≤ ⊤) ≫ θ.hom.app U
  change f σ.2 = _
  rw [hσsum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let a_d := e.dualBasis () (pull ySpec L ⊤ (lc d))
  have hcoeff_d : a d.1 = a_d := hcoeff d.1 d.2
  let scalar := ((fromZeroRingHom 𝒜K (.powers (MvPolynomial.X i))).comp
    (algebraMap K (𝒜K 0))) a_d
  let monomial := Away.mk 𝒜K memX_K 3 (MvPolynomial.monomial d.1 (1 : K))
    (MvPolynomial.isHomogeneous_monomial 1 d.2)
  calc
    f (T.2 ⊤ (pull p1 L ⊤ (lc d)) (pull p2 M ⊤ (mc d))) =
        φ (scalar * monomial) • Ty.2 U sA tB :=
      «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart_coordinate»
        y e i d φ (hscalar a_d) (hmonomial d.1 d.2)
    _ = (base (a d.1) * chart (m d)) • Ty.2 U sA tB := by
      rw [map_mul, hscalar a_d, hmonomial d.1 d.2, hcoeff_d]
