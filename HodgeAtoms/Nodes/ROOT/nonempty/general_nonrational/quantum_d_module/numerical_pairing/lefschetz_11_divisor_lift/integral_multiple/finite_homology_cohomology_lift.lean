module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.Algebra.Module.LocalizedModule.Lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.singular_homology_rationalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.finite_homology_integral_pairing
import Mathlib.RingTheory.Flat.Localization

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "finite_homology_cohomology_lift"]
theorem exists_integralMultiple_singularCohomology_of_finite_homology
    (T : Type) [TopologicalSpace T] (k : ℕ)
    (hT : Module.Finite ℤ
      ↑(AlgebraicTopology.Singular.Homology ℤ (TopCat.of T) k))
    (y : (TopCat.of T).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :
    ∃ m : ℕ, 0 < m ∧ ∃ x : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of T) k,
      (integralCoefficientMap (TopCat.of T) k).hom
        ((cochainModelComparison ℤ (TopCat.of T) k).hom x) = (m : ℚ) • y := by
  let res := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let HZ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).obj
    (TopCat.of T)
  let HQ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj R).obj
    (TopCat.of T)
  let coeff : Z ⟶ res.obj R :=
    ModuleCat.ofHom
      ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
        ULift.moduleEquiv.toLinearMap)
  let h : (↑HZ) →ₗ[ℤ] ↑(res.obj HQ) :=
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map coeff).app
        (TopCat.of T)) ≫
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso res R k).inv.app
        (TopCat.of T)).hom
  let coeffBaseChange : Z ⟶ res.obj R :=
    letI : Module ℤ ℚ := Module.compHom ℚ (algebraMap ℤ ℚ)
    ModuleCat.ofHom ((Module.compHom.toLinearMap (algebraMap ℤ ℚ)).comp
      ULift.moduleEquiv.toLinearMap)
  let hBaseChange : (↑HZ) →ₗ[ℤ] ↑(res.obj HQ) :=
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map
          coeffBaseChange).app (TopCat.of T)) ≫
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso res R k).inv.app
        (TopCat.of T)).hom
  have coeffBaseChange_eq_coeff : coeffBaseChange = coeff := by
    ext z
    change (algebraMap ℤ ℚ) z.down = (Int.castRingHom ℚ) z.down
    rw [algebraMap_int_eq]
  have hBaseChange_eq_h : hBaseChange = h := by
    simp only [hBaseChange, h, coeffBaseChange_eq_coeff]
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let eIso : ModuleCat.of ℚ (TensorProduct ℤ ℚ (↑HZ)) ≅ HQ :=
    (ModuleCat.extendScalarsAlgebraMapIso HZ).symm ≪≫
      (TopCat.toSSet.obj (TopCat.of T)).homologyExtendScalarsIso (algebraMap ℤ ℚ) k
  let e : TensorProduct ℤ ℚ (↑HZ) ≃ₗ[ℚ] (↑HQ) :=
    eIso.toLinearEquiv
  have he' (q : ℚ) (z : ↑HZ) : e (q ⊗ₜ[ℤ] z) = q • h z := by
    have heBase : e (q ⊗ₜ[ℤ] z) = q • hBaseChange z := by
      convert (HodgeAtoms.singularHomologyRationalization (R := ℤ) (S := ℚ)
        (TopCat.of T) k) q z using 1
    rw [← hBaseChange_eq_h]
    exact heBase
  let hIso : HZ ≅ AlgebraicTopology.Singular.Homology ℤ (TopCat.of T) k :=
    TauCeti.uliftIntHomologyIso (TopCat.of T) k
  letI : Module.Finite ℤ (↑(AlgebraicTopology.Singular.Homology ℤ (TopCat.of T) k)) := hT
  letI : Module.Finite ℤ (↑HZ) := Module.Finite.equiv hIso.toLinearEquiv.symm
  let ψ : (↑HQ) →ₗ[ℚ] ℚ :=
    (TopCat.singularCohomologyDualEquiv (k := ℚ) (TopCat.of T) k) y
  let f : (↑HZ) →ₗ[ℤ] ℚ := (res.map (ModuleCat.ofHom ψ)).hom.comp h
  obtain ⟨m, hm, g, hden⟩ :
      ∃ m : ℕ, 0 < m ∧ ∃ g : (↑HZ) →ₗ[ℤ] ℤ, ∀ z : ↑HZ, (m : ℚ) * f z = (g z : ℚ) := by
    have : IsLocalizedModule (Submonoid.pos ℤ) ((Algebra.linearMap ℤ ℚ).restrictScalars ℤ) :=
      inferInstanceAs (IsLocalizedModule (Submonoid.pos ℤ) (Algebra.linearMap ℤ ℚ))
    obtain ⟨g, s, hgs⟩ := Module.Finite.exists_lift_of_isLocalizedModule_of_injective
      (Submonoid.pos ℤ) (g := Algebra.linearMap ℤ ℚ) Int.cast_injective f
    have hs : (0 : ℤ) < s := s.2
    refine ⟨(s : ℤ).toNat, by omega, g, fun z => ?_⟩
    have hz : ((g z : ℤ) : ℚ) = ((s : ℤ) : ℚ) * f z := by
      simpa [Submonoid.smul_def, zsmul_eq_mul] using LinearMap.congr_fun hgs z
    rw [hz]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hs.le
  obtain ⟨a, hpair⟩ := HodgeAtoms.exists_integral_cohomology_pairing
    (TopCat.of T) k g
  have hmap (x : ↑HQ) : (res.map (ModuleCat.ofHom ψ)).hom x = ψ x := by
    change res.map (ModuleCat.ofHom ψ) x = ψ x
    exact ModuleCat.restrictScalars.map_apply _ _ _
  have hfz (z : ↑HZ) : f z = ψ (h z) := by
    change (res.map (ModuleCat.ofHom ψ)).hom (h z) = ψ (h z)
    exact hmap (h z)
  have hden' (z : ↑HZ) : (m : ℚ) * ψ (h z) = (g z : ℚ) := by
    rw [← hfz z]
    exact hden z
  let ψA : (↑HQ) →ₗ[ℚ] ℚ :=
    (TopCat.singularCohomologyDualEquiv (k := ℚ) (TopCat.of T) k)
      ((integralCoefficientMap (TopCat.of T) k).hom a)
  have hcomp : ψA.comp e.toLinearMap = ((m : ℚ) • ψ).comp e.toLinearMap := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q z =>
        calc
          ψA (e (q ⊗ₜ[ℤ] z)) = q * (g z : ℚ) := by
            rw [he' q z]
            calc
              ψA (q • h z) = q * ψA (h z) := ψA.map_smul q (h z)
              _ = q * (g z : ℚ) := by rw [hpair z]
          _ = (m : ℚ) * (q * ψ (h z)) := by
            rw [← hden' z]
            ring
          _ = ((m : ℚ) • ψ) (e (q ⊗ₜ[ℤ] z)) := by
            rw [he' q z]
            have hψsmul : ψ (q • h z) = q * ψ (h z) :=
              ψ.map_smul q (h z)
            have hscaled : ((m : ℚ) • ψ) (q • h z) = (m : ℚ) * (q * ψ (h z)) := by
              calc
                ((m : ℚ) • ψ) (q • h z) = (m : ℚ) * ψ (q • h z) := rfl
                _ = (m : ℚ) * (q * ψ (h z)) := by rw [hψsmul]
            rw [hscaled]
    | add x y hx hy =>
        simp only [map_add]
        rw [hx, hy]
  have hdual : ψA = (m : ℚ) • ψ := by
    ext v
    have hv := congrArg (fun L : TensorProduct ℤ ℚ (↑HZ) →ₗ[ℚ] ℚ => L (e.symm v)) hcomp
    simpa using hv
  refine ⟨m, hm, (cochainModelComparison ℤ (TopCat.of T) k).inv.hom a, ?_⟩
  have hx :
      (cochainModelComparison ℤ (TopCat.of T) k).hom
        ((cochainModelComparison ℤ (TopCat.of T) k).inv.hom a) = a := by
    exact (cochainModelComparison ℤ (TopCat.of T) k).toLinearEquiv.apply_symm_apply a
  rw [hx]
  apply (TopCat.singularCohomologyDualEquiv (k := ℚ) (TopCat.of T) k).injective
  simpa [ψ, ψA] using hdual

end HodgeAtoms
