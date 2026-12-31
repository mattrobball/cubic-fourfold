module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
import all TauCeti.AlgebraicTopology.Singular.Coefficients.BaseChange
import all TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

@[expose] public section

open AlgebraicTopology CategoryTheory Limits Simplicial TauCeti
open scoped ChangeOfRings ContDiff Manifold TensorProduct

private theorem kronecker_complexification_tmul (X : TopCat) (k : ℕ)
    (c : ℂ) (a : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k)
    (v : ((singularHomologyFunctor (ModuleCat ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj X) :
    (X.singularKronecker ℂ k (HodgeAtoms.singularCohomologyComplexification X k
      (c ⊗ₜ[ℝ] a))).hom (X.singularHomologyBaseChangeEquiv ℝ ℂ k (1 ⊗ₜ[ℝ] v)) =
      c * ((X.singularKronecker (M := ModuleCat.of ℝ ℝ) ℝ k a).hom v : ℝ) := by
  let _ : Injective (ModuleCat.of ℝ ℝ) :=
    Module.injective_object_of_injective_module ℝ ℝ
      (inj := Module.injective_of_isSemisimpleRing ℝ ℝ)
  let _ : Injective (ModuleCat.of ℂ ℂ) :=
    Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  let κ := (X.singularKroneckerEquiv
    (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k).trans ModuleCat.homLinearEquiv
  let e := X.singularHomologyBaseChangeEquiv ℝ ℂ k
  rw [← X.singularKroneckerEquiv_apply (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k]
  change κ (HodgeAtoms.singularCohomologyComplexification X k (c ⊗ₜ[ℝ] a))
    (e (1 ⊗ₜ[ℝ] v)) = _
  unfold HodgeAtoms.singularCohomologyComplexification
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
    LinearMap.liftBaseChange_tmul]
  change κ (κ.symm _) (e (1 ⊗ₜ[ℝ] v)) = _
  rw [κ.apply_symm_apply]
  change (LinearMap.liftBaseChange ℂ _) (e.symm (e (1 ⊗ₜ[ℝ] v))) = _
  rw [e.symm_apply_apply, LinearMap.liftBaseChange_one_tmul, LinearEquiv.trans_apply,
    TopCat.singularKroneckerEquiv_apply]
  rfl

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem integrationCochain_mapCoeff_real {k : ℕ} (φ : SmoothForm I M ℂ k)
    (L : ℂ →L[ℝ] ℝ) :
    integrationCochain (R := ℝ) (RoughForm.mapCoeff L φ.val) =
      integrationCochain (R := ℝ) φ.val ≫ ModuleCat.ofHom L.toLinearMap := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let σ' : SmoothSimplex I M k := σ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ContinuousLinearMap.coe_coe]
  rw [integrationCochain_ιChainComplex (R := ℝ) _ σ' 1,
    integrationCochain_ιChainComplex (R := ℝ) _ σ' 1, one_smul, one_smul,
    SmoothSimplex.integral_def, SmoothSimplex.integral_def, mpullbackWithin_mapCoeff,
    ← L.integral_comp_comm (σ'.integrableOn_mpullbackWithin
      (φ.isSmoothForm.of_le (by simp)) σ'.extension_coe)]
  congr 1
  funext x
  exact RoughForm.mapCoeff_apply L _ x _

set_option backward.isDefEq.respectTransparency false in
/-- The complex comparison evaluates on the complexification of a real smooth singular
cycle by integrating the closed complex form over that cycle. -/
private theorem complexDeRhamComparison_period_real (k : ℕ) (φ : complexClosedForms I M k)
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).cycles k) :
    ((TopCat.of M).singularKronecker ℂ k
      (HodgeAtoms.complexDeRhamComparison I M k (complexDeRhamCohomology.mk I k φ))).hom
      ((TopCat.of M).singularHomologyBaseChangeEquiv ℝ ℂ k
        (1 ⊗ₜ[ℝ] (smoothSingularHomologyIso I M (ModuleCat.of ℝ ℝ) k).hom
          (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ k
            z))) =
      (integrationCochain (R := ℝ) φ.val.val).hom
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).iCycles k z) := by
  let X := TopCat.of M
  let v : ((singularHomologyFunctor (ModuleCat ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj X :=
    (smoothSingularHomologyIso I M (ModuleCat.of ℝ ℝ) k).hom
      (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ k z)
  have hg : HodgeAtoms.complexDeRhamComparison I M k (complexDeRhamCohomology.mk I k φ) =
      HodgeAtoms.singularCohomologyComplexification X k
        (1 ⊗ₜ[ℝ] deRhamHom I M k (deRhamCohomology.mk I k (complexClosedForms.re I φ))) +
      HodgeAtoms.singularCohomologyComplexification X k
        (Complex.I ⊗ₜ[ℝ] deRhamHom I M k (deRhamCohomology.mk I k (complexClosedForms.im I φ))) := by
    simp only [HodgeAtoms.complexDeRhamComparison, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      complexDeRhamCohomology.complexificationEquiv_symm_mk, map_add, LinearMap.baseChange_tmul, X]
  change (X.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k _).hom
    (X.singularHomologyBaseChangeEquiv ℝ ℂ k (1 ⊗ₜ[ℝ] v)) = _
  rw [hg]
  simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply]
  rw [kronecker_complexification_tmul X k (1 : ℂ) _ v,
    kronecker_complexification_tmul X k Complex.I _ v, one_mul]
  have hReal (f : closedForms I M k) :
      (X.singularKronecker ℝ k (deRhamHom I M k (deRhamCohomology.mk I k f))).hom v =
        (integrationCochain f.val.val).hom
          (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).iCycles k z) :=
    singularKronecker_deRhamHom_mk_apply I M k f z
  rw [hReal, hReal]
  simp only [complexClosedForms.coe_re, complexClosedForms.coe_im, SmoothForm.coe_mapCoeff,
    integrationCochain_mapCoeff_real, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

noncomputable section

local notation "R₀" => ModuleCat.of ℝ ℝ
local notation "C₀" => ModuleCat.of ℂ ℂ
private def extendChains (K : SSet) :
    ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).obj (K.chainComplex R₀) ≅ K.chainComplex C₀ :=
  (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) R₀).app K ≪≫
    ((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).mapIso
      (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm

private def castChains (K : SSet) (k : ℕ) (u : (K.chainComplex R₀).X k) :
    (K.chainComplex C₀).X k :=
  ((SSet.restrictScalarsChainMap (algebraMap ℝ ℂ)
    ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
      ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)) K).f k).hom u

private theorem castChains_add (K : SSet) (k : ℕ) (u v : (K.chainComplex R₀).X k) :
    castChains K k (u + v) = castChains K k u + castChains K k v := by
  simp only [castChains]
  exact map_add _ _ _

private theorem castChains_zero (K : SSet) (k : ℕ) :
    castChains K k 0 = 0 := by
  simp only [castChains]
  exact map_zero _

set_option backward.isDefEq.respectTransparency false in
private theorem castChains_simplex (K : SSet) (k : ℕ) (σ : K _⦋k⦌) (a : ℝ) :
    castChains K k ((K.ιChainComplex (R := R₀) σ).hom a) =
      (K.ιChainComplex (R := C₀) σ).hom (a : ℂ) := by
  have hg : (((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
      ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)).hom a) = (a : ℂ) := by
    have e1 : ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)
        ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom a) = (a : ℂ) := by
      rw [ModuleCat.uliftUnitToRestrictScalars_apply]
      simp [ULift.moduleEquiv, Complex.coe_algebraMap]
    exact e1
  have h := SSet.restrictScalarsChainMap_f_ιChainComplex (algebraMap ℝ ℂ)
    ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
      ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)) K (n := k) σ a
  rw [hg] at h
  exact h

local instance : PreservesFiniteLimits
    (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (f := algebraMap ℝ ℂ) (RingHom.flat_algebraMap_iff.2 inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- The chain-level coefficient change via `SSet.restrictScalarsChainMap` agrees with the
scalar-extension chain map `extendChains` on `1 ⊗ ·`. -/
private theorem extendChains_castChains (K : SSet) (k : ℕ) (w : (K.chainComplex R₀).X k) :
    ((extendChains K).hom.f k).hom ((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ)
        ((K.chainComplex R₀).X k)).inv ((1 : ℂ) ⊗ₜ[ℝ] w)) =
      castChains K k w := by
  have hF : ModuleCat.ExtendRestrictScalarsAdj.Unit.map (algebraMap ℝ ℂ) ≫
        (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map ((extendChains K).hom.f k) =
      (SSet.restrictScalarsChainMap (algebraMap ℝ ℂ)
        ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
          ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)) K).f k := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hg : (((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
        ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)).hom a) = (a : ℂ) := by
      have e1 : ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)
          ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom a) = (a : ℂ) := by
        rw [ModuleCat.uliftUnitToRestrictScalars_apply]
        simp [ULift.moduleEquiv, Complex.coe_algebraMap]
      exact e1
    have hR : ((SSet.restrictScalarsChainMap (algebraMap ℝ ℂ)
          ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
            ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)) K).f k).hom
        ((K.ιChainComplex (R := R₀) σ).hom a) =
        (K.ιChainComplex (R := C₀) σ).hom (a : ℂ) := by
      rw [SSet.restrictScalarsChainMap_f_ιChainComplex, hg]
    have hL : ((extendChains K).hom.f k).hom
        ((1 : ℂ) ⊗ₜ[ℝ] ((K.ιChainComplex (R := R₀) σ).hom a)) =
        (K.ιChainComplex (R := C₀) σ).hom (a : ℂ) := by
      have htie : (1 : ℂ) ⊗ₜ[ℝ] ((K.ιChainComplex (R := R₀) σ).hom a) =
          ((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((K.chainComplex R₀).X k)).inv
            ((1 : ℂ) ⊗ₜ[ℝ] ((K.ιChainComplex (R := R₀) σ).hom a))) := by
        rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
      rw [htie]
      have hcomp : (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((K.chainComplex R₀).X k)).inv
          ((1 : ℂ) ⊗ₜ[ℝ] (K.ιChainComplex (R := R₀) σ).hom a)
          = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (K.ιChainComplex (R := R₀) σ)
            ((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) (ModuleCat.of ℝ ℝ)).inv
              ((1 : ℂ) ⊗ₜ[ℝ] a)) := by
        exact ConcreteCategory.congr_hom
          (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := ℂ)
            (K.ιChainComplex (R := R₀) σ))
          ((1 : ℂ) ⊗ₜ[ℝ] a)
      rw [hcomp]
      change (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (K.ιChainComplex (R := R₀) σ)) ≫ (extendChains K).hom.f k).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) (ModuleCat.of ℝ ℝ)).inv
            ((1 : ℂ) ⊗ₜ[ℝ] a)) = _
      have hcomp2 : (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (K.ιChainComplex (R := R₀) σ) ≫ (extendChains K).hom.f k =
          (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv ≫ K.ιChainComplex (R := C₀) σ := by
        simp only [extendChains, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
          HomologicalComplex.comp_f]
        rw [SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc]
        exact SSet.ιChainComplex_chainComplexFunctor_map_app_f _ σ
      rw [hcomp2, ModuleCat.hom_comp, LinearMap.comp_apply]
      congr 1
      apply (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).toLinearEquiv.injective
      change (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).hom
          ((Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv
            ((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) _).inv _)) =
          (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).hom _
      rw [Iso.inv_hom_id_apply]
      change (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) _).inv ((1 : ℂ) ⊗ₜ[ℝ] a) =
          Functor.LaxMonoidal.ε (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (a : ℂ)
      have hUnit : Functor.LaxMonoidal.ε (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (a : ℂ) =
          (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) _).inv
            ((a : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) := by
        rw [ModuleCat.extendScalars_ε]
        change (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).symm (a : ℂ) = _
        rw [TensorProduct.AlgebraTensorModule.rid_symm_apply]
        exact (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul R₀ (a : ℂ) (1 : ℝ)).symm
      rw [hUnit]
      congr 1
      calc
        (1 : ℂ) ⊗ₜ[ℝ] a = (1 : ℂ) ⊗ₜ[ℝ] (a • (1 : ℝ)) := by simp
        _ = a • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) := TensorProduct.tmul_smul a _ _
        _ = (a : ℂ) ⊗ₜ[ℝ] (1 : ℝ) := by
          change (a • (1 : ℂ)) ⊗ₜ[ℝ] (1 : ℝ) = _
          congr 1
          simp [Algebra.smul_def]
    have e1 : ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map (algebraMap ℝ ℂ) ≫
        (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map ((extendChains K).hom.f k)).hom
        ((K.ιChainComplex (R := R₀) σ).hom a)) =
        (((extendChains K).hom.f k).hom ((1 : ℂ) ⊗ₜ[ℝ] ((K.ιChainComplex (R := R₀) σ).hom a))) := rfl
    calc (ModuleCat.Hom.hom (K.ιChainComplex σ ≫
            (ModuleCat.ExtendRestrictScalarsAdj.Unit.map (algebraMap ℝ ℂ) ≫
              (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map ((extendChains K).hom.f k)))) a
        = (((ModuleCat.ExtendRestrictScalarsAdj.Unit.map (algebraMap ℝ ℂ) ≫
            (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map ((extendChains K).hom.f k))).hom
          ((K.ιChainComplex (R := R₀) σ).hom a)) := rfl
      _ = (((extendChains K).hom.f k).hom
            ((1 : ℂ) ⊗ₜ[ℝ] ((K.ιChainComplex (R := R₀) σ).hom a))) := e1
      _ = (K.ιChainComplex (R := C₀) σ).hom (a : ℂ) := hL
      _ = ((SSet.restrictScalarsChainMap (algebraMap ℝ ℂ)
            ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
              ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)) K).f k).hom
          ((K.ιChainComplex (R := R₀) σ).hom a) := hR.symm
      _ = (ModuleCat.Hom.hom (K.ιChainComplex σ ≫
          (SSet.restrictScalarsChainMap (algebraMap ℝ ℂ)
            ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
              ModuleCat.uliftUnitToRestrictScalars (algebraMap ℝ ℂ)) K).f k)) a := rfl
  have e2 : ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map (algebraMap ℝ ℂ) ≫
        (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map ((extendChains K).hom.f k))) w =
      (((extendChains K).hom.f k).hom ((1 : ℂ) ⊗ₜ[ℝ] w)) := rfl
  have htie : (1 : ℂ) ⊗ₜ[ℝ] w =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((K.chainComplex R₀).X k)).inv
        ((1 : ℂ) ⊗ₜ[ℝ] w)) := by
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  have h := ConcreteCategory.congr_hom hF w
  rw [e2] at h
  rw [htie] at h
  exact h

/-- Flat scalar extension carries the real cycles to the complex cycles. -/
private def extendCycles (K : SSet) (k : ℕ) :
    ℂ ⊗[ℝ] ↑((K.chainComplex R₀).cycles k) ≃ₗ[ℂ] (K.chainComplex C₀).cycles k :=
  ((ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    ((((K.chainComplex R₀).sc k).mapCyclesIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm) ≪≫
    HomologicalComplex.cyclesMapIso (extendChains K) k).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem iCycles_extendCycles (K : SSet) (k : ℕ)
    (z : (K.chainComplex R₀).cycles k) :
    (K.chainComplex C₀).iCycles k (extendCycles K k ((1 : ℂ) ⊗ₜ[ℝ] z)) =
      castChains K k ((K.chainComplex R₀).iCycles k z) := by
  let L := K.chainComplex R₀
  let LC := K.chainComplex C₀
  let c := extendChains K
  let a := (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) (L.cycles k)).inv
      ((1 : ℂ) ⊗ₜ[ℝ] z)
  change ((HomologicalComplex.cyclesMap c.hom k ≫ LC.iCycles k).hom
      (((L.sc k).mapCyclesIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv a)) = _
  rw [HomologicalComplex.cyclesMap_i, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (c.hom.f k).hom ((((L.sc k).mapCyclesIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv ≫
    (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).obj L).iCycles k).hom a) = _
  rw [Functor.mapCyclesIso_inv_comp_iCycles]
  have hn := ConcreteCategory.congr_hom
    (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := ℂ) (L.iCycles k))
    ((1 : ℂ) ⊗ₜ[ℝ] z)
  simp only [ConcreteCategory.comp_apply] at hn
  exact (congrArg ((c.hom.f k).hom) hn.symm).trans (extendChains_castChains K k (L.iCycles k z))

set_option backward.isDefEq.respectTransparency false in
/-- The chain map from the complexification of the real chain complex obtained by
going through the coefficient transport from `ℝ` to `ULift ℝ` (applying scalar
extension, then the chain-complex comparison, then undoing the lift and identifying
`ℂ ⊗[ℝ] ℝ` with `ℂ`) agrees with the direct comparison map `(extendChains K).hom`. -/
private theorem extendChains_ULift (K : SSet) :
    ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).map
          ((((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso)).hom ≫
        (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K ≫
        (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
          ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
            (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)) =
      (extendChains K).hom := by
  let eUL := (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
    (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso)
  have probeRid : (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom =
    (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm.hom := rfl
  have hB : (extendChains K).hom =
      (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).hom.app K ≫
        (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
          (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm.hom) := rfl
  have hK : (K.chainComplex R₀).sc = (K.chainComplex R₀).sc := rfl
  have hcc : ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).inv.app K) =
      ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).inv.app K) := rfl
  clear hK hcc
  rw [hB]
  rw [← cancel_epi
    ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).inv.app K)]
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f]
  apply SSet.chainComplex_hom_ext
  intro σ
  have mc_f : (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).map eUL.hom).f n =
      (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (eUL.hom.f n) := rfl
  have eUL_f : (eUL.hom).f n =
      (((SSet.chainComplexFunctor (ModuleCat ℝ)).map
        (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom).app K).f n := rfl
  have flipE_f : (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
        ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
          (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).f n =
      (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
        ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
          (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n := rfl
  have flipB_f : (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
        (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm.hom).f n =
      (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
        (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm.hom).app K).f n := rfl
  have ul : (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
      (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom =
        CategoryStruct.id (ModuleCat.of ℝ ℝ) :=
    Iso.inv_hom_id (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso
  rw [mc_f, eUL_f, flipE_f, flipB_f]
  calc K.ιChainComplex σ ≫
          ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).inv.app K).f n ≫
          (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (((SSet.chainComplexFunctor (ModuleCat ℝ)).map
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom).app K |>.f n) ≫
          ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K).f n ≫
          (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
              (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n
      _ = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (K.ιChainComplex σ) ≫
            (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (((SSet.chainComplexFunctor (ModuleCat ℝ)).map
              (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom).app K |>.f n) ≫
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K).f n ≫
            (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
                (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n := by
        rw [SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f_assoc]
      _ = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (K.ιChainComplex σ ≫ ((((SSet.chainComplexFunctor (ModuleCat ℝ)).map
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom).app K).f n)) ≫
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K).f n ≫
            (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
                (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n := by
        rw [← Category.assoc, ← Functor.map_comp]
      _ = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫ K.ιChainComplex σ) ≫
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K).f n ≫
            (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
                (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n := by
        rw [SSet.ιChainComplex_chainComplexFunctor_map_app_f]
      _ = ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
            (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (K.ιChainComplex (R := ModuleCat.of ℝ (ULift.{0, 0} ℝ)) σ)) ≫
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K).f n ≫
            (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
                (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n := by
        rw [Functor.map_comp]
      _ = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
            K.ιChainComplex (R := (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).obj (ModuleCat.of ℝ (ULift.{0, 0} ℝ))) σ ≫
            (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
                (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)).app K).f n := by
        rw [Category.assoc,
          SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc]
      _ = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom ≫
            (((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
              (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom) ≫ K.ιChainComplex (R := C₀) σ) := by
        rw [SSet.ιChainComplex_chainComplexFunctor_map_app_f]
      _ = (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm.hom ≫ K.ιChainComplex (R := C₀) σ := by
        rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ul]
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, probeRid]
      _ = K.ιChainComplex σ ≫
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).inv.app K).f n ≫
            ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) (ModuleCat.of ℝ ℝ)).hom.app K).f n ≫
            (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).symm.hom).app K).f n := by
        rw [← SSet.ιChainComplex_chainComplexFunctor_map_app_f,
          ← SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc,
          ← SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f_assoc]
        rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tail of the library-derived extension isomorphism agrees with the original
chain-level one. -/
private theorem extendTail (K : SSet) (k : ℕ) :
    (ModuleCat.extendScalars (algebraMap ℝ ℂ)).map
        (HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).map
          (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom) k) ≫
      ((((K.chainComplex (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).sc k).mapHomologyIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ))).inv ≫
        HomologicalComplex.homologyMap ((SSet.chainComplexFunctorObjCompMapIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K) k ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
          ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
            (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)) k) =
      (((HomologicalComplex.sc (K.chainComplex R₀) k).mapHomologyIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ)))).inv ≫
        HomologicalComplex.homologyMap (extendChains K).hom k := by
  have key2 : (ModuleCat.extendScalars (algebraMap ℝ ℂ)).map
        (HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).map
          (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso.hom) k) ≫
      ((((K.chainComplex (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).sc k).mapHomologyIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ))).inv ≫
        HomologicalComplex.homologyMap ((SSet.chainComplexFunctorObjCompMapIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K) k ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
          ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
            (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)) k) =
      ((((HomologicalComplex.sc (K.chainComplex R₀) k).mapHomologyIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ)))).inv ≫
        (ShortComplex.homologyMap ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapShortComplex.map
          ((HomologicalComplex.shortComplexFunctor _ (.down ℕ) k).map (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso).hom)) ≫
        HomologicalComplex.homologyMap ((SSet.chainComplexFunctorObjCompMapIso
          (ModuleCat.extendScalars (algebraMap ℝ ℂ)) (ModuleCat.of ℝ (ULift.{0, 0} ℝ))).hom.app K) k ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat ℂ)).flip.obj K).map
          ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).map (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso.hom ≫
            (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toModuleIso.hom)) k)) :=
    CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality_assoc
      ((HomologicalComplex.shortComplexFunctor _ (.down ℕ) k).map (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
        (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso).hom) (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) _
  rw [key2]
  have h1 : ShortComplex.homologyMap
        ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapShortComplex.map
          ((HomologicalComplex.shortComplexFunctor _ (.down ℕ) k).map (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso).hom)) =
      HomologicalComplex.homologyMap
          (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).map (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso).hom) k := rfl
  rw [h1, ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, extendChains_ULift]

set_option backward.isDefEq.respectTransparency false in
private theorem homologyπ_extendCycles (K : SSet) (k : ℕ)
    (z : (K.chainComplex R₀).cycles k) :
    (K.chainComplex C₀).homologyπ k (extendCycles K k ((1 : ℂ) ⊗ₜ[ℝ] z)) =
      (((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((K.chainComplex R₀).homology k)).symm ≪≫
        (ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapIso
          (HomologicalComplex.homologyMapIso
            (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
              (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso) k) ≪≫
        K.homologyExtendScalarsIso (algebraMap ℝ ℂ) k).toLinearEquiv ((1 : ℂ) ⊗ₜ[ℝ]
          (K.chainComplex R₀).homologyπ k z)) := by
  let L := K.chainComplex R₀
  let LC := K.chainComplex C₀
  let LF := ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).obj L
  let U := (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) (L.cycles k)).inv
  let UH := (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) (L.homology k)).inv
  let c := extendChains K
  have h : U ≫ ((L.sc k).mapCyclesIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv ≫
        HomologicalComplex.cyclesMap c.hom k ≫ LC.homologyπ k =
      ModuleCat.ofHom ((L.homologyπ k).hom.baseChange ℂ) ≫ UH ≫
        ((ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapIso
          (HomologicalComplex.homologyMapIso (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso) k)).hom ≫
        (K.homologyExtendScalarsIso (algebraMap ℝ ℂ) k).hom := by
    rw [← HomologicalComplex.homologyπ_naturality]
    change U ≫ ((L.sc k).mapCyclesIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv ≫
      ((L.sc k).map (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).homologyπ ≫
      HomologicalComplex.homologyMap c.hom k = _
    rw [← CategoryTheory.ShortComplex.map_homologyπ_comp_mapHomologyIso_inv_assoc
      (L.sc k) (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))]
    rw [SSet.homologyExtendScalarsIso_hom]
    simp only [Functor.mapIso_hom, HomologicalComplex.homologyMapIso_hom]
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc]
    rw [extendTail K k]
    rfl
  have he := ConcreteCategory.congr_hom h ((1 : ℂ) ⊗ₜ[ℝ] z)
  simp only [ConcreteCategory.comp_apply] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
private theorem extendChains_naturality {K L : SSet} (g : K ⟶ L) :
    ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap g R₀) ≫
      (extendChains L).hom = (extendChains K).hom ≫ SSet.chainComplexMap g C₀ := by
  let α := (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)) R₀).hom
  let β := (SSet.chainComplexFunctor (ModuleCat ℂ)).map (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ))).inv
  let HR := SSet.chainComplexMap g ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).obj R₀)
  let HC := SSet.chainComplexMap g C₀
  change _ ≫ (α.app L ≫ β.app L) = (α.app K ≫ β.app K) ≫ HC
  have h₁ : ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℝ ℂ)).mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap g R₀) ≫
      α.app L = α.app K ≫ HR := α.naturality g
  have h₂ : HR ≫ β.app L = β.app K ≫ HC := β.naturality g
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem extendHomology_naturality {K L : SSet} (g : K ⟶ L) (k : ℕ)
    (v : (K.chainComplex R₀).homology k) :
    (((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((L.chainComplex R₀).homology k)).symm ≪≫
      (ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapIso
        (HomologicalComplex.homologyMapIso
          (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj L).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso) k) ≪≫
      L.homologyExtendScalarsIso (algebraMap ℝ ℂ) k).toLinearEquiv ((1 : ℂ) ⊗ₜ[ℝ]
        SSet.homologyMap g R₀ k v)) =
      SSet.homologyMap g C₀ k
        ((((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((K.chainComplex R₀).homology k)).symm ≪≫
          (ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapIso
            (HomologicalComplex.homologyMapIso
              (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso
                (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso) k) ≪≫
          K.homologyExtendScalarsIso (algebraMap ℝ ℂ) k).toLinearEquiv ((1 : ℂ) ⊗ₜ[ℝ] v))) := by
  let e := (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso
  let Φ := (SSet.chainComplexFunctor (ModuleCat ℝ)).map e.hom
  have hΦ := Φ.naturality g
  have hUL : SSet.homologyMap g R₀ k ≫
      (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj L).mapIso e) k).hom =
      (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso e) k).hom ≫
        SSet.homologyMap g (ModuleCat.of ℝ (ULift.{0, 0} ℝ)) k := by
    simp only [HomologicalComplex.homologyMapIso_hom, SSet.homologyMap,
      ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun f => HomologicalComplex.homologyMap f k) hΦ
  have hHE := SSet.homologyExtendScalarsIso_hom_naturality (R := ℝ) (S := ℂ) g (algebraMap ℝ ℂ) k
  have hU := ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := ℂ)
    (SSet.homologyMap g R₀ k)
  let F := ModuleCat.extendScalars (algebraMap ℝ ℂ)
  have hF : F.map (SSet.homologyMap g R₀ k) ≫
      (F.mapIso (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj L).mapIso e) k)).hom =
      (F.mapIso (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso e) k)).hom ≫
        F.map (SSet.homologyMap g (ModuleCat.of ℝ (ULift.{0, 0} ℝ)) k) := by
    simp only [Functor.mapIso_hom]
    rw [← Functor.map_comp, ← Functor.map_comp, hUL]
  have h : ModuleCat.ofHom ((SSet.homologyMap g R₀ k).hom.baseChange ℂ) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((L.chainComplex R₀).homology k)).inv ≫
      (F.mapIso (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj L).mapIso e) k)).hom ≫
      (L.homologyExtendScalarsIso (algebraMap ℝ ℂ) k).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := ℂ) ((K.chainComplex R₀).homology k)).inv ≫
      (F.mapIso (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj K).mapIso e) k)).hom ≫
      (K.homologyExtendScalarsIso (algebraMap ℝ ℂ) k).hom ≫
      SSet.homologyMap g C₀ k := by
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc,
      ← Category.assoc _ ((F.mapIso (HomologicalComplex.homologyMapIso
        (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj L).mapIso e) k)).hom), hF,
      Category.assoc, hHE]
  have he := ConcreteCategory.congr_hom h ((1 : ℂ) ⊗ₜ[ℝ] v)
  simp only [ConcreteCategory.comp_apply] at he
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at he
  exact he

-- Unfold the published singular base-change equivalence only for its normalization.
set_option backward.isDefEq.respectTransparency false in
private theorem extendHomology_singular (X : TopCat) (k : ℕ)
    (u : ℂ ⊗[ℝ] ↑((TopCat.toSSet.obj X).homology R₀ k)) :
    (((ModuleCat.extendScalarsAlgebraMapIso (S := ℂ)
        (((TopCat.toSSet.obj X).chainComplex R₀).homology k)).symm ≪≫
      (ModuleCat.extendScalars (algebraMap ℝ ℂ)).mapIso
        (HomologicalComplex.homologyMapIso
          (((SSet.chainComplexFunctor (ModuleCat ℝ)).flip.obj (TopCat.toSSet.obj X)).mapIso
            (ULift.moduleEquiv (R := ℝ) (M := ℝ)).symm.toModuleIso) k) ≪≫
      (TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap ℝ ℂ) k).toLinearEquiv u) =
      TopCat.singularHomologyBaseChangeEquiv ℝ ℂ X k u := by
  unfold TopCat.singularHomologyBaseChangeEquiv
  apply congrArg (fun e : ModuleCat.of ℂ (ℂ ⊗[ℝ] ↑((TopCat.toSSet.obj X).homology R₀ k)) ≅
    (TopCat.toSSet.obj X).homology C₀ k => e.toLinearEquiv u)
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyMapIso_hom, SSet.homologyExtendScalarsIso_hom,
    Category.assoc]
  rw [extendTail]
  simp [TopCat.singularHomologyBaseChangeIso, extendChains,
    HomologicalComplex.homologyMap_comp, NatTrans.comp_app,
    CategoryTheory.Functor.singularHomologyFunctorObjCompIso_hom_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a complex-valued rough form `φ` (`TauCeti.RoughForm I M ℂ k`) and a real smooth
singular chain `v` of `TauCeti.smoothSingularSubcomplex I M`, integrating `φ` over the
scalar-extended chain `castChains v` with `TauCeti.integrationCochain` over `ℂ` equals
integrating `φ` over `v` with `TauCeti.integrationCochain` over `ℝ`. Both sides are the
same finite coefficient-weighted sum over smooth simplices (`a • σ.integral φ` on a
simplex with coefficient `a`, by `TauCeti.integrationCochain_ιChainComplex`). -/
private theorem integration_castChains {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] (k : ℕ) (φ : TauCeti.RoughForm I M ℂ k)
    (v : ((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex R₀).X k) :
    (TauCeti.integrationCochain (R := ℂ) φ).hom
        (castChains (TauCeti.smoothSingularSubcomplex I M : SSet) k v) =
      (TauCeti.integrationCochain (R := ℝ) φ).hom v := by
  let K := (TauCeti.smoothSingularSubcomplex I M : SSet)
  let e := (K.chainsLinearEquivFinsupp (k := ℝ) ℝ k).symm
  obtain ⟨w, rfl⟩ := e.surjective v
  induction w using Finsupp.induction_linear with
  | zero => simp [castChains_zero]
  | add x y hx hy => simp only [map_add, castChains_add, hx, hy]
  | single σ a =>
    change (TauCeti.integrationCochain (R := ℂ) φ).hom (castChains K k
      ((K.chainsLinearEquivFinsupp (k := ℝ) ℝ k).symm (Finsupp.single σ a))) = _
    rw [SSet.chainsLinearEquivFinsupp_symm_single, castChains_simplex]
    let σ' : TauCeti.SmoothSimplex I M k := σ
    rw [TauCeti.integrationCochain_ιChainComplex (R := ℂ) φ σ' (a : ℂ)]
    exact (TauCeti.integrationCochain_ιChainComplex (R := ℝ) φ σ' a).symm

set_option backward.isDefEq.respectTransparency false in
/-- The complexified de Rham class evaluates on the singular class of a smooth complex
cycle by integration of its closed form over that cycle. -/
@[blueprint "complex_de_rham_comparison_period"]
theorem HodgeAtoms.complexDeRhamComparison_period {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    (k : ℕ) (φ : TauCeti.complexClosedForms I M k)
    (z : ((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex C₀).cycles k) :
    ((TopCat.of M).singularKronecker ℂ k
      (HodgeAtoms.complexDeRhamComparison I M k (TauCeti.complexDeRhamCohomology.mk I k φ))).hom
      ((TauCeti.smoothSingularHomologyIso I M C₀ k).hom
        (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex C₀).homologyπ k z)) =
      (TauCeti.integrationCochain (R := ℂ) φ.val.val).hom
        (((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex C₀).iCycles k z) := by
  let K := (TauCeti.smoothSingularSubcomplex I M : SSet)
  let RC := K.chainComplex R₀
  let CC := K.chainComplex C₀
  let X := TopCat.of M
  let i := (TauCeti.smoothSingularSubcomplex I M).ι
  let κ := (X.singularKronecker (R := C₀) (M := C₀) ℂ k
    (HodgeAtoms.complexDeRhamComparison I M k (TauCeti.complexDeRhamCohomology.mk I k φ))).hom
  let eval := κ.comp ((TauCeti.smoothSingularHomologyIso I M C₀ k).hom.hom.comp (CC.homologyπ k).hom)
  let integral := (TauCeti.integrationCochain (R := ℂ) φ.val.val).hom.comp (CC.iCycles k).hom
  change eval z = integral z
  have hEqual : eval.comp (extendCycles K k).toLinearMap =
      integral.comp (extendCycles K k).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c v
    rw [show c ⊗ₜ[ℝ] v = c • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [TensorProduct.smul_tmul']]
    rw [map_smul, map_smul]
    congr 1
    simp only [LinearMap.comp_apply, eval, integral,
      TauCeti.smoothSingularHomologyIso_hom]
    change κ (SSet.homologyMap i C₀ k (CC.homologyπ k (extendCycles K k (1 ⊗ₜ[ℝ] v)))) =
      (TauCeti.integrationCochain (R := ℂ) φ.val.val).hom
        (CC.iCycles k (extendCycles K k (1 ⊗ₜ[ℝ] v)))
    rw [homologyπ_extendCycles, ← extendHomology_naturality i, extendHomology_singular,
      iCycles_extendCycles, integration_castChains]
    rw [← TauCeti.smoothSingularHomologyIso_hom]
    exact complexDeRhamComparison_period_real I M k φ v
  obtain ⟨v, rfl⟩ := (extendCycles K k).surjective z
  exact LinearMap.congr_fun hEqual v

/-- If a plain complex cocycle and a plain real cocycle agree on unit simplices under
`Complex.ofReal`, the complex class is the complexification of `1` tensor the real
class. -/
@[blueprint "complex_cocycle_represents_complexification"]
theorem HodgeAtoms.complexCocycleRepresentsComplexification (X : TopCat.{0}) (k : ℕ)
    (wC : ((X.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ)).sc k).cycles)
    (wR : ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ)).sc k).cycles)
    (hw : ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌,
      (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj X) σ ≫
        (((X.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).sc k).iCycles.hom wC)).hom 1 =
        ((SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj X) σ ≫
          (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom wR)).hom 1 : ℂ)) :
    ((X.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ)).sc k).homologyπ.hom wC =
      HodgeAtoms.singularCohomologyComplexification X k
        ((1 : ℂ) ⊗ₜ[ℝ] (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom wR)) := by
  letI : Injective C₀ :=
    Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  have hcast : ∀ u : ((TopCat.toSSet.obj X).chainComplex R₀).X k,
      (((X.singularCochainComplex C₀ ℂ C₀).sc k).iCycles.hom wC).hom
          (castChains (TopCat.toSSet.obj X) k u) =
        ((((X.singularCochainComplex R₀ ℝ R₀).sc k).iCycles.hom wR).hom u : ℂ) := by
    intro u
    let e := ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp (k := ℝ) ℝ k).symm
    obtain ⟨w, rfl⟩ := e.surjective u
    induction w using Finsupp.induction_linear with
    | zero => simp [castChains_zero]
    | add x y hx hy => simp only [map_add, castChains_add, hx, hy, Complex.ofReal_add]
    | single σ a =>
      change (((X.singularCochainComplex C₀ ℂ C₀).sc k).iCycles.hom wC).hom
          (castChains (TopCat.toSSet.obj X) k
            (((TopCat.toSSet.obj X).chainsLinearEquivFinsupp (k := ℝ) ℝ k).symm
              (Finsupp.single σ a))) = _
      rw [SSet.chainsLinearEquivFinsupp_symm_single, castChains_simplex]
      have h1 := hw σ
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      have eC : ((TopCat.toSSet.obj X).ιChainComplex (R := C₀) σ).hom (a : ℂ) =
          (a : ℂ) • ((TopCat.toSSet.obj X).ιChainComplex (R := C₀) σ).hom 1 := by
        nth_rewrite 1 [show (a : ℂ) = (a : ℂ) • (1 : ℂ) by simp]
        exact map_smul _ _ _
      have eR : ((TopCat.toSSet.obj X).ιChainComplex (R := R₀) σ).hom a =
          a • ((TopCat.toSSet.obj X).ιChainComplex (R := R₀) σ).hom 1 := by
        nth_rewrite 1 [show a = a • (1 : ℝ) by simp]
        exact map_smul _ _ _
      rw [eC, eR, map_smul, map_smul, h1]
      simp [smul_eq_mul]
  have hfun : X.singularKronecker ℂ k
        ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC) =
      X.singularKronecker ℂ k
        (HodgeAtoms.singularCohomologyComplexification X k
          ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    obtain ⟨zC, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
      ((TopCat.toSSet.obj X).chainComplex C₀) k t
    obtain ⟨s, rfl⟩ := (extendCycles (TopCat.toSSet.obj X) k).surjective zC
    change (X.singularKronecker ℂ k
        ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC))
        (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
          (extendCycles (TopCat.toSSet.obj X) k s)) =
      (X.singularKronecker ℂ k
        (HodgeAtoms.singularCohomologyComplexification X k
          ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))))
        (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
          (extendCycles (TopCat.toSSet.obj X) k s))
    induction s using TensorProduct.induction_on with
    | zero =>
      change ((X.singularKronecker ℂ k
          ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom)
          (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k 0)) =
        ((X.singularKronecker ℂ k
          (HodgeAtoms.singularCohomologyComplexification X k
            ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
          (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k 0))
      simp only [map_zero]
      exact (map_zero _).trans (map_zero _).symm
    | tmul c v =>
      rw [show c ⊗ₜ[ℝ] v = c • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [TensorProduct.smul_tmul']]
      simp only [map_smul]
      have hπ : ((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v)) =
          X.singularHomologyBaseChangeEquiv ℝ ℂ k
            ((1 : ℂ) ⊗ₜ[ℝ]
              (((TopCat.toSSet.obj X).chainComplex R₀).homologyπ k v)) :=
        (homologyπ_extendCycles _ k v).trans (extendHomology_singular X k _)
      have hL := ConcreteCategory.congr_hom
        (TopCat.singularKronecker_homologyπ X ℂ k wC)
        (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v))
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at hL
      have hL2 : (X.singularKronecker ℂ k
            ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC))
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v))) =
          ((((X.singularCochainComplex R₀ ℝ R₀).sc k).iCycles.hom wR).hom
            (((TopCat.toSSet.obj X).chainComplex R₀).iCycles k v) : ℂ) := by
        refine hL.trans ?_
        rw [iCycles_extendCycles]
        exact hcast _
      have hR := ConcreteCategory.congr_hom
        (TopCat.singularKronecker_homologyπ X ℝ k wR) v
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at hR
      have core : (X.singularKronecker ℂ k
            ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC))
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v))) =
          (X.singularKronecker ℂ k
            (HodgeAtoms.singularCohomologyComplexification X k
              ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))))
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v))) := by
        calc (X.singularKronecker ℂ k
                ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC))
                (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
                  (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v)))
            = ((((X.singularCochainComplex R₀ ℝ R₀).sc k).iCycles.hom wR).hom
                (((TopCat.toSSet.obj X).chainComplex R₀).iCycles k v) : ℂ) := hL2
          _ = ((X.singularKronecker ℝ k
                ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))
                (((TopCat.toSSet.obj X).chainComplex R₀).homologyπ k v) : ℂ) :=
              congrArg (fun y : ℝ => (y : ℂ)) hR.symm
          _ = (1 : ℂ) * ((X.singularKronecker ℝ k
                ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))
                (((TopCat.toSSet.obj X).chainComplex R₀).homologyπ k v) : ℂ) := (one_mul _).symm
          _ = (X.singularKronecker ℂ k
                (HodgeAtoms.singularCohomologyComplexification X k
                  ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))))
                (X.singularHomologyBaseChangeEquiv ℝ ℂ k
                  ((1 : ℂ) ⊗ₜ[ℝ]
                    (((TopCat.toSSet.obj X).chainComplex R₀).homologyπ k v))) :=
              (kronecker_complexification_tmul X k (1 : ℂ) _ _).symm
          _ = (X.singularKronecker ℂ k
                (HodgeAtoms.singularCohomologyComplexification X k
                  ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR))))
                (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
                  (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v))) :=
              congrArg _ hπ.symm
      change ((X.singularKronecker ℂ k
          ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom)
          (c • (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v)))) =
        ((X.singularKronecker ℂ k
          (HodgeAtoms.singularCohomologyComplexification X k
            ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
          (c • (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k ((1 : ℂ) ⊗ₜ[ℝ] v))))
      exact (map_smul
        ((X.singularKronecker ℂ k
          ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom) c _).trans
        ((congrArg (c • ·) core).trans (map_smul
          ((X.singularKronecker ℂ k
            (HodgeAtoms.singularCohomologyComplexification X k
              ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
          c _).symm)
    | add x y hx hy =>
      have hx' : ((X.singularKronecker ℂ k
            ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom)
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k x)) =
          ((X.singularKronecker ℂ k
            (HodgeAtoms.singularCohomologyComplexification X k
              ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k x)) := hx
      have hy' : ((X.singularKronecker ℂ k
            ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom)
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k y)) =
          ((X.singularKronecker ℂ k
            (HodgeAtoms.singularCohomologyComplexification X k
              ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
            (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
              (extendCycles (TopCat.toSSet.obj X) k y)) := hy
      change ((X.singularKronecker ℂ k
          ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom)
          (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k (x + y))) =
        ((X.singularKronecker ℂ k
          (HodgeAtoms.singularCohomologyComplexification X k
            ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
          (((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k (x + y)))
      have hxy : ((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k (x + y)) =
          ((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k x) +
          ((TopCat.toSSet.obj X).chainComplex C₀).homologyπ k
            (extendCycles (TopCat.toSSet.obj X) k y) := by
        simp only [map_add]
      exact (congrArg
        ((X.singularKronecker ℂ k
          ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom) hxy).trans
        ((map_add
          ((X.singularKronecker ℂ k
            ((X.singularCochainComplex C₀ ℂ C₀).homologyπ k wC)).hom) _ _).trans
          ((congrArg₂ (· + ·) hx' hy').trans ((map_add
            ((X.singularKronecker ℂ k
              (HodgeAtoms.singularCohomologyComplexification X k
                ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
            _ _).symm.trans (congrArg
            ((X.singularKronecker ℂ k
              (HodgeAtoms.singularCohomologyComplexification X k
                ((1 : ℂ) ⊗ₜ[ℝ] ((X.singularCochainComplex R₀ ℝ R₀).homologyπ k wR)))).hom)
            hxy.symm))))
  exact (TopCat.singularKronecker_bijective (R := C₀) (M := C₀) X ℂ k).injective hfun
