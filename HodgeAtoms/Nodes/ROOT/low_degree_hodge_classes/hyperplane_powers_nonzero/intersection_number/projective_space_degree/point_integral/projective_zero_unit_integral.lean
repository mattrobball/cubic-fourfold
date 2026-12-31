module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import all TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- On the analytic points of projective zero-space, the rational cohomological unit
evaluates to one on the rationalized image of the positive projectivization point class. -/
@[blueprint "projective_zero_unit_integral"]
theorem projective_zero_unit_integral :
    let Y0 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 1) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension 0 Y0.hom :=
      projective_space_smooth_relative_dimension 0
    let T0 : TopCat := TopCat.of (ComplexPoint Y0)
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let pToCP0 : TopCat.of (Projectivization ℂ (Fin 1 → ℂ)) ⟶ T0 :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 0),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 0)⟩
    let fundInt0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).obj T0 :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map pToCP0).hom
        (projectiveComplexFundamentalClass 0)
    let fundRat0 : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj R).obj T0 :=
      ((Functor.singularHomologyFunctorObjCompIso res R 0).inv.app T0).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T0).hom fundInt0)
    let unit0 : T0.singularCohomology R ℚ R 0 :=
      (T0.singularCochainComplex R ℚ R).homologyπ 0 (T0.constSingularCocycle ℚ (𝟙 R))
    (T0.singularKronecker (R := R) (M := R) ℚ 0 unit0).hom fundRat0 = 1 := by
  intro Y0 T0 R Z res coeff pToCP0 fundInt0 fundRat0 unit0
  rw [TopCat.singularKronecker_constSingularCocycle T0 ℚ (𝟙 R), Category.comp_id]
  let p0 : Projectivization ℂ (Fin 1 → ℂ) := Projectivization.mk ℂ (fun _ => 1)
    (by intro h; simpa using congrFun h (0 : Fin 1))
  let x0 : T0 := pToCP0 p0
  let X0 : SSet.{0} := TopCat.toSSet.obj T0
  let s0 : X0.obj (Opposite.op (SimplexCategory.mk 0)) := TopCat.toSSetObj₀Equiv.symm x0
  have hFund0 : fundInt0 = (TauCeti.singularHomology₀Section Z x0).hom (ULift.up 1) := by
    have hnat := TauCeti.singularHomology₀Section_naturality Z pToCP0 p0
    have hev := congrArg (fun f => f.hom (ULift.up 1)) hnat
    have h0 : projectiveComplexFundamentalClass 0 =
        (TauCeti.singularHomology₀Section Z p0).hom (ULift.up 1) := rfl
    dsimp only [fundInt0]
    rw [h0]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hev
    exact hev
  have hNatCoeff : TauCeti.singularHomology₀Section Z x0 ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T0 =
      coeff ≫ TauCeti.singularHomology₀Section (res.obj R) x0 := by
    rw [TauCeti.singularHomology₀Section_def Z x0,
      TauCeti.singularHomology₀Section_def (res.obj R) x0,
      SSet.ιHomology₀_def, SSet.ιHomology₀_def]
    let φ : X0.chainComplex Z ⟶ X0.chainComplex (res.obj R) :=
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map coeff).app T0
    change (X0.chainComplex Z).liftCycles (X0.ιChainComplex s0) 0 (by simp) (by simp) ≫
        ((X0.chainComplex Z).homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0) =
      coeff ≫ (X0.chainComplex (res.obj R)).liftCycles (X0.ιChainComplex s0) 0 (by simp) (by simp) ≫
        (X0.chainComplex (res.obj R)).homologyπ 0
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono ((X0.chainComplex (res.obj R)).iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i]
    change Limits.Sigma.ι (fun _ : X0.obj (Opposite.op (SimplexCategory.mk 0)) => Z) s0 ≫
        Limits.Sigma.map (fun _ => coeff) =
      coeff ≫ Limits.Sigma.ι (fun _ : X0.obj (Opposite.op (SimplexCategory.mk 0)) => res.obj R) s0
    exact Limits.colimit.ι_map _ _
  have hNatRes : res.map (TauCeti.singularHomology₀Section R x0) ≫
      (res.singularHomologyFunctorObjCompIso R 0).hom.app T0 =
      TauCeti.singularHomology₀Section (res.obj R) x0 := by
    rw [TauCeti.singularHomology₀Section_def R x0,
      TauCeti.singularHomology₀Section_def (res.obj R) x0,
      SSet.ιHomology₀_def, SSet.ιHomology₀_def, Functor.singularHomologyFunctorObjCompIso_hom_app]
    let K := X0.chainComplex R
    let ψ : (res.mapHomologicalComplex (.down ℕ)).obj K ⟶ X0.chainComplex (res.obj R) :=
      (Functor.singularChainComplexFunctorObjCompMapIso res R).hom.app T0
    have hπ : res.map (K.homologyπ 0) ≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).inv.app K =
        ((K.sc 0).mapCyclesIso res).inv ≫
          ((res.mapHomologicalComplex (.down ℕ)).obj K).homologyπ 0 := by
      have hhom : ((res.mapHomologicalComplex (.down ℕ)).obj K).homologyπ 0 ≫
          (Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).hom.app K =
          ((K.sc 0).mapCyclesIso res).hom ≫ res.map (K.homologyπ 0) := by
        rw [Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
        exact (K.sc 0).homologyπ_mapHomologyIso_hom res
      apply (cancel_mono
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).hom.app K)).1
      rw [Category.assoc, Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj, HomologicalComplex.homologyFunctor_obj]
      rw [Category.comp_id, Category.assoc, hhom, Iso.inv_hom_id_assoc]
    change res.map (K.liftCycles (X0.ιChainComplex s0) 0 (by simp) (by simp) ≫ K.homologyπ 0) ≫
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso res (.down ℕ) 0).inv.app K ≫
          HomologicalComplex.homologyMap ψ 0) = _
    rw [res.map_comp, Category.assoc, ← Category.assoc (res.map (K.homologyπ 0)), hπ,
      Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono ((X0.chainComplex (res.obj R)).iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    have hi : ((K.sc 0).mapCyclesIso res).inv ≫
        ((res.mapHomologicalComplex (.down ℕ)).obj K).iCycles 0 =
        res.map (K.iCycles 0) := by
      change ((K.sc 0).mapCyclesIso res).inv ≫ ((K.sc 0).map res).iCycles =
        res.map (K.sc 0).iCycles
      rw [Iso.inv_comp_eq]
      exact ((K.sc 0).mapCyclesIso_hom_iCycles res).symm
    rw [← Category.assoc ((K.sc 0).mapCyclesIso res).inv, hi, ← res.map_comp_assoc,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    exact SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f X0 res s0
  have hNatResInv : TauCeti.singularHomology₀Section (res.obj R) x0 ≫
      (res.singularHomologyFunctorObjCompIso R 0).inv.app T0 =
      res.map (TauCeti.singularHomology₀Section R x0) := by
    rw [← hNatRes, Category.assoc]
    have := (res.singularHomologyFunctorObjCompIso R 0).hom_inv_id_app T0
    dsimp only [Functor.comp_obj] at this
    rw [this, Category.comp_id]
  have hComp : TauCeti.singularHomology₀Section Z x0 ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map coeff).app T0 ≫
      (res.singularHomologyFunctorObjCompIso R 0).inv.app T0 ≫
      res.map (T0.singularHomology₀ε R) = coeff := by
    rw [← Category.assoc, hNatCoeff, Category.assoc,
      ← Category.assoc (TauCeti.singularHomology₀Section (res.obj R) x0),
      hNatResInv, ← res.map_comp,
      TauCeti.singularHomology₀Section_singularHomology₀ε, res.map_id, Category.comp_id]
  have heval := congrArg (fun f => f.hom (ULift.up 1)) hComp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at heval
  dsimp only [fundRat0]
  rw [hFund0]
  exact heval

end HodgeAtoms
