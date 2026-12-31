module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

@[expose] public section

open AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- For any ring homomorphism from the integers, the restricted-scalars coefficient map on
Tau Ceti homology agrees with the general coefficient-change map after the ULift integral
comparison. -/
@[blueprint "ulift_homology_coefficient_map_comparison"]
theorem uliftHomologyCoefficientMapComparison {R : Type} [CommRing R]
    (ρ : ℤ →+* R) (T : TopCat.{0}) (n : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj T) :
    let Rmod := ModuleCat.of R R
    let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res := ModuleCat.restrictScalars.{0} ρ
    let coeff : Z ⟶ res.obj Rmod :=
      ModuleCat.ofHom ULift.moduleEquiv.toLinearMap ≫
        (generalChainCoefficientChange.1 ρ).1
    ((res.singularHomologyFunctorObjCompIso Rmod n).inv.app T).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map coeff).app T).hom c) =
      ((generalChainCoefficientChange.1 ρ).2.2.2.1 T n)
        ((TauCeti.uliftIntHomologyIso T n).hom c) := by
  intro Rmod Z res coeff
  let X := TopCat.toSSet.obj T
  let κ := (generalChainCoefficientChange.1 ρ).1
  let G := (generalChainCoefficientChange.1 ρ).2.1 T
  let C := X.chainComplex Rmod
  let m := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map κ
  let j := (SSet.chainComplexFunctorObjCompMapIso res Rmod).inv.app X
  have hchain : G = m.app X ≫ j := (generalChainCoefficientChange.2.1 ρ).2.1 T
  have hinv : (res.singularHomologyFunctorObjCompIso Rmod n).inv.app T =
      HomologicalComplex.homologyMap j n ≫ ((C.sc n).mapHomologyIso res).hom :=
    (Functor.singularHomologyFunctorObjCompIso_inv_app res Rmod n T).trans
      (congrArg₂ (fun p q => p ≫ q)
        (congrArg (fun p => HomologicalComplex.homologyMap p n)
          (Functor.singularChainComplexFunctorObjCompMapIso_inv_app res Rmod T))
        (Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app res _ _ _))
  have hG : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map κ).app T ≫
      (res.singularHomologyFunctorObjCompIso Rmod n).inv.app T =
      HomologicalComplex.homologyMap G n ≫ ((C.sc n).mapHomologyIso res).hom := by
    have hgm : HomologicalComplex.homologyMap G n =
        HomologicalComplex.homologyMap (m.app X) n ≫ HomologicalComplex.homologyMap j n :=
      (congrArg (fun p => HomologicalComplex.homologyMap p n) hchain).trans
        (HomologicalComplex.homologyMap_comp (m.app X) j n)
    exact (congrArg (fun p => HomologicalComplex.homologyMap (m.app X) n ≫ p) hinv).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun p => p ≫ ((C.sc n).mapHomologyIso res).hom) hgm.symm))
  have hul : coeff = TauCeti.uliftIntIso.hom ≫ κ := by
    have h0 : (ModuleCat.ofHom (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap) =
        TauCeti.uliftIntIso.hom := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (TauCeti.uliftIntIso_hom_apply x).symm
    exact congrArg (fun p => p ≫ κ) h0
  have hcoeff : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map coeff).app T =
      (TauCeti.uliftIntHomologyIso T n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map κ).app T := by
    rw [hul, TauCeti.uliftIntHomologyIso_hom, Functor.map_comp, NatTrans.comp_app]
    rfl
  have hmor : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map coeff).app T ≫
      (res.singularHomologyFunctorObjCompIso Rmod n).inv.app T =
      (TauCeti.uliftIntHomologyIso T n).hom ≫
        (HomologicalComplex.homologyMap G n ≫ ((C.sc n).mapHomologyIso res).hom) :=
    (congrArg (fun p => p ≫ (res.singularHomologyFunctorObjCompIso Rmod n).inv.app T) hcoeff).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun p => (TauCeti.uliftIntHomologyIso T n).hom ≫ p) hG))
  have hcontract := (generalChainCoefficientChange.2.1 ρ).2.2.2.2.2.2.2.2.2.2.1 T n
  simp only [Iso.symm_inv,
    CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hcontract
  exact (congrArg (fun p => p.hom c) hmor).trans
    (DFunLike.congr_fun hcontract ((TauCeti.uliftIntHomologyIso T n).hom c)).symm

end HodgeAtoms
