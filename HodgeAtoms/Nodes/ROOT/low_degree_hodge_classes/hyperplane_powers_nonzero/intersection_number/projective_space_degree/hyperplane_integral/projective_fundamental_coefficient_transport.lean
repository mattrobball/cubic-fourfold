module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

local notation "CP" d => Projectivization ℂ (Fin (d + 1) → ℂ)

/-- The rational image of the projective fundamental class commutes with pushing forward along
the projectivization-to-complex-points map. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_fundamental_coefficient_transport"]
theorem projectiveFundamentalCoefficientTransport (d : ℕ) :
    let Y : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    let P : Type := ComplexPoint Y
    let T : TopCat := TopCat.of P
    let pToCP : TopCat.of (CP d) ⟶ T :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let fundInt : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj Z).obj T :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj Z).map pToCP).hom
        (projectiveComplexFundamentalClass d)
    let fundRat : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * d)).obj R).obj T :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * d)).inv.app T).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).map coeff).app T).hom fundInt)
    let fundRatCP : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * d)).obj R).obj
        (TopCat.of (CP d)) :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * d)).inv.app
        (TopCat.of (CP d))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).map coeff).app
          (TopCat.of (CP d))).hom (projectiveComplexFundamentalClass d))
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * d)).obj R).map pToCP).hom fundRatCP =
      fundRat := by
  intro Y P T pToCP R Z res coeff fundInt fundRat fundRatCP
  have hnat := congrArg (fun m => m.hom (projectiveComplexFundamentalClass d))
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).map coeff) ≫
      (Functor.singularHomologyFunctorObjCompIso res R (2 * d)).inv).naturality pToCP)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, Functor.comp_map] at hnat
  exact hnat.symm

end HodgeAtoms
