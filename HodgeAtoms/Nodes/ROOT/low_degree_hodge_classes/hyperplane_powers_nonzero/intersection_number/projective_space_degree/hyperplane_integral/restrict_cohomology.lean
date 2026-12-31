module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.homology_pi_aux
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.Basic

public section

open AlgebraicTopology CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "Z" => ModuleCat.of ℤ (ULift ℤ)
local notation "QU" => ModuleCat.of ℚ (ULift ℚ)

/-- The cohomology square for restriction of scalars along `ℤ → ℚ`: after singular coefficient
change and ULift removal, the restricted-scalars cohomology map of a class `e` equals the
homology map of postcomposition with the canonical ULift coefficient morphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.rational_projectivization_euler_cap.restrict_cohomology"]
theorem rationalProjectivizationEulerCapRestrictCohomology
    (X : TopCat.{0}) (φ : ℤ →+* ℚ) (p : ℕ)
    (e : X.singularCohomology Z ℤ Z p) :
    let c : Z ⟶ (ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ)) :=
      ModuleCat.uliftUnitToRestrictScalars φ
    let EU := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) p).mapIso
      (singularCochainULiftIso ℚ X).1
    let eRat := EU.hom ((singularCoefficientChange φ X).1.2 p e)
    let valMap :
        @TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
          ModuleCat.instLinear Z X ⟶
        @TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
          ModuleCat.instLinear
          ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) X :=
      @ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ Int.instCommRing.toRing _
        ModuleCat.instLinear ((TopCat.toSSet.obj X).chainComplex Z) Z
        ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) c
    X.restrictScalarsCohomologyMap φ c p eRat =
      HomologicalComplex.homologyMap valMap p e := by
  intro c EU eRat valMap
  let changeCoeff := singularCoefficientChange φ X
  let liftIso := (singularCochainULiftIso ℚ X).1
  let D := @TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
    ModuleCat.instLinear Z X
  let DU := X.singularCochainComplex QU ℚ QU
  let DQ := X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ))
  let res := ModuleCat.restrictScalars φ
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective D p e
  obtain ⟨w, hw, hwπ⟩ := coefficientChange_homologyπ_aux φ D DU changeCoeff.1.1 p z
  let wQ := HomologicalComplex.cyclesMap liftIso.hom p w
  have eRat_π : eRat = DQ.homologyπ p wQ := by
    have h₁ : (changeCoeff.1.2 p).hom e = DU.homologyπ p w := by
      rw [← hz, changeCoeff.2.2 p]
      exact hwπ
    exact (congrArg (EU.hom ·) h₁).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality liftIso.hom p) w)
  rw [eRat_π, ← hz]
  have hπ := ConcreteCategory.congr_hom
    (X.map_homologyπ_restrictScalarsCohomologyMap φ c p) wQ
  refine hπ.trans ?_
  refine (congrArg
      ((@TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
          ModuleCat.instLinear (res.obj (𝟙_ (ModuleCat.{0} ℚ))) X).homologyπ p) ?_).trans
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality valMap p) z).symm
  apply HomologicalComplex.moduleCat_iCycles_injective
  refine (TopCat.iCycles_cyclesMap_restrictScalarsCochainMap X φ c p wQ).trans ?_
  have hzmap := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i valMap p) z
  refine Eq.trans ?_ (hzmap.trans
    (@ChainComplex.linearYonedaObjMap_f_hom_apply (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ
      Int.instCommRing.toRing _ ModuleCat.instLinear
      ((TopCat.toSSet.obj X).chainComplex Z) Z
      ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) c p
      (D.iCycles p z))).symm
  have hwQ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i liftIso.hom p) w
  rw [show DQ.iCycles p wQ = (liftIso.hom.f p).hom (DU.iCycles p w) from hwQ]
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [X.ιChainComplex_restrictScalarsChainMap_f_assoc φ c, ← res.map_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have hgen : a = a.down • (ULift.up 1 : ULift ℤ) := by
    apply ULift.ext
    exact (mul_one a.down).symm
  -- Reduce both sides to the generator via ℤ-linearity of the cochain values.
  have hsmul (g : Z ⟶ res.obj (𝟙_ (ModuleCat.{0} ℚ))) :
      g.hom a = a.down • g.hom (ULift.up 1) := by
    nth_rw 1 [hgen]
    exact map_zsmul g.hom a.down (ULift.up 1)
  refine (hsmul _).trans ((congrArg (a.down • ·) ?_).trans (hsmul _).symm)
  have hw' : (DU.iCycles p).hom w =
      (changeCoeff.val.1.f p).hom ((D.iCycles p).hom z) := hw
  rw [hw']
  have hU := (singularCochainULiftIso ℚ X).property p
    ((changeCoeff.val.1.f p).hom ((D.iCycles p).hom z)) σ
  have hC := changeCoeff.property.1 p ((D.iCycles p).hom z) σ
  have hcoeff (a' : ULift ℤ) : c.hom a' = φ a'.down :=
    ModuleCat.uliftUnitToRestrictScalars_apply φ a'
  have hc1 : c.hom (ULift.up 1) = (1 : ℚ) :=
    (hcoeff (ULift.up 1)).trans (map_one φ)
  change (c ≫ res.map
      ((TopCat.toSSet.obj X).ιChainComplex σ ≫
        (liftIso.hom.f p).hom
          ((changeCoeff.val.1.f p).hom ((D.iCycles p).hom z)))).hom
      (ULift.up 1) =
    ((TopCat.toSSet.obj X).ιChainComplex σ ≫ (D.iCycles p).hom z ≫ c).hom (ULift.up 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [hc1, ModuleCat.restrictScalars.map_apply φ]
  erw [hcoeff]
  change (_ : ℚ) = _
  refine (hU.trans hC).trans ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

end HodgeAtoms
