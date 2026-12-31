module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HodgeAtoms

/-- The ULift comparison isomorphism `singularCochainULiftIso k` commutes with pullback along
every continuous map `g : X ⟶ Y`, on singular cochains and in every degree on singular
cohomology. -/
@[blueprint "def.singular_cohomology_coefficient_change.ulift_naturality"]
theorem singularCochainULiftIso_naturality (k : Type) [CommRing k]
    {X Y : TopCat.{0}} (g : X ⟶ Y) :
    let BU := ModuleCat.of k (ULift.{0} k)
    let B := ModuleCat.of k k
    TopCat.singularCochainComplexMap (R := BU) (k := k) (M := BU) g ≫
        (singularCochainULiftIso k X).1.hom =
      (singularCochainULiftIso k Y).1.hom ≫
        TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) g ∧
    ∀ n : ℕ, TopCat.singularCohomologyMap (R := BU) (k := k) (M := BU) g n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso k X).1).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso k Y).1).hom ≫
        TopCat.singularCohomologyMap (R := B) (k := k) (M := B) g n := by
  intro BU B
  have hcochain :
      TopCat.singularCochainComplexMap (R := BU) (k := k) (M := BU) g ≫
          (singularCochainULiftIso k X).1.hom =
        (singularCochainULiftIso k Y).1.hom ≫
          TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change ((singularCochainULiftIso k X).1.hom.f n).hom
        ((SSet.chainComplexMap (TopCat.toSSet.map g) BU).f n ≫ c) =
      (SSet.chainComplexMap (TopCat.toSSet.map g) B).f n ≫
        ((singularCochainULiftIso k Y).1.hom.f n).hom c
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x • (1 : k) := ((smul_eq_mul x 1).trans (mul_one x)).symm
    rw [hx, map_smul, map_smul]
    congr 1
    have h1 := (singularCochainULiftIso k X).2 n
      ((SSet.chainComplexMap (TopCat.toSSet.map g) BU).f n ≫ c) σ
    have h2 := (singularCochainULiftIso k Y).2 n c ((TopCat.toSSet.map g).app _ σ)
    change (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
        ((singularCochainULiftIso k X).1.hom.f n).hom
          ((SSet.chainComplexMap (TopCat.toSSet.map g) BU).f n ≫ c)).hom 1 =
      (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) B).f n ≫
          ((singularCochainULiftIso k Y).1.hom.f n).hom c).hom 1
    rw [h1]
    erw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
    exact h2.symm
  refine ⟨hcochain, fun n => ?_⟩
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcochain]

end HodgeAtoms
