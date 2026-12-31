module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change

/-!
# Change of coefficient ring commutes with pullback

The change of coefficients `HodgeAtoms.singularCoefficientChange` along a ring homomorphism
`φ : k →+* k'` applies `φ` to the value of a cochain on every singular simplex; pullback along a
continuous map `g : X ⟶ Y` (Tau Ceti `TopCat.singularCochainComplexMap`) precomposes a cochain
with `g` on singular simplices. The two operations commute on cochains, hence on singular
cohomology: `g^* ∘ c_Y = c_X ∘ g^*` in every degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace HodgeAtoms

/-- The change of coefficients along a ring homomorphism `φ : k →+* k'` commutes with pullback
along every continuous map `g : X ⟶ Y`: on singular cochains,
`g^* ≫ c_X = c_Y ≫ g^*` (the target pullback seen through restriction of scalars along `φ`), and
on singular cohomology, `g^* ≫ c_X = c_Y ≫ g^*` in every degree `n`. -/
@[blueprint "def.singular_cohomology_coefficient_change.naturality"]
theorem singularCoefficientChange_naturality {k k' : Type} [CommRing k] [CommRing k']
    (φ : k →+* k') {X Y : TopCat.{u}} (g : X ⟶ Y) :
    let R := ModuleCat.restrictScalars.{u} φ
    let B := ModuleCat.of k (ULift.{u} k)
    let B' := ModuleCat.of k' (ULift.{u} k')
    TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) g ≫
        (singularCoefficientChange φ X).1.1 =
      (singularCoefficientChange φ Y).1.1 ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopCat.singularCochainComplexMap (R := B') (k := k') (M := B') g) ∧
    ∀ n : ℕ, TopCat.singularCohomologyMap (R := B) (k := k) (M := B) g n ≫
        (singularCoefficientChange φ X).1.2 n =
      (singularCoefficientChange φ Y).1.2 n ≫
        R.map (TopCat.singularCohomologyMap (R := B') (k := k') (M := B') g n) := by
  intro R B B'
  have hcochain : TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) g ≫
        (singularCoefficientChange φ X).1.1 =
      (singularCoefficientChange φ Y).1.1 ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopCat.singularCochainComplexMap (R := B') (k := k') (M := B') g) := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change ((singularCoefficientChange φ X).1.1.f n).hom
        ((SSet.chainComplexMap (TopCat.toSSet.map g) B).f n ≫ c) =
      (SSet.chainComplexMap (TopCat.toSSet.map g) B').f n ≫
        ((singularCoefficientChange φ Y).1.1.f n).hom c
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x.down • (ULift.up 1 : ULift.{u} k') := by
      apply ULift.ext
      exact (mul_one x.down).symm
    rw [hx, map_smul, map_smul]
    congr 1
    apply ULift.ext
    have h1 := (singularCoefficientChange φ X).2.1 n
      ((SSet.chainComplexMap (TopCat.toSSet.map g) B).f n ≫ c) σ
    have h2 := (singularCoefficientChange φ Y).2.1 n c ((TopCat.toSSet.map g).app _ σ)
    change ((SSet.ιChainComplex (R := B') (TopCat.toSSet.obj X) σ ≫
        ((singularCoefficientChange φ X).1.1.f n).hom
          ((SSet.chainComplexMap (TopCat.toSSet.map g) B).f n ≫ c)).hom (ULift.up 1)).down =
      ((SSet.ιChainComplex (R := B') (TopCat.toSSet.obj X) σ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) B').f n ≫
          ((singularCoefficientChange φ Y).1.1.f n).hom c).hom (ULift.up 1)).down
    rw [h1]
    erw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
    exact h2.symm
  refine ⟨hcochain, fun n => ?_⟩
  rw [(singularCoefficientChange φ X).2.2 n, (singularCoefficientChange φ Y).2.2 n]
  have hnat := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k') (ComplexShape.up ℕ) n).map
      (TopCat.singularCochainComplexMap (R := B') (k := k') (M := B') g)) R
  have e1 : TopCat.singularCohomologyMap (R := B) (k := k) (M := B) g n ≫
      HomologicalComplex.homologyMap (singularCoefficientChange φ X).1.1 n =
      HomologicalComplex.homologyMap (singularCoefficientChange φ Y).1.1 n ≫
        HomologicalComplex.homologyMap ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopCat.singularCochainComplexMap (R := B') (k := k') (M := B') g)) n := by
    refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
    refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
    exact congrArg (fun h => HomologicalComplex.homologyMap h n) hcochain
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker e1 _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact whisker_eq _ hnat

end HodgeAtoms
