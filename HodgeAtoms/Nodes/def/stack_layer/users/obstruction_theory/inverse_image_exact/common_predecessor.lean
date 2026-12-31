module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_product.api
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_fst_cover_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.cover_dense_preconnected_whisker
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app

/-!
# Common predecessor in `StructuredArrow U p₁` (step 1 of #615 for `inverse_image_exact`)

Two squares over a fixed source chart `U` receive maps from a common square over `U`:
pair their underlying maps into the chart product of their target charts over `X₂`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- The map of algebraic spaces from a source chart `U` to the target chart of a square
`D` over `U`: the underlying map of `D`'s site arrow followed by the square's own map. -/
noncomputable def inverseImageStructuredArrowToTarget {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    (D : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) :
    U.object.V ⟶ D.right.obj.right.object.V :=
  EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom

/-- The map to the target chart of a square `D` over `U` is the composite of
the underlying map of `D`'s site arrow with the square's own map. -/
theorem inverseImageStructuredArrowToTarget_eq {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    (D : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) :
    inverseImageStructuredArrowToTarget c D =
      EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom := by
  rfl

/-- The underlying presheaf map of a site arrow is compatible with the chart structure
maps: following the arrow's space map and then the target chart equals the source chart.
This is the invertible modification of the site arrow read through `homOfStrongTrans`. -/
theorem etaleSiteHom_φ_hom_comp {X₀ : AlgSpace.{u}}
    {U V : AlgebraicSpaceEtaleObject (ofAlgSpace X₀).toSchPseudofunctor}
    (f : EtaleSiteHom U V) :
    f.φ.hom ≫ homOfStrongTrans V.v = homOfStrongTrans U.v := by
  ext T x
  show (homOfStrongTrans V.v).app T (f.φ.hom.app T x) =
    (homOfStrongTrans U.v).app T x
  rw [homOfStrongTrans_app, homOfStrongTrans_app]
  have hpt : ((U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as =
      ((V.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f.φ.hom.app T x)))).down.as :=
    Discrete.eq_of_hom (f.α T x).hom
  exact hpt.symm

/-- The map to the target chart of a square `D` over `U` lies over `c`: following it by
the target chart structure map equals the source chart structure map followed by `c`. -/
theorem inverseImageStructuredArrowToTarget_hom_comp {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    (D : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) :
    (inverseImageStructuredArrowToTarget c D).hom ≫
        homOfStrongTrans D.right.obj.right.object.v =
      homOfStrongTrans U.object.v ≫ c.hom := by
  have hsq : D.right.obj.hom.hom ≫ homOfStrongTrans D.right.obj.right.object.v =
      homOfStrongTrans D.right.obj.left.object.v ≫ c.hom := by
    ext T x
    show (homOfStrongTrans D.right.obj.right.object.v).app T
        (D.right.obj.hom.hom.app T x) =
      c.hom.app T ((homOfStrongTrans D.right.obj.left.object.v).app T x)
    rw [homOfStrongTrans_app, homOfStrongTrans_app]
    exact D.right.property T x
  have hφ : (EtaleSiteHom.φ D.hom.hom).hom ≫ homOfStrongTrans D.right.obj.left.object.v =
      homOfStrongTrans U.object.v :=
    etaleSiteHom_φ_hom_comp D.hom.hom
  show ((EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom).hom ≫
      homOfStrongTrans D.right.obj.right.object.v) = _
  calc ((EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom).hom ≫
        homOfStrongTrans D.right.obj.right.object.v)
      = (EtaleSiteHom.φ D.hom.hom).hom ≫ (D.right.obj.hom.hom ≫
          homOfStrongTrans D.right.obj.right.object.v) := Category.assoc _ _ _
    _ = (EtaleSiteHom.φ D.hom.hom).hom ≫ (homOfStrongTrans D.right.obj.left.object.v ≫
          c.hom) := by rw [hsq]
    _ = ((EtaleSiteHom.φ D.hom.hom).hom ≫ homOfStrongTrans D.right.obj.left.object.v) ≫
          c.hom := (Category.assoc _ _ _).symm
    _ = homOfStrongTrans U.object.v ≫ c.hom := by rw [hφ]

/-- Two squares over a fixed source chart `U` have a common predecessor over `U`: the
square whose target chart is the chart product of the two target charts over `X₂`, with
underlying map the pullback lift of the two maps to the target charts. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor"]
theorem inverseImageStructuredArrow_exists_span {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    (D E : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) :
    ∃ (S : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) (f : S ⟶ D)
      (g : S ⟶ E),
      S.hom ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map f.right = D.hom ∧
      S.hom ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map g.right = E.hom := by
  obtain ⟨P, a, b, hpb⟩ := inverseImageChartProduct D.right.obj.right E.right.obj.right
  have htD := inverseImageStructuredArrowToTarget_hom_comp c D
  have htE := inverseImageStructuredArrowToTarget_hom_comp c E
  have hw : (inverseImageStructuredArrowToTarget c D).hom ≫
        homOfStrongTrans D.right.obj.right.object.v =
      (inverseImageStructuredArrowToTarget c E).hom ≫
        homOfStrongTrans E.right.obj.right.object.v := by rw [htD, htE]
  set m := hpb.lift (inverseImageStructuredArrowToTarget c D).hom
    (inverseImageStructuredArrowToTarget c E).hom hw with hm_def
  have hm : (ObjectProperty.homMk m : U.object.V ⟶ P.object.V).hom ≫
        homOfStrongTrans P.object.v =
      homOfStrongTrans U.object.v ≫ c.hom := by
    have ha := etaleSiteHom_φ_hom_comp a
    have h1 : (ObjectProperty.homMk m : U.object.V ⟶ P.object.V).hom ≫
          homOfStrongTrans P.object.v =
        (m ≫ a.φ.hom) ≫ homOfStrongTrans D.right.obj.right.object.v := by
      rw [ObjectProperty.homMk_hom, ← ha, Category.assoc]
    rw [h1, hm_def, hpb.lift_fst]
    exact htD
  have hfst : (inverseImageSquareCategory X₁ X₂ c).2.1.obj
      (inverseImageSquareMk c U P (ObjectProperty.homMk m) hm) = U :=
    inverseImageSquareMk_fst c U P _ hm
  let S : StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1 :=
    StructuredArrow.mk (eqToHom hfst.symm)
  have hwD : EtaleSiteHom.φ D.hom.hom ≫ D.right.obj.hom =
      (ObjectProperty.homMk m : U.object.V ⟶ P.object.V) ≫ a.φ := by
    apply ObjectProperty.hom_ext
    show (inverseImageStructuredArrowToTarget c D).hom = m ≫ a.φ.hom
    rw [hm_def, hpb.lift_fst]
  have hwE : EtaleSiteHom.φ E.hom.hom ≫ E.right.obj.hom =
      (ObjectProperty.homMk m : U.object.V ⟶ P.object.V) ≫ b.φ := by
    apply ObjectProperty.hom_ext
    show (inverseImageStructuredArrowToTarget c E).hom = m ≫ b.φ.hom
    rw [hm_def, hpb.lift_snd]
  have htriD : S.hom ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map
      (inverseImageSquareHomMk c D.hom (InducedCategory.homMk a) hwD) = D.hom := by
    show eqToHom hfst.symm ≫ _ = D.hom
    rw [inverseImageSquareHomMk_fst_map, ← Category.assoc, eqToHom_trans]
    exact Category.id_comp _
  have htriE : S.hom ≫ (inverseImageSquareCategory X₁ X₂ c).2.1.map
      (inverseImageSquareHomMk c E.hom (InducedCategory.homMk b) hwE) = E.hom := by
    show eqToHom hfst.symm ≫ _ = E.hom
    rw [inverseImageSquareHomMk_fst_map, ← Category.assoc, eqToHom_trans]
    exact Category.id_comp _
  refine ⟨S, StructuredArrow.homMk
    (inverseImageSquareHomMk c D.hom (InducedCategory.homMk a) hwD) htriD,
    StructuredArrow.homMk
    (inverseImageSquareHomMk c E.hom (InducedCategory.homMk b) hwE) htriE, htriD, htriE⟩

/-- Any two squares over a fixed source chart `U` are joined by a zigzag through their
common predecessor, so `StructuredArrow U p₁` is preconnected. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor_is_preconnected"]
theorem inverseImageStructuredArrow_isPreconnected {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)} :
    IsPreconnected (StructuredArrow U (inverseImageSquareCategory X₁ X₂ c).2.1) :=
  zigzag_isPreconnected fun D E => by
    obtain ⟨S, f, g, -⟩ := inverseImageStructuredArrow_exists_span c D E
    exact (Zigzag.of_inv f).trans (Zigzag.of_hom g)

/-- Whiskering along `p₁.op` is bijective on maps from the constant presheaf on
`ULift ℤ` into the underlying presheaf of an abelian sheaf on the source site: the
first projection is cover-dense and its structured-arrow categories are preconnected. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor_whisker_bijective"]
theorem inverseImageSquareFst_whiskerBijective {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (G : Sheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) AddCommGrpCat.{u}) :
    Function.Bijective
      (fun φ : (Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (sheafToPresheaf (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor)
            AddCommGrpCat.{u}).obj G =>
        Functor.whiskerLeft (inverseImageSquareCategory X₁ X₂ c).2.1.op φ) := by
  haveI := inverseImageSquareFst_isCoverDense X₁ X₂ c
  exact coverDensePreconnectedWhiskerBijective _
    (inverseImageSquareCategory X₁ X₂ c).2.1
    (fun U => inverseImageStructuredArrow_isPreconnected c)
    (AddCommGrpCat.of (ULift.{u} ℤ)) G

end HodgeAtoms.Stack
