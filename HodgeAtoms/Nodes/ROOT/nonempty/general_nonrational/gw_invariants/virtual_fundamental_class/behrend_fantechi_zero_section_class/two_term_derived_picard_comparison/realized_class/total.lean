module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.realized_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_total

/-!
# The class of a point of a chart, for functors to the total categories
-/

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (F : A ⥤ Sheaf J AddCommGrpCat.{w}) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- Let `F` be an exact functor to sheaves of abelian groups, `a` an arrow, and let the comparison of the quotient
stack of `F a` with the Picard stack of `F Z` be taken along an isomorphism `r` of the two-term complex of `a`
with `Z`, such that `r` followed by `φ : Z ⟶ Z'` is a map of complexes `ε` to `K` followed by `ρ`. Let `M` be a
functor to the total category of the Picard stack which is isomorphic to a functor `s` to the sections of the
second term of `F a` followed by the chart of trivial torsors and by the comparison. The class of `M y`, followed
by `φ`, is the class which the map in degree one of `ε` and `ρ` give to the restriction of the section `s y`. -/
theorem IsTwoTermDerivedPicardComparison.class_total_of_realization (a : Arrow A)
    {Z Z' : DerivedCategory A}
    (r : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj a) ≅ Z) (φ : Z ⟶ Z')
    {K : CochainComplex A ℤ} (ε : (cochainDoubleFunctor A 0).obj a ⟶ K)
    (ρ : DerivedCategory.Q.obj K ⟶ Z') (hr : r.hom ≫ φ = DerivedCategory.Q.map ε ≫ ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : a.right ⟶ T)
    (hβ : β ≫ x = doubleInclusion a ≫ ε.f 1)
    {comparison : abelianQuotientStack J (F.obj a.left) (F.obj a.right) (F.map a.hom) ⟶
      picardStackOfDerivedComplex J (F.mapDerivedCategory.obj Z)}
    (h : IsTwoTermDerivedPicardComparison J (F.map a.hom) (F.mapDerivedCategory.obj Z)
      (derivedTwoTermRestrictionIso F 0 (Iso.refl (F.mapArrow.obj a)) ≪≫
        F.mapDerivedCategory.mapIso r) comparison)
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hPic : Pic = picardStackOfDerivedComplex J (F.mapDerivedCategory.obj Z))
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (F.mapDerivedCategory.obj Z)))).diagram)
    (comparison' : abelianQuotientStack J (F.obj a.left) (F.obj a.right) (F.map a.hom) ⟶ Pic)
    (hcomparison : HEq comparison' comparison)
    (χ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} ((F.obj a.right).obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{max u v})).comp (catULift.{max u v}) ⟶
        abelianQuotientStack J (F.obj a.left) (F.obj a.right) (F.map a.hom))
    (hχ : TrivialTorsorChartData J (F.obj a.left) (F.obj a.right) (F.map a.hom) χ)
    {E : Type*} [Category* E] (M : E ⥤ Pic.CoGrothendieck)
    (s : E ⥤ (((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      ((F.obj a.right).obj ⋙ forget AddCommGrpCat)).comp
        (catObjectULift.{max u v})).comp (catULift.{max u v})).CoGrothendieck)
    (square : M ≅ s ⋙ Pseudofunctor.CoGrothendieck.map χ ⋙ Pseudofunctor.CoGrothendieck.map comparison')
    (y : E) (b : (F.obj a.right).obj.obj (op (s.obj y).base))
    (hb : pt ((F.obj a.right).obj ⋙ forget AddCommGrpCat)
      (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
        ((F.obj a.right).obj ⋙ forget AddCommGrpCat)).obj ⟨op (s.obj y).base⟩) from (s.obj y).fiber).down = b) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (F.mapDerivedCategory.map φ)).hom.app (op (M.obj y).base)
          (derivedPicardStackClass (F.mapDerivedCategory.obj Z) hP (M.obj y).base (M.obj y).fiber) =
      (F.map β ≫ derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
          (map_cycle_d F K x hx) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ)).hom.app
            (op (M.obj y).base) ((F.obj a.right).obj.map (square.hom.app y).base.op b) := by
  subst hPic
  obtain rfl := eq_of_heq hcomparison
  subst hb
  have h₁ := derivedPicardStackClass_of_hom (F.mapDerivedCategory.obj Z) hP (square.hom.app y)
  have h₂ := h.class_chart_of_realization F a r φ ε ρ hr x hx β hβ hP (s.obj y).base _ _
    (hχ.trivialization (s.obj y).base (s.obj y).fiber)
  refine (congrArg _ h₁).trans ?_
  refine (ConcreteCategory.congr_hom (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
    (F.mapDerivedCategory.map φ)).hom.naturality (square.hom.app y).base.op) _).trans ?_
  refine (congrArg _ h₂).trans ?_
  exact (ConcreteCategory.congr_hom ((F.map β ≫ derivedCycleClass
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x) (map_cycle_d F K x hx) ≫
      (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ)).hom.naturality
          (square.hom.app y).base.op) _).symm

end HodgeAtoms.Stack
