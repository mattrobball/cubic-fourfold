module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.«class»
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.two_term_class

/-!
# The class of a chart point under a realization

The class of a point of the presentation chart of a derived Picard stack, computed by a map of
complexes which represents the realization of the two-term complex.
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

/-- Let `F` be an exact functor to sheaves of abelian groups, `a` an arrow, and let the comparison
of the quotient stack of `F a` with the Picard stack of `F Z` be taken along an isomorphism `r` of the
two-term complex of `a` with `Z`. Let `r` followed by `φ : Z ⟶ Z'` be a map of complexes `ε` to `K`
followed by `ρ`. The class of the image of the chart point `b`, followed by `φ`, is given by the
map in degree one of `ε` and by `ρ`. -/
theorem IsTwoTermDerivedPicardComparison.class_chart_of_realization (a : Arrow A)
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
    (hP : picardStackOfDerivedComplex J (F.mapDerivedCategory.obj Z) = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (F.mapDerivedCategory.obj Z)))).diagram)
    (U : C) (y : sliceQuotientObjects J (F.obj a.left) (F.obj a.right) (F.map a.hom) U)
    (b : ((F.obj a.right).over U).obj.obj (op (Over.mk (𝟙 U))))
    (τ : QuotientObject.Trivialization J (F.obj a.left) (F.obj a.right) (F.map a.hom) U y b) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (F.mapDerivedCategory.map φ)).hom.app (op U)
          (derivedPicardStackClass (F.mapDerivedCategory.obj Z) hP U
            ((comparison.app ⟨op U⟩).toFunctor.obj y)) =
      (F.map β ≫ derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
          (map_cycle_d F K x hx) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ)).hom.app (op U) b := by
  have h₁ := h.class_chart hP U y b τ
  have h₂ := derivedTwoTermRestriction_class F a r.hom φ ε ρ hr x hx β hβ
  rw [Functor.map_comp, ← Category.assoc] at h₂
  refine (congrArg (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
    (F.mapDerivedCategory.map φ)).hom.app (op U)) h₁).trans ?_
  exact ConcreteCategory.congr_hom (congrArg (fun q => q.hom.app (op U)) h₂) b

end HodgeAtoms.Stack
