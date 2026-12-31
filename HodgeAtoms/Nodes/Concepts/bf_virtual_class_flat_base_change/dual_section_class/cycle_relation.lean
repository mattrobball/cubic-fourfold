module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.realized_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.realized_class.total.point_class

/-!
# Testing predicates on the class of a chart point via cycles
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

/-- To test a relation between a point class and a section representing that point
in the quotient chart, it suffices to test it on classes and sections whose images
agree under the maps of the realization. -/
theorem pointClass_of_cycle_relation (a : Arrow A)
    {Z Z' : DerivedCategory A}
    (r : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj a) ≅ Z) (φ : Z ⟶ Z')
    {K : CochainComplex A ℤ} (ε : (cochainDoubleFunctor A 0).obj a ⟶ K)
    (ρ : DerivedCategory.Q.obj K ⟶ Z') (hr : r.hom ≫ φ = DerivedCategory.Q.map ε ≫ ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : a.right ⟶ T)
    (hβ : β ≫ x = doubleInclusion a ≫ ε.f 1)
    (Rel : ∀ W : C, ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
      (F.mapDerivedCategory.obj Z)).obj.obj (op W) → (F.obj a.right).obj.obj (op W) → Prop)
    (hRel : ∀ W c b,
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (F.mapDerivedCategory.map φ)).hom.app (op W) c =
      (derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
          (map_cycle_d F K x hx) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ)).hom.app
            (op W) ((F.map β).hom.app (op W) b) → Rel W c b)
    (hP : IsPicardStackOf (F.mapDerivedCategory.obj Z)
      (picardStackOfDerivedComplex J (F.mapDerivedCategory.obj Z))) :
    let Pic := picardStackOfDerivedComplex J (F.mapDerivedCategory.obj Z)
    let D := F.obj a.right
    let source := ((Pseudofunctor.ofPresheaf.{w + 1} (D.obj ⋙ forget AddCommGrpCat)).comp
      (catObjectULift.{max u v})).comp (catULift.{max u v})
    let quotient := abelianQuotientStack J (F.obj a.left) D (F.map a.hom)
    ∀ (comparison : quotient ⟶ Pic) (chart : source ⟶ quotient)
      (_ : Nonempty (TrivialTorsorChartData J (F.obj a.left) D (F.map a.hom) chart))
      (_ : IsTwoTermDerivedPicardComparison J (F.map a.hom) (F.mapDerivedCategory.obj Z)
        (derivedTwoTermRestrictionIso F 0 (Iso.refl (F.mapArrow.obj a)) ≪≫
          F.mapDerivedCategory.mapIso r) comparison)
      {E : Type*} [Category* E] (M : E ⥤ Pic.CoGrothendieck) (s : E ⥤ source.CoGrothendieck)
      (square : M ≅ s ⋙ Pseudofunctor.CoGrothendieck.map chart ⋙ Pseudofunctor.CoGrothendieck.map comparison)
      (y : E) (b : D.obj.obj (op (s.obj y).base))
      (_ : pt (D.obj ⋙ forget AddCommGrpCat)
        (show ULift.{max u v} ((Pseudofunctor.ofPresheaf.{w + 1}
          (D.obj ⋙ forget AddCommGrpCat)).obj ⟨op (s.obj y).base⟩) from (s.obj y).fiber).down = b),
      Rel (M.obj y).base (picardPointClass (F.mapDerivedCategory.obj Z) hP (M.obj y))
        (D.obj.map (square.hom.app y).base.op b) := by
  refine fun comparison chart hc h E _ M s square y b hb => ?_
  refine hc.elim fun hχ => hRel _ _ _ ?_
  with_reducible
    exact IsTwoTermDerivedPicardComparison.pointClass_total_of_realization F a r φ ε ρ hr x hx β hβ
      h rfl hP comparison HEq.rfl chart hχ M s square y b hb

end HodgeAtoms.Stack
