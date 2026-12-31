module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws

/-!
# Classes of points of the total category of a Picard stack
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

/-- Let `γ` be a map from the cokernel of an arrow to a sheaf. For a map `m : a ⟶ b` of the total category of the
quotient stack of the arrow, the value of `a` is the restriction along `m` of the value of `b`. -/
theorem diagramValue_of_hom {a : Arrow (Sheaf J AddCommGrpCat.{w})} {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J a).diagram) {F : Sheaf J AddCommGrpCat.{w}} (γ : cokernel a.hom ⟶ F)
    {x y : Pic.CoGrothendieck} (m : x ⟶ y) :
    diagramValue hP γ x.base x.fiber = F.obj.map m.base.op (diagramValue hP γ y.base y.fiber) := by
  subst hP
  have h₁ := (quotientObjectClass_eq_of_hom x.base (x := x.fiber)
    (y := QuotientObject.pullback J a.left a.right a.hom m.base y.fiber) m.fiber).trans
    (quotientObjectClass_pullback m.base y.fiber)
  have e : ∀ (U : C) (o : sliceQuotientObjects J a.left a.right a.hom U),
      diagramValue (a := a) rfl γ U o = γ.hom.app (op U) (quotientObjectClass U o) :=
    fun U o => (diagramValue_rfl γ U o).trans (quotientObjectValue_eq γ U o)
  exact (e x.base x.fiber).trans (((congrArg (γ.hom.app (op x.base)) h₁).trans
    (ConcreteCategory.congr_hom (γ.hom.naturality m.base.op) (quotientObjectClass y.base y.fiber))).trans
      (congrArg (F.obj.map m.base.op) (e y.base y.fiber).symm))

variable [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]

/-- For a map `m : a ⟶ b` of the total category of the Picard stack of an object of the derived category, the
class of `a` is the restriction along `m` of the class of `b`. -/
theorem derivedPicardStackClass_of_hom (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (h : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (P)))).diagram) {x y : Pic.CoGrothendieck} (m : x ⟶ y) :
    derivedPicardStackClass P h x.base x.fiber =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map m.base.op (derivedPicardStackClass P h y.base y.fiber) := by
  have e₁ := derivedPicardStackClass_eq P h x.base x.fiber
  have e₂ := derivedPicardStackClass_eq P h y.base y.fiber
  have e₃ : ∀ s t, s = t → ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map m.base.op s = ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map m.base.op t :=
    fun s t hst => congrArg _ hst
  with_reducible
    exact e₁.trans ((diagramValue_of_hom h (truncationCokernelMap (A := Sheaf J AddCommGrpCat.{w})
      (DerivedCategory.Q.objPreimage P) (DerivedCategory.Q.objObjPreimageIso P)) m).trans
        (e₃ _ _ e₂.symm))

/-- Let `T` be a functor to the total category of a Picard stack `Pic` which is isomorphic to a functor `G` to
the total category of a stack `Q` on a slice, followed by a map `cmp` to the restriction of a stack `R`, by the
passage to the total category of `R` and by a map `α : R ⟶ Pic`. After a map `α'` to the Picard stack of an
object of the derived category, the class of the value of `T` at `z` is the restriction of the class of the
object which `cmp`, `α` and `α'` give from the value of `G` at `z`. -/
theorem derivedPicardStackClass_of_slice_iso (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {R Pic PicA : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (h : PicA = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage (P)))).diagram) {V : C} {Q : Pseudofunctor (LocallyDiscrete (Over V)ᵒᵖ) Cat}
    (cmp : Q ⟶ (Over.forget V).op.toPseudofunctor.comp R) (α : R ⟶ Pic) (α' : Pic ⟶ PicA)
    {Z : Type*} [Category* Z] {T : Z ⥤ Pic.CoGrothendieck} {G : Z ⥤ Q.CoGrothendieck}
    (N : T ≅ G ⋙ Pseudofunctor.CoGrothendieck.map cmp ⋙
      (sliceTotalComparison R V ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget R) V) ⋙
        Pseudofunctor.CoGrothendieck.map α) (z : Z)
    (ρ : (T.obj z).base ⟶ (G.obj z).base.left) (hρ : ρ = (N.hom.app z).base) :
    derivedPicardStackClass P h (T.obj z).base ((α'.app ⟨op (T.obj z).base⟩).toFunctor.obj (T.obj z).fiber) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map ρ.op
        (derivedPicardStackClass P h (G.obj z).base.left ((α'.app ⟨op (G.obj z).base.left⟩).toFunctor.obj
          ((α.app ⟨op (G.obj z).base.left⟩).toFunctor.obj
            (show R.obj ⟨op (G.obj z).base.left⟩ from
              (cmp.app ⟨op (G.obj z).base⟩).toFunctor.obj (G.obj z).fiber)))) := by
  subst hρ
  exact derivedPicardStackClass_of_hom P h ((Pseudofunctor.CoGrothendieck.map α').map (N.hom.app z))

end HodgeAtoms.Stack
