module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api

/-!
# The prescribed components, read on the action maps

For stacks given as restrictions of pseudofunctors `B` and `A` on the total category of `G`, the
condition that a cell has the prescribed components says that it has them at every point.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' r u
set_option backward.isDefEq.respectTransparency false

/-- The prescribed components written out for a cell between functors to the total categories. -/
private theorem prescribedComponents_iff_exists {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
    {B A : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
      Cat.{w, w'}} (α : B ⟶ A) {E E' : Type*} [Category* E] [Category* E']
    (TY : E ⥤ (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck)
    (TX : E' ⥤ (P.singleObjSection.toFunctor.toPseudofunctor.comp A).CoGrothendieck)
    (I : E ⥤ E')
    (e : I ⋙ TX ≅ TY ⋙ CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)) (ty y : E) {x : E'}
    (κ : I.obj ty ⟶ x) (t : P.obj (op (TY.obj y).base)) :
    (∃ (g : P.singleObjSection.toFunctor.obj (op (TY.obj y).base) ⟶
        P.singleObjSection.toFunctor.obj (op (TY.obj y).base))
      (_ : HEq g.fiber t) (_ : g.base = 𝟙 _)
      (b : B.obj ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩)
      (_ : HEq b (TY.obj y).fiber)
      (c d : A.obj ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩)
      (_ : HEq c ((I ⋙ TX).obj ty).fiber) (_ : HEq d ((I ⋙ TX).obj y).fiber)
      (u : c ⟶ (α.app ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩).toFunctor.obj
        ((B.map ⟨g⟩).toFunctor.obj b))
      (v : (α.app ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩).toFunctor.obj b ⟶ d),
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp A)
        (TY.obj y).base).map u) (e.hom.app ty) ∧
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp A)
        (TY.obj y).base).map v) (e.inv.app y) ∧
      HEq (TX.map κ) ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp A)
        (TY.obj y).base).map (u ≫ (α.naturality ⟨g⟩).hom.toNatTrans.app b ≫
          (A.map ⟨g⟩).toFunctor.map v))) ↔
    PrescribedComponents α t (TY.obj y).fiber (W₀ := TY.obj ty) (W₁ := (I ⋙ TX).obj ty)
      (W₂ := (I ⋙ TX).obj y) (W₃ := TX.obj x) (e.hom.app ty) (e.inv.app y) (TX.map κ) :=
  Iff.rfl

/-- The components in the total category are those read on the action maps. -/
private theorem prescribedComponents_iff_componentsAt {S : Scheme.{u}} {G : Grp (Over S)}
    {B A : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hSY : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).obj ⟨U⟩))
    (hSX : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).IsStack
      (Scheme.fppfTopology.over S))
    (α : B ⟶ A) (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A) ≅
      sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) ⋙
        CoGrothendieck.map
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (aY : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor)
    (aX : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor)
    (cell : aY ≫ i.left ≅ (groupSchemeActionProductMap G.X i).left ≫ aX) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj
      ⟨op V⟩) :
    PrescribedComponents α (P := yonedaGrp.obj G)
      (U := ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
              ⟨op V⟩).toFunctor.obj z))).base)
      (sliceExtensionActionGroupPoint hGY hSY V z)
      ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B)).obj
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
              ⟨op V⟩).toFunctor.obj z))).fiber
      (e.hom.app ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        ((aY.app ⟨op V⟩).toFunctor.obj z)))
      (e.inv.app ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
              ⟨op V⟩).toFunctor.obj z)))
      ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A)).map
        ((CoGrothendieck.ι (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor V).map
          ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z))) ↔
    ComponentsAt hGY hSY hGX hSX α i e aY aX cell V z :=
  Iff.rfl

/-- For the actions given by `B` and `A`, a cell has the prescribed components exactly if it has
them at every point. -/
theorem hasCoherentActionCellComponents_iff {S : Scheme.{u}} {G : Grp (Over S)}
    {B A : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hSY : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).obj ⟨U⟩))
    (hSX : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).IsStack
      (Scheme.fppfTopology.over S))
    (α : B ⟶ A) (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A) ≅
      sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) ⋙
        CoGrothendieck.map
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor))
      ((coherentActionMorphism (X := ⟨_, hGY, hSY⟩) ⟨B, rfl⟩).left.vcomp i.left)
      ((groupSchemeActionProductMap G.X i).left.vcomp
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩).left)) :
    HasCoherentActionCellComponents (Y := ⟨_, hGY, hSY⟩) (X := ⟨_, hGX, hSX⟩)
        ⟨B, rfl⟩ ⟨A, rfl⟩ α i e cell ↔
      ∀ V z, ComponentsAt hGY hSY hGX hSX α i e
        (coherentActionMorphism (X := ⟨_, hGY, hSY⟩) ⟨B, rfl⟩).left
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩).left cell V z :=
  (HasCoherentActionCellComponents_def (Y := ⟨_, hGY, hSY⟩) (X := ⟨_, hGX, hSX⟩)
    ⟨B, rfl⟩ ⟨A, rfl⟩ α i e cell).trans (forall_congr' fun V => forall_congr' fun z =>
      ((prescribedComponents_iff_exists α (sliceExtensionTotalComparison
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B))
          (sliceExtensionTotalComparison
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A))
          (CoGrothendieck.map i.left) e ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
            (((coherentActionMorphism (X := ⟨_, hGY, hSY⟩) ⟨B, rfl⟩).left.app ⟨op V⟩).toFunctor.obj z))
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
              ⟨op V⟩).toFunctor.obj z))
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor V).map
            ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z))
          (sliceExtensionActionGroupPoint hGY hSY V z))).trans
        (prescribedComponents_iff_componentsAt hGY hSY hGX hSX α i e _ _ cell V z))

end HodgeAtoms.Stack
