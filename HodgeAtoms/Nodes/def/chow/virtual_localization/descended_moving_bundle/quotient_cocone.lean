module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.marked.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

/-!
# The quotient transformation of an action and the atlas of the quotient
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Drop(" G ")" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
local notation "Quo(" G ", " X ", " A ")" => (stackActionQuotientSlicePresentation G X A).1
local notation "IdEval(" G ", " X ", " A "; " q ")" =>
  IsTorsorQuotientCoconeEvaluationId G X ⟨(stackActionQuotientSlicePresentation G X A).1,
    stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩ A q (𝟙 _)

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]

/-- Let `α` be an equivariant map and let `q` and `q'` be the quotient transformations of its source and
target. The map of quotients induced by `α`, after `q`, is isomorphic to `q'` after `α`. -/
theorem exists_quotientCocone_comp_iso {F X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val} (α : A.action ⟶ B.action)
    (q : A.action ⟶ Drop(G).comp Quo(G, F, A)) (hq : IdEval(G, F, A; q))
    (q' : B.action ⟶ Drop(G).comp Quo(G, X, B)) (hq' : IdEval(G, X, B; q')) :
    Nonempty (q ≫ Drop(G).whiskerLeft (stackActionQuotientSliceMap G F X A B α) ≅ α ≫ q') := by
  let f := stackActionQuotientSliceMap G F X A B α
  let Z : FppfSliceStack S := ⟨Quo(G, X, B), stackActionQuotient_isStack G X B _ _
    (stackActionQuotientSlicePresentation G X B).2.property⟩
  have h := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G (Z := Z) (A := A) (B := B) α
    (c := q') (d := 𝟙 _) hq'
  obtain ⟨t⟩ := quotientEvaluation_coconeIso G q hq Z _ _ h
  let r : Drop(G).whiskerLeft (f ≫ 𝟙 _) ≅ Drop(G).whiskerLeft f :=
    { hom := Pseudofunctor.whiskerLeft₂ Drop(G) (ρ_ f).hom
      inv := Pseudofunctor.whiskerLeft₂ Drop(G) (ρ_ f).inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, Iso.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, Iso.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  exact ⟨(Bicategory.whiskerLeftIso q r).symm ≪≫ t⟩

/-- The atlas of the quotient is the slice extension of the quotient transformation on trivial labels. -/
theorem exists_quotientAtlas_comparison (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (q : A.action ⟶ Drop(G).comp Quo(G, X, A)) (hq : IdEval(G, X, A; q)) :
    let t : StackInGroupoids.Hom (OnBase X).X (stackActionQuotient G X A).X :=
      (stackActionQuotientAtlasMap G X A).left
    let Z := Quo(G, X, A)
    let j : X.val ⟶ Z := A.restrict ▸ identityLabelProjection G Z ▸ One(G).whiskerLeft q
    ∃ e : CoGrothendieck.map t ⋙ sliceExtensionTotalComparison Z ≅
        sliceExtensionTotalComparison X.val ⋙ CoGrothendieck.map j,
      ∀ x, (CoGrothendieck.forget Z).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison X.val).obj x).base) (e.hom.app x) := by
  intro t Z j
  have hP := stackActionQuotient_isStack G X A Z (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G X A).2.property
  obtain ⟨e₀, h₀⟩ := (StackOver.ofSlice_map_exists X.property.1 hP.1 X.property.2 hP.2
    (stackActionQuotient_unit_marked_exists G X A).choose).choose_spec
  obtain ⟨h⟩ := marked_unit_evaluation_iso G X A q hq
  have aux : ∀ {C₁ C₂ D₁ D₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (eC : C₁ = C₂)
      (eD : D₁ = D₂) (k : C₁ ⟶ D₁), (eC ▸ eD ▸ k : C₂ ⟶ D₂) =
        Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eC eD) k := by
    intro C₁ C₂ D₁ D₂ eC eD k
    cases eC; cases eD; rfl
  have hj : j ≅ (stackActionQuotient_unit_marked_exists G X A).choose :=
    eqToIso (aux A.restrict (identityLabelProjection G Z) (One(G).whiskerLeft q)) ≪≫ h
  let e₁ := Functor.isoWhiskerLeft (sliceExtensionTotalComparison X.val) (coGrothendieckMapIso hj).symm
  refine ⟨e₀ ≪≫ e₁, fun x => ?_⟩
  have hb : (e₁.hom.app x).base = 𝟙 _ := by
    have h₁ : ((coGrothendieckMapIso hj).hom.app ((sliceExtensionTotalComparison X.val).obj x)).base =
        𝟙 _ := by
      rw [coGrothendieckMapIso_hom_app]
      rfl
    have h₂ := congrArg (fun k => k.base)
      ((coGrothendieckMapIso hj).hom_inv_id_app ((sliceExtensionTotalComparison X.val).obj x))
    exact (Category.id_comp _).symm.trans ((congrArg (fun k => k ≫ _) h₁.symm).trans h₂)
  have h₁ : (CoGrothendieck.forget Z).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison X.val).obj x).base) (e₁.hom.app x) := by
    have h := IsHomLift.map (CoGrothendieck.forget Z) (e₁.hom.app x)
    exact hb ▸ h
  have := h₀ x
  have h₂ : (CoGrothendieck.forget Z).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison X.val).obj x).base ≫
        𝟙 ((sliceExtensionTotalComparison X.val).obj x).base) (e₀.hom.app x ≫ e₁.hom.app x) :=
    inferInstance
  exact (Category.id_comp (𝟙 ((sliceExtensionTotalComparison X.val).obj x).base)) ▸ h₂

end HodgeAtoms.Stack
