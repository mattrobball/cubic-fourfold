module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.value.api
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api

/-! # Evaluation of `stableMapChowEvaluation` on total-category objects -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

private theorem pseudofunctor_cast_app_obj {S : Scheme.{0}}
    {H₁ H₂ F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (h₁ : H₁ = F₁) (h₂ : H₂ = F₂) (φ : H₁ ⟶ H₂) (U : Over S) (x : F₁.obj ⟨op U⟩) :
    ((h₁ ▸ h₂ ▸ φ : F₁ ⟶ F₂).app ⟨op U⟩).toFunctor.obj x =
      (eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op U⟩) h₂)).toFunctor.obj
        ((φ.app ⟨op U⟩).toFunctor.obj
          ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
            K.obj ⟨op U⟩) h₁.symm)).toFunctor.obj x)) := by
  subst h₁ h₂
  rfl

private theorem strongTrans_comp_eqToHom_app_obj {C : Type*} [Bicategory C]
    {H₁ H₂ H₃ : C ⥤ᵖ Cat.{0, 1}} (h : H₂ = H₃)
    (f : H₁ ⟶ H₂) (x : C) (y : H₁.obj x) :
    (((f ≫ eqToHom h : H₁ ⟶ H₃).app x).toFunctor.obj y) =
      (eqToHom (congrArg (fun (K : C ⥤ᵖ Cat.{0, 1}) => K.obj x) h)).toFunctor.obj
        ((f.app x).toFunctor.obj y) := by
  subst h
  simp

private theorem cat_eqToHom_comp_obj {C₁ C₂ C₃ : Cat.{0, 1}}
    (h₁ : C₁ = C₂) (h₂ : C₂ = C₃) (x : C₁) :
    (eqToHom h₂).toFunctor.obj ((eqToHom h₁).toFunctor.obj x) =
      (eqToHom (h₁.trans h₂)).toFunctor.obj x := by
  subst h₁ h₂
  rfl

private theorem eval_restrictGroupHom_id
    {S : Scheme.{0}} (G T : Grp (Over S)) (ρ : T ⟶ G)
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂)
    (φ : A.action ⟶ B.action)
    (U : Over S)
    (wX : StackActionQuotientTotal T (A.restrictGroup (yonedaGrp.map ρ)))
    (s : U ⟶ ((torsorTotalSpace T).obj wX.base).X) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := B) φ
    let ξ : F₁.obj ⟨op U⟩ :=
      coherentEquivariantMap_at T (A.restrictGroup (yonedaGrp.map ρ))
        ((torsorTotalSpace T).obj wX.base) U s wX.fiber
    coherentEquivariantMap_at T (B.restrictGroup (yonedaGrp.map ρ))
      ((torsorTotalSpace T).obj ((stackActionQuotientTotalMap T α).obj wX).base)
      U s ((stackActionQuotientTotalMap T α).obj wX).fiber =
      (eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op U⟩) B.restrict)).toFunctor.obj
        ((φ.app (J.obj ⟨op U⟩)).toFunctor.obj
          ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
            K.obj ⟨op U⟩) A.restrict.symm)).toFunctor.obj ξ)) := by
  intro J α ξ
  rw [coherentEquivariantMap_at_totalMap T α wX U s]
  rw [pseudofunctor_cast_app_obj]
  let JT := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
  have hobj : ((JT.whiskerLeft α).app ⟨op U⟩).toFunctor.obj
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op U⟩) (A.restrictGroup (yonedaGrp.map ρ)).restrict.symm)).toFunctor.obj ξ) =
      (φ.app (J.obj ⟨op U⟩)).toFunctor.obj
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) A.restrict.symm)).toFunctor.obj ξ) := by
    change (α.app (JT.obj ⟨op U⟩)).toFunctor.obj _ = _
    dsimp only [α]
    rw [CoherentGroupPresheafAction.restrictGroupHom_app_obj]
    rfl
  exact congrArg (fun x => (eqToHom (congrArg
    (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) => K.obj ⟨op U⟩)
    (B.restrictGroup (yonedaGrp.map ρ)).restrict)).toFunctor.obj x) hobj

private theorem eval_restrictGroupHom_comp_eqToHom
    {S : Scheme.{0}} (G T : Grp (Over S)) (ρ : T ⟶ G) (Y : Over S) [ModObj G.X Y]
    {F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂)
    (rep : F₂ = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y))
    (e : B.action = (schemeActionPoints G Y ⋙ discreteCat.{0, 1}).toPseudofunctor')
    (ev : A.action ⟶ (schemeActionPoints G Y ⋙ discreteCat.{0, 1}).toPseudofunctor')
    (U : Over S)
    (wX : StackActionQuotientTotal T (A.restrictGroup (yonedaGrp.map ρ)))
    (s : U ⟶ ((torsorTotalSpace T).obj wX.base).X) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := B) (ev ≫ eqToHom e.symm)
    let ξ : F₁.obj ⟨op U⟩ :=
      coherentEquivariantMap_at T (A.restrictGroup (yonedaGrp.map ρ))
        ((torsorTotalSpace T).obj wX.base) U s wX.fiber
    ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op U⟩) rep)).toFunctor.obj
      (coherentEquivariantMap_at T (B.restrictGroup (yonedaGrp.map ρ))
        ((torsorTotalSpace T).obj ((stackActionQuotientTotalMap T α).obj wX).base)
        U s ((stackActionQuotientTotalMap T α).obj wX).fiber)).down.as =
      ((ev.app (J.obj ⟨op U⟩)).toFunctor.obj
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) A.restrict.symm)).toFunctor.obj ξ)).down.as := by
  intro J α ξ
  have h1 := congrArg (fun z =>
    ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
      K.obj ⟨op U⟩) rep)).toFunctor.obj z).down.as)
    (eval_restrictGroupHom_id G T ρ A B (ev ≫ eqToHom e.symm) U wX s)
  refine h1.trans ?_
  rw [strongTrans_comp_eqToHom_app_obj e.symm ev (J.obj ⟨op U⟩)]
  rw [cat_eqToHom_comp_obj, cat_eqToHom_comp_obj]
  have hrfl : (((eqToHom (rfl : ((schemeActionPoints G Y ⋙ discreteCat.{0, 1}).toPseudofunctor').obj
      (J.obj ⟨op U⟩) =
      (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y)).obj ⟨op U⟩)).toFunctor.obj
      ((ev.app (J.obj ⟨op U⟩)).toFunctor.obj
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) A.restrict.symm)).toFunctor.obj ξ)))).down.as =
      ((ev.app (J.obj ⟨op U⟩)).toFunctor.obj
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) A.restrict.symm)).toFunctor.obj ξ)).down.as := rfl
  exact hrfl

/-- Total-space evaluation at a torsor section commutes with restriction along
any homomorphism from a split torus, including a change of rank. -/
theorem stableMapChowEvaluation_totalMap_along
    (Y : SmoothProjectiveComplexVariety) (G : Grp (Over S0)) (hT : IsSplitTorusOver G)
    [ModObj G.X Y.over] [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ G) (k : Fin n) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let Xs := stableMapEquivariantChowStack Y G hT n β ρ
    let Z := schemeActionEquivariantChowStack G Y.over ρ
    let α := stableMapChowEvaluation Y G hT n β ρ k
    ∀ (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
      (wX : StackActionQuotientTotal T Xs.action) (U : Over S0)
      (s : U ⟶ ((torsorTotalSpace T).obj wX.base).X),
      letI := degreeStableMapProperty_isClosed Y n β
      let ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ :=
        coherentEquivariantMap_at T Xs.action ((torsorTotalSpace T).obj wX.base) U s wX.fiber
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) rep)).toFunctor.obj
        (coherentEquivariantMap_at T Z.action
          ((torsorTotalSpace T).obj ((stackActionQuotientTotalMap T α).obj wX).base)
          U s ((stackActionQuotientTotalMap T α).obj wX).fiber)).down.as =
        degreeEvaluationOver Y n β U k ξ := by
  intro T Xs Z α rep wX U s
  let _ := degreeStableMapProperty_isClosed Y n β
  let A := degreeStableMapCoherentAction Y G hT n β
  let target := stackActionQuotient_ofScheme G Y.over
  let B := target.choose_spec.choose
  let e := target.choose_spec.choose_spec.2.1
  let ev := (stableMapLabelledEvaluation Y G hT n β k).choose
  exact (eval_restrictGroupHom_comp_eqToHom G T ρ Y.over A B rep e ev U wX s).trans
    ((stableMapLabelledEvaluation Y G hT n β k).choose_spec.1 U _)

/-- Evaluating the postcomposition by `stableMapChowEvaluation` at a section `s` of a
`T₁`-torsor recovers `degreeEvaluationOver` of the stable map obtained at `s`. -/
theorem stableMapChowEvaluation_at_totalMap
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (k : Fin n) :
    let hT : IsSplitTorusOver T1 :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let Xs := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    let Z := schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)
    let α := stableMapChowEvaluation Y T1 hT n β (𝟙 T1) k
    ∀ (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
      (wX : StackActionQuotientTotal T1 Xs.action) (U : Over S0)
      (s : U ⟶ ((torsorTotalSpace T1).obj wX.base).X),
      letI := degreeStableMapProperty_isClosed Y n β
      let ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ :=
        coherentEquivariantMap_at T1 Xs.action ((torsorTotalSpace T1).obj wX.base) U s wX.fiber
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) rep)).toFunctor.obj
        (coherentEquivariantMap_at T1 Z.action
          ((torsorTotalSpace T1).obj ((stackActionQuotientTotalMap T1 α).obj wX).base)
          U s ((stackActionQuotientTotalMap T1 α).obj wX).fiber)).down.as =
        degreeEvaluationOver Y n β U k ξ := by
  intro hT
  exact stableMapChowEvaluation_totalMap_along Y T1 hT n β (𝟙 T1) k

end HodgeAtoms.Stack
