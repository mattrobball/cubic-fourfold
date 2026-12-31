module

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.concrete_eqs
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique_exact

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Lift uniqueness for a transformation to a trivial action, comparing components
on the underlying base objects and naturality along the projected arrows. -/
theorem existsUnique_trivialAction_of_lift_eq
    {C : Type 1} [Category.{0} C] (G : Cᵒᵖ ⥤ GrpCat.{0})
    (A' B : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1})
    (A : LocallyDiscrete (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{0, 1})
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (d₀ : A ⟶ (trivialCoherentAction G B).action)
    (ha : ((Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.comp B).comp catULift.{1} =
      (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.comp (B.comp catULift.{1})) :
    let π := (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor
    let B' := (trivialCoherentAction G B).action
    let hB' := trivialCoherentAction_action_eq G B
    ∀ (tr : ∀ a : (LocallyDiscrete (Grothendieck (deloopedPresheaf G))), (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (R : ∀ T : (LocallyDiscrete Cᵒᵖ), B.obj T ⥤ F.obj T)
    (_hRobj : ∀ T : (LocallyDiscrete Cᵒᵖ), ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y)
    (_hRmap : ∀ T : (LocallyDiscrete Cᵒᵖ), ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g)
    (_hWapp : ∀ T : (LocallyDiscrete Cᵒᵖ), (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T)
    (_hRnat : ∀ {T₁ T₂ : LocallyDiscrete Cᵒᵖ} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z))
    (_hWnat : ∀ {T₁ T₂ : LocallyDiscrete Cᵒᵖ} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z)))
    (_hApp₀ : ∀ a : (LocallyDiscrete (Grothendieck (deloopedPresheaf G))),
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B'.obj a ⥤ ULiftHom.{1} (B'.obj a)) ⋙
        (eqToHom (congrArg (fun P : (LocallyDiscrete (Grothendieck (deloopedPresheaf G))) ⥤ᵖ Cat.{0, 1} => (P.comp catULift.{1}).obj a) hB')).toFunctor ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor)
    (_hNat₀ : ∀ {a b : (LocallyDiscrete (Grothendieck (deloopedPresheaf G)))} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((eqToHom (congrArg (fun P : (LocallyDiscrete (Grothendieck (deloopedPresheaf G))) ⥤ᵖ Cat.{0, 1} => P.obj b) hB')).toFunctor.map
          ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ))) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)),
    ∃! d : A ⟶ B',
      let reassoc := eqToHom ha
      let lifted := liftStrongTrans.{1} d ≫ reassoc ≫ π.whiskerLeft W
      (∀ a, (lifted.app a).toFunctor ≍ (ord.app ⟨a.as.base⟩).toFunctor) ∧
      ∀ {a b} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
        (lifted.naturality f).hom.toNatTrans.app ξ ≍
          (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
  intro π B' hB' tr R h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact existsUnique_of_lift_eq_exact π A A' B B' hB' F W ord ha (eqToHom ha)
    HEq.rfl d₀ (fun a => ⟨a.as.base⟩) (deloopedPresheaf_forget_obj_eq G) tr
    R h₁ h₂ h₃ h₄ h₅ h₆ h₇

end HodgeAtoms.Stack
