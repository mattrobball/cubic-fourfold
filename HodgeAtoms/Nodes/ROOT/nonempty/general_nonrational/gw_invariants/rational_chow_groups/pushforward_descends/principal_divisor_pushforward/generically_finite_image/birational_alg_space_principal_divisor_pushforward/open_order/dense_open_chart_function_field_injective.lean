module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.FunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A ring homomorphism given by restriction to the generic chart is injective. -/
@[blueprint "dense_open_chart_function_field_injective"]
theorem denseOpenChartFunctionFieldInjective {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} [IsIntegral U]
    (i : StackInGroupoids.Hom (schemeStack U) X)
    (hi : representableOpenImmersion _ _ i)
    (hFac : let ξ := StackPoints.ofScheme i (genericPoint U)
      ∀ (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T))),
        IsReduced T →
        (∀ t : T, StackPoints.ofObj y t = ξ) →
        ∃ (f : T ⟶ U) (g : T ⟶ Spec U.functionField),
          Nonempty ((i.app (.mk (op T))).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) ∧
            f = g ≫ U.fromSpecStalk (genericPoint U))
    (hHom : ∃ φ : functionField X (StackPoints.ofScheme i (genericPoint U)) →+* U.functionField,
        ∀ (s : functionField X (StackPoints.ofScheme i (genericPoint U))) (T : Scheme.{u})
          (y : X.toSchPseudofunctor.obj (.mk (op T))) (hT : IsReduced T)
          (hy : ∀ t : T, StackPoints.ofObj y t = StackPoints.ofScheme i (genericPoint U))
          (f : T ⟶ U),
          Nonempty ((i.app (.mk (op T))).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) →
          ∀ (g : T ⟶ Spec U.functionField),
            f = g ≫ U.fromSpecStalk (genericPoint U) →
            s.1 ⟨⟨T, y⟩, hT, hy⟩ =
              g.appTop ((Scheme.ΓSpecIso U.functionField).inv (φ s))) :
    Function.Injective (fun s : functionField X (StackPoints.ofScheme i (genericPoint U)) =>
      Classical.choose hHom s) := by
  set φ := Classical.choose hHom with hφdef
  have hspec := Classical.choose_spec hHom
  intro a b hab
  have hφab : φ a = φ b := hab
  apply Subtype.ext
  funext a0
  obtain ⟨⟨T, y⟩, hT, hy⟩ := a0
  have hfac : ∃ (f : T ⟶ U) (g : T ⟶ Spec U.functionField),
        Nonempty ((i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) ∧
        f = g ≫ U.fromSpecStalk (genericPoint U) := by
    exact hFac T y hT hy
  obtain ⟨f, g, hiso, hfg⟩ := hfac
  have ha : a.1 ⟨⟨T, y⟩, hT, hy⟩ =
      g.appTop ((Scheme.ΓSpecIso U.functionField).inv (φ a)) :=
    hspec a T y hT hy f hiso g hfg
  have hb : b.1 ⟨⟨T, y⟩, hT, hy⟩ =
      g.appTop ((Scheme.ΓSpecIso U.functionField).inv (φ b)) :=
    hspec b T y hT hy f hiso g hfg
  rw [ha, hb, hφab]

end HodgeAtoms.Stack
