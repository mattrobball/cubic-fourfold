module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial

universe w

/-- The unit of the free tower adjunction lifts two sections of equal
augmentation to degree one with equal second faces. -/
theorem towerStage_lift_faces {C : Type w} [SmallCategory C]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R) (V : C) :
    let Y := towerStages a b
    let Q (n : ℕ) := (Y.obj (op (SimplexCategory.mk n))).left.right.right.obj (op V)
    let f (i : Fin 2) := (Y.map (SimplexCategory.δ i).op).left.right.right.app (op V)
    let ε := (Y.obj (op (SimplexCategory.mk 0))).hom.right.right.app (op V)
    ∀ (x y : Q 0), ε x = ε y → ∃ (u v : Q 1), f 0 u = x ∧ f 0 v = y ∧ f 1 u = f 1 v := by
  obtain ⟨L, adj, h⟩ := towerResolution_adjunction A
  change
    let Y := (towerResolution A).obj (towerTarget a b)
    let Q (n : ℕ) := (Y.left.obj (op (SimplexCategory.mk n))).right.right.obj (op V)
    let f (i : Fin 2) := (Y.left.map (SimplexCategory.δ i).op).right.right.app (op V)
    let ε := (Y.hom.app (op (SimplexCategory.mk 0))).right.right.app (op V)
    ∀ (x y : Q 0), ε x = ε y → ∃ (u v : Q 1), f 0 u = x ∧ f 0 v = y ∧ f 1 u = f 1 v
  rw [h]
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let T := towerTarget a b
  let G := adj.toComonad
  let Q (X : Arrow (Under A)) := (U.obj X).2.obj (op V)
  let ev {X Y : Arrow (Under A)} (g : X ⟶ Y) : Q X → Q Y := (U.map g).2.app (op V)
  let s (X : Arrow (Under A)) : Q X → Q (G.obj X) := (adj.unit.app (U.obj X)).2.app (op V)
  have h0 (x : Q (G.obj T)) : ev (G.ε.app (G.obj T)) (s (G.obj T) x) = x := by
    exact congrArg (fun r => r.2.app (op V) x) (adj.right_triangle_components (G.obj T))
  have h1 (x : Q (G.obj T)) :
      s T (ev (G.ε.app T) x) = ev (G.map (G.ε.app T)) (s (G.obj T) x) := by
    exact congrArg (fun r => r.2.app (op V) x) (adj.unit.naturality (U.map (G.ε.app T)))
  have hε : (G.simplicialResolutionAugmentation T).app (op (SimplexCategory.mk 0)) =
      G.ε.app T := by
    rw [G.simplicialResolutionAugmentation_app, G.resolutionCounit_succ_app,
      G.resolutionCounit_zero_app]
    exact Category.comp_id (G.ε.app T)
  have hf₀ : (G.simplicialResolution.obj T).δ (0 : Fin 2) = G.ε.app (G.obj T) := by
    rw [G.simplicialResolution_δ, G.resolutionFace_zero_app]
    rfl
  have hf₁ : (G.simplicialResolution.obj T).δ (1 : Fin 2) = G.map (G.ε.app T) := by
    rw [G.simplicialResolution_δ, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
      G.resolutionFace_succ_app, G.resolutionFace_zero_app]
    rfl
  intro Y Q' f ε x y he
  change ev ((G.simplicialResolutionAugmentation T).app (op (SimplexCategory.mk 0))) x =
    ev ((G.simplicialResolutionAugmentation T).app (op (SimplexCategory.mk 0))) y at he
  rw [hε] at he
  refine ⟨s (G.obj T) x, s (G.obj T) y, ?_, ?_, ?_⟩
  · change ev ((G.simplicialResolution.obj T).δ (0 : Fin 2)) _ = _
    rw [hf₀]
    exact h0 x
  · change ev ((G.simplicialResolution.obj T).δ (0 : Fin 2)) _ = _
    rw [hf₀]
    exact h0 y
  · change ev ((G.simplicialResolution.obj T).δ (1 : Fin 2)) (s (G.obj T) x) =
      ev ((G.simplicialResolution.obj T).δ (1 : Fin 2)) (s (G.obj T) y)
    rw [hf₁]
    exact (h1 x).symm.trans ((congrArg (s T) he).trans (h1 y))

end HodgeAtoms.Stack
