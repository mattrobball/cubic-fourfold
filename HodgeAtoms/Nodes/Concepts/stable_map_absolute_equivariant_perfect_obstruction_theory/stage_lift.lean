module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe v u w z t s
set_option backward.isDefEq.respectTransparency false

/-- The comparison obtained by lifting generators, with the recursion retained
on the components of the augmented map. -/
theorem adjunctionResolutionComparison_stages {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] {E : Type t} [Category.{s} E]
    {P : E ⥤ C} {U : C ⥤ E} (A : P ⊣ U) (H : Comonad D) (F : D ⥤ C)
    (k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)))
    (kn : ∀ {Y Z} (b : Y ⟶ Z), U.map (F.map b) ≫ k Z = k Y ≫ U.map (F.map (H.map b)))
    (ke : ∀ Y, k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _)
    (kd : ∀ Y, k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)))
    (Y : D) :
    ∃ p : ∀ n, (A.toComonad.resolutionStage n).obj (F.obj Y) ⟶
        F.obj ((H.resolutionStage n).obj Y),
      p 0 = 𝟙 _ ∧
      (∀ n, (A.homEquiv _ _) (p (n+1)) =
        U.map (p n) ≫ k ((H.resolutionStage n).obj Y)) ∧
      ∃ r : A.toComonad.simplicialResolution.obj (F.obj Y) ⟶ H.simplicialResolution.obj Y ⋙ F,
        (∀ n, (A.toComonad.simplicialResolutionAugmentation (F.obj Y)).app n =
          r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n)) ∧
        ∀ n, r.app (op (SimplexCategory.mk n)) = p (n+1) := by
  let L {X : C} {B : D} (f : X ⟶ F.obj B) : P.obj (U.obj X) ⟶ F.obj (H.obj B) :=
    (A.homEquiv _ _).symm (U.map f ≫ k B)
  have hl {X B} (f : X ⟶ F.obj B) :
      (A.homEquiv _ _) (L f) = U.map f ≫ k B := Equiv.apply_symm_apply _ _
  have hn {X X' B B'} (f : X ⟶ F.obj B) (g : X' ⟶ F.obj B')
      (a : X ⟶ X') (b : B ⟶ B') (h : a ≫ g = f ≫ F.map b) :
      P.map (U.map a) ≫ L g = L f ≫ F.map (H.map b) := by
    apply (A.homEquiv _ _).injective
    rw [A.homEquiv_naturality_left, A.homEquiv_naturality_right, hl, hl,
      ← Category.assoc, ← U.map_comp, h, U.map_comp, Category.assoc, kn, Category.assoc]
  have he {X B} (f : X ⟶ F.obj B) :
      A.counit.app X ≫ f = L f ≫ F.map (H.ε.app B) := by
    apply (A.homEquiv _ _).injective
    rw [A.homEquiv_naturality_right, A.homEquiv_naturality_right, hl,
      Category.assoc, ke, Category.comp_id, A.homEquiv_unit, A.right_triangle_components,
      Category.id_comp]
  have hd {X B} (f : X ⟶ F.obj B) :
      P.map (A.unit.app (U.obj X)) ≫ L (L f) = L f ≫ F.map (H.δ.app B) := by
    apply (A.homEquiv _ _).injective
    rw [A.homEquiv_naturality_left, A.homEquiv_naturality_right]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [hl, hl,
      ← Category.assoc, ← A.homEquiv_unit, hl, Category.assoc, kd, Category.assoc]
  let G := A.toComonad
  let X := F.obj Y
  let f : X ⟶ F.obj Y := 𝟙 _
  let p : ∀ n, (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y) :=
    Nat.rec (motive := fun n =>
      (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y))
      f (fun _ q => L q)
  have face (n) (i : Fin (n+1)) :
      (G.resolutionFace n i).app X ≫ p n =
        p (n+1) ≫ F.map ((H.resolutionFace n i).app Y) := by
    induction n with
    | zero => rw [Fin.eq_zero i, G.resolutionFace_zero_app, H.resolutionFace_zero_app]; exact he f
    | succ n ih =>
      cases i using Fin.cases with
      | zero => rw [G.resolutionFace_zero_app, H.resolutionFace_zero_app]; exact he (p (n+1))
      | succ i => rw [G.resolutionFace_succ_app, H.resolutionFace_succ_app]; exact hn _ _ _ _ (ih i)
  have deg (n) (i : Fin (n+1)) :
      (G.resolutionDegeneracy n i).app X ≫ p (n+2) =
        p (n+1) ≫ F.map ((H.resolutionDegeneracy n i).app Y) := by
    induction n with
    | zero =>
      rw [Fin.eq_zero i, G.resolutionDegeneracy_zero_app, H.resolutionDegeneracy_zero_app]
      exact hd f
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        rw [G.resolutionDegeneracy_zero_app, H.resolutionDegeneracy_zero_app]
        exact hd (p (n+1))
      | succ i => rw [G.resolutionDegeneracy_succ_app, H.resolutionDegeneracy_succ_app]; exact hn _ _ _ _ (ih i)
  have aug (n) : (G.resolutionCounit n).app X ≫ f =
      p n ≫ F.map ((H.resolutionCounit n).app Y) := by
    induction n with
    | zero =>
      rw [G.resolutionCounit_zero_app, H.resolutionCounit_zero_app]
      change 𝟙 X ≫ f = f ≫ F.map (𝟙 Y)
      simp only [F.map_id, Category.comp_id, Category.id_comp]
    | succ n ih =>
      have ep : G.ε.app ((G.resolutionStage n).obj X) ≫ p n =
          p (n+1) ≫ F.map (H.ε.app ((H.resolutionStage n).obj Y)) := he (p n)
      rw [G.resolutionCounit_succ_app, H.resolutionCounit_succ_app, Category.assoc,
        ih, ← Category.assoc, ep, Category.assoc, F.map_comp]
  let S := G.simplicialResolution.obj X
  let T := H.simplicialResolution.obj Y ⋙ F
  let q : ∀ n, S.obj n ⟶ T.obj n := fun n => p (n.unop.len+1)
  let W : MorphismProperty SimplexCategory := fun a b θ =>
    S.map θ.op ≫ q (op a) = q (op b) ≫ T.map θ.op
  have : W.IsMultiplicative := {
    id_mem := by intro a; simp [W]
    comp_mem := by
      intro a b c g h hg hh
      unfold W at *
      rw [op_comp, S.map_comp, T.map_comp, Category.assoc, hg, ← Category.assoc, hh,
        Category.assoc] }
  have ht : W = ⊤ := by
    apply SimplexCategory.morphismProperty_eq_top
    · intro n i
      change (G.simplicialResolution.obj X).δ i ≫ p (n+1) =
        p (n+2) ≫ F.map ((H.simplicialResolution.obj Y).δ i)
      rw [G.simplicialResolution_δ, H.simplicialResolution_δ]
      exact face _ _
    · intro n i
      change (G.simplicialResolution.obj X).σ i ≫ p (n+2) =
        p (n+1) ≫ F.map ((H.simplicialResolution.obj Y).σ i)
      rw [G.simplicialResolution_σ, H.simplicialResolution_σ]
      exact deg _ _
  have hq (n : SimplexCategoryᵒᵖ) : (G.simplicialResolutionAugmentation X).app n ≫ f =
      q n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n) := by
    obtain ⟨⟨m⟩⟩ := n
    rw [G.simplicialResolutionAugmentation_app, H.simplicialResolutionAugmentation_app]
    exact aug (m+1)
  have nat : ∀ ⦃a b⦄ (θ : a ⟶ b), S.map θ ≫ q b = q a ≫ T.map θ := by
    intro a b θ
    exact show W θ.unop from by rw [ht]; trivial
  exact ⟨p, rfl, fun n => hl (p n), { app := q, naturality := nat },
    fun n => (Category.comp_id _).symm.trans (hq n), fun _ => rfl⟩

end HodgeAtoms.Stack
