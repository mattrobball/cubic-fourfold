module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe v u w z
set_option backward.isDefEq.respectTransparency false

/-- A lifting operation respecting squares, counits and comultiplication compares
the augmented simplicial resolutions of the two comonads. -/
theorem comonadResolutionComparisonWithIso {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] (G : Comonad C) (H : Comonad D) (F : D ⥤ C)
    (L : ∀ {X Y}, (X ⟶ F.obj Y) → (G.obj X ⟶ F.obj (H.obj Y)))
    (hn : ∀ {X X' Y Y'} (f : X ⟶ F.obj Y) (g : X' ⟶ F.obj Y')
      (a : X ⟶ X') (b : Y ⟶ Y'), a ≫ g = f ≫ F.map b →
        G.map a ≫ L g = L f ≫ F.map (H.map b))
    (he : ∀ {X Y} (f : X ⟶ F.obj Y), G.ε.app X ≫ f = L f ≫ F.map (H.ε.app Y))
    (hd : ∀ {X Y} (f : X ⟶ F.obj Y), G.δ.app X ≫ L (L f) = L f ≫ F.map (H.δ.app Y))
    {X Y} (f : X ⟶ F.obj Y) :
    ∃ r : G.simplicialResolution.obj X ⟶ H.simplicialResolution.obj Y ⋙ F,
      ((IsIso f ∧ ∀ {W Z} (b : W ⟶ F.obj Z), IsIso b → IsIso (L b)) → IsIso r) ∧
      ∀ n, (G.simplicialResolutionAugmentation X).app n ≫ f =
        r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n) := by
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
      rw [F.map_id, Category.comp_id, Category.id_comp]
    | succ n ih =>
      rw [G.resolutionCounit_succ_app, H.resolutionCounit_succ_app, Category.assoc,
        ih, ← Category.assoc, he (p n), Category.assoc, F.map_comp]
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
  refine ⟨{ app := q, naturality := nat }, ?_, hq⟩
  rintro ⟨hf, hl⟩
  have hp : ∀ n, IsIso (p n) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih => exact hl (p n) ih
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  exact fun n => hp (n.unop.len+1)

/-- A lifting operation respecting squares, counits and comultiplication compares
the augmented simplicial resolutions of the two comonads. -/
theorem comonadResolutionComparison {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] (G : Comonad C) (H : Comonad D) (F : D ⥤ C)
    (L : ∀ {X Y}, (X ⟶ F.obj Y) → (G.obj X ⟶ F.obj (H.obj Y)))
    (hn : ∀ {X X' Y Y'} (f : X ⟶ F.obj Y) (g : X' ⟶ F.obj Y')
      (a : X ⟶ X') (b : Y ⟶ Y'), a ≫ g = f ≫ F.map b →
        G.map a ≫ L g = L f ≫ F.map (H.map b))
    (he : ∀ {X Y} (f : X ⟶ F.obj Y), G.ε.app X ≫ f = L f ≫ F.map (H.ε.app Y))
    (hd : ∀ {X Y} (f : X ⟶ F.obj Y), G.δ.app X ≫ L (L f) = L f ≫ F.map (H.δ.app Y))
    {X Y} (f : X ⟶ F.obj Y) :
    ∃ r : G.simplicialResolution.obj X ⟶ H.simplicialResolution.obj Y ⋙ F,
      ∀ n, (G.simplicialResolutionAugmentation X).app n ≫ f =
        r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n) := by
  obtain ⟨r, _, hr⟩ := comonadResolutionComparisonWithIso G H F L hn he hd f
  exact ⟨r, hr⟩

end HodgeAtoms.Stack
