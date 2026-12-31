module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.prism
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy

import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe u v w z t s
set_option backward.isDefEq.respectTransparency false

/-- Any two augmented comparisons with a common base map are homotopic
through the comparison defined by the generator lift. -/
theorem comonadResolutionOverComparison {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] (G : Comonad C) (H : Comonad D) (F : D ⥤ C)
    (L : ∀ {X Y}, (X ⟶ F.obj Y) → (G.obj X ⟶ F.obj (H.obj Y)))
    (hn : ∀ {X X' Y Y'} (f : X ⟶ F.obj Y) (g : X' ⟶ F.obj Y')
      (a : X ⟶ X') (b : Y ⟶ Y'), a ≫ g = f ≫ F.map b →
        G.map a ≫ L g = L f ≫ F.map (H.map b))
    (he : ∀ {X Y} (f : X ⟶ F.obj Y), G.ε.app X ≫ f = L f ≫ F.map (H.ε.app Y))
    (hd : ∀ {X Y} (f : X ⟶ F.obj Y), G.δ.app X ≫ L (L f) = L f ≫ F.map (H.δ.app Y))
    {X : C} {Y : D} (b : X ⟶ F.obj Y) :
    let S := G.simplicialResolution.obj X
    let T := H.simplicialResolution.obj Y
    let A := G.simplicialResolutionAugmentation X
    let B := H.simplicialResolutionAugmentation Y
    let U := S.toOver X A.app (fun a => (A.naturality a).trans (Category.comp_id _)) ⋙ Over.map b
    let V := T.toOver Y B.app (fun a => (B.naturality a).trans (Category.comp_id _)) ⋙ Over.post F
    ∀ f g : U ⟶ V,
      Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g := by
  intro S₀ T₀ A B U V
  let p : ∀ n, (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y) :=
    Nat.rec (motive := fun n =>
      (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y))
      b (fun _ q => L q)
  have face (n) (i : Fin (n+1)) :
      (G.resolutionFace n i).app X ≫ p n =
        p (n+1) ≫ F.map ((H.resolutionFace n i).app Y) := by
    induction n with
    | zero => rw [Fin.eq_zero i, G.resolutionFace_zero_app, H.resolutionFace_zero_app]; exact he b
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
      exact hd b
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        rw [G.resolutionDegeneracy_zero_app, H.resolutionDegeneracy_zero_app]
        exact hd (p (n+1))
      | succ i => rw [G.resolutionDegeneracy_succ_app, H.resolutionDegeneracy_succ_app]; exact hn _ _ _ _ (ih i)
  have aug (n) : (G.resolutionCounit n).app X ≫ b =
      p n ≫ F.map ((H.resolutionCounit n).app Y) := by
    induction n with
    | zero =>
      rw [G.resolutionCounit_zero_app, H.resolutionCounit_zero_app]
      change 𝟙 X ≫ b = b ≫ F.map (𝟙 Y)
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
  have hq (n : SimplexCategoryᵒᵖ) : (G.simplicialResolutionAugmentation X).app n ≫ b =
      q n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n) := by
    obtain ⟨⟨m⟩⟩ := n
    rw [G.simplicialResolutionAugmentation_app, H.simplicialResolutionAugmentation_app]
    exact aug (m+1)
  let r : U ⟶ V := {
    app n := Over.homMk (q n) (hq n).symm
    naturality := by
      intro n m θ
      apply Over.OverMorphism.ext
      exact show W θ.unop from by rw [ht]; trivial }
  suffices ∀ f : U ⟶ V, Nonempty (SimplicialObject.Homotopy r f) by
    intro f g
    exact .trans _ r _ (.symm _ _ (.rel _ _ (this f))) (.rel _ _ (this g))
  intro f
  let q : ∀ n, (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y)
    | 0 => b
    | n+1 => (f.app (op (SimplexCategory.mk n))).left
  have face (n) (i : Fin (n+1)) : (G.resolutionFace n i).app X ≫ q n =
      q (n+1) ≫ F.map ((H.resolutionFace n i).app Y) := by
    cases n with
    | zero =>
      rw [Fin.eq_zero i, G.resolutionFace_zero_app, H.resolutionFace_zero_app]
      have e := Over.w (f.app (op (SimplexCategory.mk 0)))
      change (f.app (op (SimplexCategory.mk 0))).left ≫ F.map ((H.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk 0))) =
        (G.simplicialResolutionAugmentation X).app (op (SimplexCategory.mk 0)) ≫ b at e
      rw [H.simplicialResolutionAugmentation_app_zero, G.simplicialResolutionAugmentation_app_zero] at e
      exact e.symm
    | succ n =>
      rw [← G.simplicialResolution_δ, ← H.simplicialResolution_δ]
      exact congrArg (fun k => k.left) (f.naturality (SimplexCategory.δ i).op)
  have deg (n) (i : Fin (n+1)) : (G.resolutionDegeneracy n i).app X ≫ q (n+2) =
      q (n+1) ≫ F.map ((H.resolutionDegeneracy n i).app Y) := by
    rw [← G.simplicialResolution_σ, ← H.simplicialResolution_σ]
    exact congrArg (fun k => k.left) (f.naturality (SimplexCategory.σ i).op)
  obtain ⟨h, h0, hl, h1, h2, h3, h4, h5⟩ := comonadResolutionPrism G H F (@L) (@hn) (@he) (@hd) q face deg
  have ha (n) (i : Fin (n+1)) :
      h n i ≫ F.map ((H.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk (n+1)))) =
        (G.simplicialResolutionAugmentation X).app (op (SimplexCategory.mk n)) ≫ b := by
    have dst (m) : (H.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk (m+1))) =
        (H.resolutionFace (m+1) 0).app Y ≫
          (H.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk m)) := by
      rw [H.resolutionFace_zero_app, H.simplicialResolutionAugmentation_app,
        H.resolutionCounit_succ_app, H.simplicialResolutionAugmentation_app]
    have z (m) : h m 0 ≫ F.map ((H.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk (m+1)))) =
        (G.simplicialResolutionAugmentation X).app (op (SimplexCategory.mk m)) ≫ b := by
      rw [dst m, F.map_comp, ← Category.assoc]
      exact (congrArg (fun k => k ≫ F.map ((H.simplicialResolutionAugmentation Y).app
        (op (SimplexCategory.mk m)))) (h0 m)).trans (Over.w (f.app _))
    induction n with
    | zero => rw [Fin.eq_zero i]; exact z _
    | succ n ih =>
      cases i using Fin.cases with
      | zero => exact z _
      | succ j =>
        have e : (G.resolutionFace (n+1) 0).app X ≫ h n j =
            h (n+1) j.succ ≫ F.map ((H.resolutionFace (n+2) 0).app Y) := h1 n 0 j (Fin.zero_le _)
        rw [dst (n+1), F.map_comp, ← Category.assoc, ← e, Category.assoc, ih, ← Category.assoc,
          G.resolutionFace_zero_app]
        congr 1
        rw [G.simplicialResolutionAugmentation_app, G.simplicialResolutionAugmentation_app,
          G.resolutionCounit_succ_app (n+1)]
  refine ⟨{ h := fun {n} i => Over.homMk (h n i) (ha n i)
            h_zero_comp_δ_zero := ?_
            h_last_comp_δ_last := ?_
            h_succ_comp_δ_castSucc_of_lt := ?_
            h_succ_comp_δ_castSucc_succ := ?_
            h_castSucc_comp_δ_succ_of_lt := ?_
            h_comp_σ_castSucc_of_le := ?_
            h_comp_σ_succ_of_lt := ?_ }⟩
  · intro n
    apply Over.OverMorphism.ext
    change h n 0 ≫ F.map ((H.simplicialResolution.obj Y).δ 0) = q (n+1)
    rw [H.simplicialResolution_δ]
    exact h0 n
  · intro n
    apply Over.OverMorphism.ext
    change h n (Fin.last n) ≫ F.map ((H.simplicialResolution.obj Y).δ (Fin.last (n+1))) =
      p (n+1)
    rw [H.simplicialResolution_δ]
    exact hl n
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h (n+1) j.succ ≫ F.map ((H.simplicialResolution.obj Y).δ i.castSucc) = (G.simplicialResolution.obj X).δ i ≫ h n j
    simp only [G.simplicialResolution_δ, H.simplicialResolution_δ]
    exact (h1 n i j hij).symm
  · intro n j
    apply Over.OverMorphism.ext
    change h (n+1) j.succ ≫ F.map ((H.simplicialResolution.obj Y).δ j.castSucc.succ) = h (n+1) j.castSucc ≫ F.map ((H.simplicialResolution.obj Y).δ j.castSucc.succ)
    simp only [H.simplicialResolution_δ]
    exact (h2 n j)
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h (n+1) j.castSucc ≫ F.map ((H.simplicialResolution.obj Y).δ i.succ) = (G.simplicialResolution.obj X).δ i ≫ h n j
    simp only [G.simplicialResolution_δ, H.simplicialResolution_δ]
    exact (h3 n i j hij).symm
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h n j ≫ F.map ((H.simplicialResolution.obj Y).σ i.castSucc) = (G.simplicialResolution.obj X).σ i ≫ h (n+1) j.succ
    simp only [G.simplicialResolution_σ, H.simplicialResolution_σ]
    exact (h4 n i j hij).symm
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h n j ≫ F.map ((H.simplicialResolution.obj Y).σ i.succ) = (G.simplicialResolution.obj X).σ i ≫ h (n+1) j.castSucc
    simp only [G.simplicialResolution_σ, H.simplicialResolution_σ]
    exact (h5 n i j hij).symm

/-- A coalgebra structure on the generators gives homotopy uniqueness of augmented comparisons. -/
theorem adjunctionResolutionOverComparison {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] {E : Type t} [Category.{s} E]
    {P : E ⥤ C} {U : C ⥤ E} (A : P ⊣ U) (H : Comonad D) (F : D ⥤ C)
    (k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)))
    (kn : ∀ {Y Z} (b : Y ⟶ Z), U.map (F.map b) ≫ k Z = k Y ≫ U.map (F.map (H.map b)))
    (ke : ∀ Y, k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _)
    (kd : ∀ Y, k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)))
    {X : C} {Y : D} (b : X ⟶ F.obj Y) :
    let S := A.toComonad.simplicialResolution.obj X
    let T := H.simplicialResolution.obj Y
    let aug := A.toComonad.simplicialResolutionAugmentation X
    let B := H.simplicialResolutionAugmentation Y
    let U := S.toOver X aug.app (fun a => (aug.naturality a).trans (Category.comp_id _)) ⋙ Over.map b
    let V := T.toOver Y B.app (fun a => (B.naturality a).trans (Category.comp_id _)) ⋙ Over.post F
    ∀ f g : U ⟶ V,
      Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g := by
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
  exact comonadResolutionOverComparison A.toComonad H F (@L) (@hn) (@he) (@hd) b

end HodgeAtoms.Stack
