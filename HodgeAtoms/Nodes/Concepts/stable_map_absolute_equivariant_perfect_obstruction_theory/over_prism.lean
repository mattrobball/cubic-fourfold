module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.prism
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe u v
set_option backward.isDefEq.respectTransparency false

/-- Any two maps between standard comonad resolutions over the same
augmentation are related by simplicial homotopies over the target. -/
theorem comonadResolutionOverHomotopy {C : Type u} [Category.{v} C]
    (G : Comonad C) {X Y : C} (b : X ⟶ Y) :
    let S := G.simplicialResolution.obj X
    let T := G.simplicialResolution.obj Y
    let A := G.simplicialResolutionAugmentation X
    let B := G.simplicialResolutionAugmentation Y
    let U := S.toOver X A.app (fun a => (A.naturality a).trans (Category.comp_id _)) ⋙ Over.map b
    let V := T.toOver Y B.app (fun a => (B.naturality a).trans (Category.comp_id _))
    ∀ f g : U ⟶ V,
      Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g := by
  intro S T A B U V
  let r : U ⟶ V := {
    app n := Over.homMk ((G.simplicialResolution.map b).app n)
      (NatTrans.congr_app (G.augmentedSimplicialResolution.map b).w n)
    naturality := by
      intro n m θ
      apply Over.OverMorphism.ext
      exact (G.simplicialResolution.map b).naturality θ }
  suffices ∀ f : U ⟶ V, Nonempty (SimplicialObject.Homotopy r f) by
    intro f g
    exact .trans _ r _ (.symm _ _ (.rel _ _ (this f))) (.rel _ _ (this g))
  intro f
  let q : ∀ n, (G.resolutionStage n).obj X ⟶ (G.resolutionStage n).obj Y
    | 0 => b
    | n+1 => (f.app (op (SimplexCategory.mk n))).left
  have face (n) (i : Fin (n+1)) : (G.resolutionFace n i).app X ≫ q n =
      q (n+1) ≫ (G.resolutionFace n i).app Y := by
    cases n with
    | zero =>
      rw [Fin.eq_zero i, G.resolutionFace_zero_app, G.resolutionFace_zero_app]
      have e := Over.w (f.app (op (SimplexCategory.mk 0)))
      change (f.app (op (SimplexCategory.mk 0))).left ≫ (G.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk 0)) =
        (G.simplicialResolutionAugmentation X).app (op (SimplexCategory.mk 0)) ≫ b at e
      rw [G.simplicialResolutionAugmentation_app_zero, G.simplicialResolutionAugmentation_app_zero] at e
      exact e.symm
    | succ n =>
      rw [← G.simplicialResolution_δ, ← G.simplicialResolution_δ]
      exact congrArg (fun k => k.left) (f.naturality (SimplexCategory.δ i).op)
  have deg (n) (i : Fin (n+1)) : (G.resolutionDegeneracy n i).app X ≫ q (n+2) =
      q (n+1) ≫ (G.resolutionDegeneracy n i).app Y := by
    rw [← G.simplicialResolution_σ, ← G.simplicialResolution_σ]
    exact congrArg (fun k => k.left) (f.naturality (SimplexCategory.σ i).op)
  obtain ⟨h, h0, hl, h1, h2, h3, h4, h5⟩ := comonadResolutionPrism G G (𝟭 C)
    (fun k => G.map k)
    (by intro X X' Y Y' f g a b e; exact (G.map_comp a g).symm.trans ((congrArg G.map e).trans (G.map_comp f b)))
    (fun k => (G.ε.naturality k).symm) (fun k => (G.δ.naturality k).symm) q face deg
  have ha (n) (i : Fin (n+1)) :
      h n i ≫ (G.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk (n+1))) =
        (G.simplicialResolutionAugmentation X).app (op (SimplexCategory.mk n)) ≫ b := by
    have dst (m) : (G.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk (m+1))) =
        (G.resolutionFace (m+1) 0).app Y ≫
          (G.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk m)) := by
      rw [G.resolutionFace_zero_app, G.simplicialResolutionAugmentation_app,
        G.resolutionCounit_succ_app, G.simplicialResolutionAugmentation_app]
    have z (m) : h m 0 ≫ (G.simplicialResolutionAugmentation Y).app (op (SimplexCategory.mk (m+1))) =
        (G.simplicialResolutionAugmentation X).app (op (SimplexCategory.mk m)) ≫ b := by
      rw [dst m, ← Category.assoc]
      exact (congrArg (fun k => k ≫ (G.simplicialResolutionAugmentation Y).app
        (op (SimplexCategory.mk m))) (h0 m)).trans (Over.w (f.app _))
    induction n with
    | zero => rw [Fin.eq_zero i]; exact z _
    | succ n ih =>
      cases i using Fin.cases with
      | zero => exact z _
      | succ j =>
        have e : (G.resolutionFace (n+1) 0).app X ≫ h n j =
            h (n+1) j.succ ≫ (G.resolutionFace (n+2) 0).app Y := h1 n 0 j (Fin.zero_le _)
        rw [dst (n+1), ← Category.assoc, ← e, Category.assoc, ih, ← Category.assoc,
          G.resolutionFace_zero_app]
        congr 1
        rw [G.simplicialResolutionAugmentation_app, G.simplicialResolutionAugmentation_app,
          G.resolutionCounit_succ_app (n+1)]
  let p : ∀ n, (G.resolutionStage n).obj X ⟶ (G.resolutionStage n).obj Y :=
    Nat.rec (motive := fun n => (G.resolutionStage n).obj X ⟶ (G.resolutionStage n).obj Y)
      b (fun _ k => G.map k)
  have hp (n) : p n = (G.resolutionStage n).map b := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg G.map ih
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
    change h n 0 ≫ (G.simplicialResolution.obj Y).δ 0 = q (n+1)
    rw [G.simplicialResolution_δ]
    exact h0 n
  · intro n
    apply Over.OverMorphism.ext
    change h n (Fin.last n) ≫ (G.simplicialResolution.obj Y).δ (Fin.last (n+1)) =
      (G.resolutionStage (n+1)).map b
    rw [G.simplicialResolution_δ, ← hp]
    exact hl n
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h (n+1) j.succ ≫ (G.simplicialResolution.obj Y).δ i.castSucc = (G.simplicialResolution.obj X).δ i ≫ h n j
    simp only [G.simplicialResolution_δ]
    exact (h1 n i j hij).symm
  · intro n j
    apply Over.OverMorphism.ext
    change h (n+1) j.succ ≫ (G.simplicialResolution.obj Y).δ j.castSucc.succ = h (n+1) j.castSucc ≫ (G.simplicialResolution.obj Y).δ j.castSucc.succ
    simp only [G.simplicialResolution_δ]
    exact (h2 n j)
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h (n+1) j.castSucc ≫ (G.simplicialResolution.obj Y).δ i.succ = (G.simplicialResolution.obj X).δ i ≫ h n j
    simp only [G.simplicialResolution_δ]
    exact (h3 n i j hij).symm
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h n j ≫ (G.simplicialResolution.obj Y).σ i.castSucc = (G.simplicialResolution.obj X).σ i ≫ h (n+1) j.succ
    simp only [G.simplicialResolution_σ]
    exact (h4 n i j hij).symm
  · intro n i j hij
    apply Over.OverMorphism.ext
    change h n j ≫ (G.simplicialResolution.obj Y).σ i.succ = (G.simplicialResolution.obj X).σ i ≫ h (n+1) j.castSucc
    simp only [G.simplicialResolution_σ]
    exact (h5 n i j hij).symm

end HodgeAtoms.Stack
