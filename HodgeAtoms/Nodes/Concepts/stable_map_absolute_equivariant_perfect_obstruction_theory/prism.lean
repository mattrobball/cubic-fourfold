module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe v u w z
set_option backward.isDefEq.respectTransparency false

/-- A simplicial lift of the augmentation is homotopic to the iterated generator lift. -/
theorem comonadResolutionPrism {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] (G : Comonad C) (H : Comonad D) (F : D ⥤ C)
    (L : ∀ {X Y}, (X ⟶ F.obj Y) → (G.obj X ⟶ F.obj (H.obj Y)))
    (hn : ∀ {X X' Y Y'} (f : X ⟶ F.obj Y) (g : X' ⟶ F.obj Y')
      (a : X ⟶ X') (b : Y ⟶ Y'), a ≫ g = f ≫ F.map b →
        G.map a ≫ L g = L f ≫ F.map (H.map b))
    (he : ∀ {X Y} (f : X ⟶ F.obj Y), G.ε.app X ≫ f = L f ≫ F.map (H.ε.app Y))
    (hd : ∀ {X Y} (f : X ⟶ F.obj Y), G.δ.app X ≫ L (L f) = L f ≫ F.map (H.δ.app Y))
    {X Y} (q : ∀ n, (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y))
    (face : ∀ n i, (G.resolutionFace n i).app X ≫ q n =
        q (n+1) ≫ F.map ((H.resolutionFace n i).app Y))
    (deg : ∀ n i, (G.resolutionDegeneracy n i).app X ≫ q (n+2) =
        q (n+1) ≫ F.map ((H.resolutionDegeneracy n i).app Y)) :
    let p : ∀ n, (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y) :=
      Nat.rec (motive := fun n =>
        (G.resolutionStage n).obj X ⟶ F.obj ((H.resolutionStage n).obj Y))
        (q 0) (fun _ r => L r)
    ∃ h : ∀ n, Fin (n+1) → ((G.resolutionStage (n+1)).obj X ⟶
        F.obj ((H.resolutionStage (n+2)).obj Y)),
      (∀ n, h n 0 ≫ F.map ((H.resolutionFace (n+1) 0).app Y) = q (n+1)) ∧
      (∀ n, h n (Fin.last n) ≫ F.map ((H.resolutionFace (n+1) (Fin.last (n+1))).app Y) = p (n+1)) ∧
      (∀ n (i : Fin (n+2)) (j : Fin (n+1)), i ≤ j.castSucc →
        (G.resolutionFace (n+1) i).app X ≫ h n j =
        h (n+1) j.succ ≫ F.map ((H.resolutionFace (n+2) i.castSucc).app Y)) ∧
      (∀ n (j : Fin (n+1)),
        h (n+1) j.succ ≫ F.map ((H.resolutionFace (n+2) j.castSucc.succ).app Y) =
        h (n+1) j.castSucc ≫ F.map ((H.resolutionFace (n+2) j.castSucc.succ).app Y)) ∧
      (∀ n (i : Fin (n+2)) (j : Fin (n+1)), j.castSucc < i →
        (G.resolutionFace (n+1) i).app X ≫ h n j =
        h (n+1) j.castSucc ≫ F.map ((H.resolutionFace (n+2) i.succ).app Y)) ∧
      (∀ n (i j : Fin (n+1)), i ≤ j →
        (G.resolutionDegeneracy n i).app X ≫ h (n+1) j.succ =
        h n j ≫ F.map ((H.resolutionDegeneracy (n+1) i.castSucc).app Y)) ∧
      (∀ n (i j : Fin (n+1)), j ≤ i →
        (G.resolutionDegeneracy n i).app X ≫ h (n+1) j.castSucc =
        h n j ≫ F.map ((H.resolutionDegeneracy (n+1) i.succ).app Y)) := by
  intro p
  let z (n : ℕ) := G.δ.app ((G.resolutionStage n).obj X) ≫ L (q (n+1))
  let h : ∀ n, Fin (n+1) → ((G.resolutionStage (n+1)).obj X ⟶
      F.obj ((H.resolutionStage (n+2)).obj Y)) :=
    Nat.rec (motive := fun n => Fin (n+1) → ((G.resolutionStage (n+1)).obj X ⟶
      F.obj ((H.resolutionStage (n+2)).obj Y))) (fun _ => z 0)
      (fun n r i => Fin.cases (z (n+1)) (fun j => L (r j)) i)
  have hz (n) : h n 0 = G.δ.app ((G.resolutionStage n).obj X) ≫ L (q (n+1)) := by
    cases n <;> rfl
  have hs (n) (j : Fin (n+1)) : h (n+1) j.succ = L (h n j) := rfl
  have start (n) : h n 0 ≫ F.map ((H.resolutionFace (n+1) 0).app Y) = q (n+1) := by
    rw [hz, H.resolutionFace_zero_app, Category.assoc, ← he, ← Category.assoc,
      G.left_counit]
    exact Category.id_comp _
  have corner (n) : h n 0 ≫ F.map ((H.resolutionFace (n+1) (Fin.succ 0)).app Y) =
      L (q n) := by
    rw [hz n, H.resolutionFace_succ_app, Category.assoc (G.δ.app _), ← hn _ _ _ _ (face n 0),
      G.resolutionFace_zero_app, ← Category.assoc, G.right_counit]
    exact Category.id_comp _
  have liftEq {A B D} (u : A ⟶ F.obj B) (v : A ⟶ F.obj D) (b : B ⟶ D)
      (w : v = u ≫ F.map b) : L v = L u ≫ F.map (H.map b) := by
    simpa using hn u v (𝟙 _) b ((Category.id_comp _).trans w)
  have back (n) (i : Fin (n+1)) :
      (G.resolutionFace (n+1) i.succ).app X ≫ h n 0 =
      h (n+1) 0 ≫ F.map ((H.resolutionFace (n+2) i.succ.succ).app Y) := by
    rw [hz n, hz (n+1), H.resolutionFace_succ_app, Category.assoc (G.δ.app _), ← hn _ _ _ _ (face _ i.succ),
      G.resolutionFace_succ_app]
    exact G.δ.naturality_assoc _ _
  have lastDeg (n) (i : Fin (n+1)) : (G.resolutionDegeneracy n i).app X ≫ h (n+1) 0 =
        h n 0 ≫ F.map ((H.resolutionDegeneracy (n+1) i.succ).app Y) := by
    rw [hz, H.resolutionDegeneracy_succ_app, Category.assoc (G.δ.app _),
      ← hn _ _ _ _ (deg _ i)]
    induction n with
    | zero =>
      rw [Fin.eq_zero i, G.resolutionDegeneracy_zero_app]
      exact (G.coassoc_assoc _ _).symm
    | succ n _ =>
      cases i using Fin.cases with
      | zero =>
        rw [G.resolutionDegeneracy_zero_app]
        exact (G.coassoc_assoc _ _).symm
      | succ i =>
        rw [G.resolutionDegeneracy_succ_app]
        exact G.δ.naturality_assoc _ _
  have mid (n) :
      h (n+1) (Fin.succ 0) ≫ F.map ((H.resolutionFace (n+2) (Fin.succ 0)).app Y) =
      h (n+1) 0 ≫ F.map ((H.resolutionFace (n+2) (Fin.succ 0)).app Y) := by
    refine Eq.trans ?_ (corner (n+1)).symm
    rw [H.resolutionFace_succ_app]
    exact (liftEq _ _ _ (start n).symm).symm
  have both {A B D} (u v : A ⟶ F.obj B) (b : B ⟶ D)
      (w : u ≫ F.map b = v ≫ F.map b) :
      L u ≫ F.map (H.map b) = L v ≫ F.map (H.map b) :=
    (liftEq u _ b rfl).symm.trans (liftEq v _ b w)
  have front (n) :
      G.δ.app ((G.resolutionStage n).obj X) ≫ L (h n 0) =
        h n 0 ≫ F.map (H.δ.app ((H.resolutionStage (n+1)).obj Y)) := by
    let a := G.δ.app ((G.resolutionStage n).obj X)
    have e : G.map a ≫ L (L (q (n+1))) = L (h n 0) := by
      have v := hn (h n 0) (L (q (n+1))) a (𝟙 _) (by rw [F.map_id, Category.comp_id]; exact (hz n).symm)
      rw [H.map_id, F.map_id, Category.comp_id] at v
      exact v
    rw [← e, hz n, Category.assoc (G.δ.app _) (L _), ← hd]
    exact G.coassoc_assoc _ _
  refine ⟨h, start, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact corner 0
    | succ n ih =>
      rw [← Fin.succ_last, ← Fin.succ_last, H.resolutionFace_succ_app]
      exact (liftEq _ _ _ ih.symm).symm
  · intro n
    induction n with
    | zero =>
      intro i j hij
      rw [Fin.eq_zero j, Fin.castSucc_zero] at hij
      rw [le_antisymm hij (Fin.zero_le _), Fin.castSucc_zero, G.resolutionFace_zero_app,
        H.resolutionFace_zero_app]
      exact he (h 0 j)
    | succ n ih =>
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, G.resolutionFace_zero_app, H.resolutionFace_zero_app]
        exact he (h _ j)
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          rw [Fin.castSucc_succ, G.resolutionFace_succ_app, H.resolutionFace_succ_app]
          exact hn _ _ _ _ (ih i j (by simpa [Fin.castSucc_succ] using hij))
  · intro n
    induction n with
    | zero => intro j; rw [Fin.eq_zero j, Fin.castSucc_zero]; exact mid 0
    | succ n ih =>
      intro j
      cases j using Fin.cases with
      | zero => rw [Fin.castSucc_zero]; exact mid _
      | succ j =>
        rw [Fin.castSucc_succ, H.resolutionFace_succ_app]
        exact both _ _ _ (ih j)
  · intro n
    induction n with
    | zero =>
      intro i j hij
      rw [Fin.eq_zero j, Fin.castSucc_zero]
      cases i using Fin.cases with
      | zero => simp at hij
      | succ i => exact back _ _
    | succ n ih =>
      intro i j hij
      cases i using Fin.cases with
      | zero => simp at hij
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [Fin.castSucc_zero]; exact back _ _
        | succ j =>
          rw [Fin.castSucc_succ, G.resolutionFace_succ_app, H.resolutionFace_succ_app]
          exact hn _ _ _ _ (ih i j (by simpa [Fin.castSucc_succ] using hij))
  · intro n
    induction n with
    | zero =>
      intro i j _
      rw [Fin.eq_zero i, Fin.castSucc_zero, G.resolutionDegeneracy_zero_app,
        H.resolutionDegeneracy_zero_app]
      rw [Fin.eq_zero j]; exact front 0
    | succ n ih =>
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, G.resolutionDegeneracy_zero_app, H.resolutionDegeneracy_zero_app]
        cases j using Fin.cases with
        | zero => exact front _
        | succ j => exact hd (h n j)
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          rw [Fin.castSucc_succ, G.resolutionDegeneracy_succ_app, H.resolutionDegeneracy_succ_app]
          exact hn _ _ _ _ (ih i j (by simpa using hij))
  · intro n
    induction n with
    | zero => intro i j _; rw [Fin.eq_zero j]; exact lastDeg _ _
    | succ n ih =>
      intro i j hij
      cases j using Fin.cases with
      | zero => exact lastDeg _ _
      | succ j =>
        cases i using Fin.cases with
        | zero => simp at hij
        | succ i =>
          rw [Fin.castSucc_succ, G.resolutionDegeneracy_succ_app, H.resolutionDegeneracy_succ_app]
          exact hn _ _ _ _ (ih i j (by simpa using hij))

end HodgeAtoms.Stack
