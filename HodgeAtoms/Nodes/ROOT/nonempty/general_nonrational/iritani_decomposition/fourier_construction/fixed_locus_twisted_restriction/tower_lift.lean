module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_stages

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A map between evaluated towers lifts to the resolutions if each
source stage is free on its generators and both generator maps are
compatible with the comonads. The lifted maps act recursively on generators. -/
theorem bigJFixed_tower_lift
    {C D E V : Type*} [Category* C] [Category* D] [Category* E] [Category* V]
    (G : Comonad C) (H : Comonad D) (U : C ⥤ E) (F : D ⥤ E) (W : E ⥤ V)
    (i : ∀ X, W.obj (U.obj X) ⟶ W.obj (U.obj (G.obj X)))
    (j : ∀ Y, W.obj (F.obj Y) ⟶ W.obj (F.obj (H.obj Y)))
    (free : ∀ X Z (m : W.obj (U.obj X) ⟶ W.obj Z),
      ∃! a : U.obj (G.obj X) ⟶ Z, i X ≫ W.map a = m)
    (ni : ∀ {X Y} (a : X ⟶ Y), i X ≫ W.map (U.map (G.map a)) = W.map (U.map a) ≫ i Y)
    (nj : ∀ {X Y} (a : X ⟶ Y), j X ≫ W.map (F.map (H.map a)) = W.map (F.map a) ≫ j Y)
    (ei : ∀ X, i X ≫ W.map (U.map (G.ε.app X)) = 𝟙 _)
    (ej : ∀ Y, j Y ≫ W.map (F.map (H.ε.app Y)) = 𝟙 _)
    (di : ∀ X, i X ≫ W.map (U.map (G.δ.app X)) = i X ≫ i (G.obj X))
    (dj : ∀ Y, j Y ≫ W.map (F.map (H.δ.app Y)) = j Y ≫ j (H.obj Y))
    {X Y} (f : U.obj X ⟶ F.obj Y) :
    ∃ p : ∀ n, U.obj ((G.resolutionStage n).obj X) ⟶ F.obj ((H.resolutionStage n).obj Y),
      p 0 = f ∧ (∀ n, i ((G.resolutionStage n).obj X) ≫ W.map (p (n+1)) =
        W.map (p n) ≫ j ((H.resolutionStage n).obj Y)) ∧
      ∃ r : G.simplicialResolution.obj X ⋙ U ⟶ H.simplicialResolution.obj Y ⋙ F,
        (∀ n, U.map ((G.simplicialResolutionAugmentation X).app n) ≫ f =
          r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n)) ∧
        ∀ n, r.app (op (SimplexCategory.mk n)) = p (n+1) := by
  let L {X Y} (a : U.obj X ⟶ F.obj Y) :=
    (free X _ (W.map a ≫ j Y)).exists.choose
  have hl {X Y} (a : U.obj X ⟶ F.obj Y) : i X ≫ W.map (L a) = W.map a ≫ j Y :=
    (free X _ (W.map a ≫ j Y)).exists.choose_spec
  have ext {X Z} {a b : U.obj (G.obj X) ⟶ Z}
      (h : i X ≫ W.map a = i X ≫ W.map b) : a = b :=
    (free X Z _).unique h rfl
  have hn {X X' Y Y'} (a : U.obj X ⟶ F.obj Y) (b : U.obj X' ⟶ F.obj Y')
      (x : X ⟶ X') (y : Y ⟶ Y') (h : U.map x ≫ b = a ≫ F.map y) :
      U.map (G.map x) ≫ L b = L a ≫ F.map (H.map y) := by
    apply ext
    rw [W.map_comp, W.map_comp, ← Category.assoc, ni, Category.assoc, hl,
      ← W.map_comp_assoc, h, W.map_comp, Category.assoc, ← nj,
      ← Category.assoc (i X), hl, Category.assoc]
  have he {X Y} (a : U.obj X ⟶ F.obj Y) :
      U.map (G.ε.app X) ≫ a = L a ≫ F.map (H.ε.app Y) := by
    apply ext
    rw [W.map_comp, W.map_comp, ← Category.assoc, ei, Category.id_comp,
      ← Category.assoc, hl, Category.assoc, ej, Category.comp_id]
  have hd {X Y} (a : U.obj X ⟶ F.obj Y) :
      U.map (G.δ.app X) ≫ L (L a) = L a ≫ F.map (H.δ.app Y) := by
    apply ext
    rw [W.map_comp, W.map_comp, ← Category.assoc, di, Category.assoc, hl,
      ← Category.assoc, hl, Category.assoc, ← dj, ← Category.assoc (i X), hl, Category.assoc]
  obtain ⟨p,hp,hq,r,hr,h⟩ := bigJFixed_tower_stages G H U F L hn he hd f
  refine ⟨p,hp,?_,r,hr,h⟩
  intro n
  rw [hq n]
  exact hl (p n)

end HodgeAtoms.Stack
