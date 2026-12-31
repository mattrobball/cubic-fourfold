module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.normalized_pasting

public section
set_option autoImplicit false
open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms.Stack

variable {A A' B B' C C' D D' : Type*}
  [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* C] [Category* C'] [Category* D] [Category* D']
  {v : A ⥤ C} {v' : A' ⥤ C'} {f : A ⥤ A'} {g : C ⥤ C'}
  {r : A ⥤ B} {r' : A' ⥤ B'} {l : C ⥤ D} {l' : C' ⥤ D'}
  {w : B ⥤ D} {w' : B' ⥤ D'} {h : B ⥤ B'} {G : D ⥤ D'}
  (c : v ⋙ l ≅ r ⋙ w) (c' : v' ⋙ l' ≅ r' ⋙ w')
  (i : r ⋙ h ≅ f ⋙ r') (j : l ⋙ G ≅ g ⋙ l')
  (s : v ⋙ g ≅ f ⋙ v') (e : h ⋙ w' ≅ w ⋙ G)
  (cube : ∀ X, G.map (c.inv.app X) ≫ j.hom.app (v.obj X) ≫ l'.map (s.hom.app X) =
    e.inv.app (r.obj X) ≫ w'.map (i.hom.app X) ≫ c'.inv.app (f.obj X))
  {res : A ⥤ B} {res' : A' ⥤ B'} (E : r ≅ res) (E' : r' ≅ res')
  {X : A} {Y : A'} (τ : f.obj X ≅ Y)

include cube in
/-- Replacing the restriction functors by isomorphic ones and moving the
second vertex along an isomorphism preserves the marked square. -/
theorem markedDualCubeSquare :
    let p := h.mapIso (E.symm.app X) ≪≫ i.app X ≪≫ r'.mapIso τ ≪≫ E'.app Y
    (w'.map p.inv ≫ e.hom.app (res.obj X)) ≫
        G.map (w.map (E.inv.app X) ≫ c.inv.app X) ≫ j.hom.app (v.obj X) =
      (w'.map (E'.inv.app Y) ≫ c'.inv.app Y) ≫
        l'.map (v'.map τ.inv ≫ s.inv.app X) := by
  intro p
  have core : w'.map (i.inv.app X) ≫ e.hom.app (r.obj X) ≫
      G.map (c.inv.app X) ≫ j.hom.app (v.obj X) =
      c'.inv.app (f.obj X) ≫ l'.map (s.inv.app X) := by
    rw [← cancel_mono (l'.map (s.hom.app X))]
    simp only [Category.assoc, cube X, e.hom_inv_id_app_assoc]
    exact ((i.app X).inv_hom_id_map_assoc w' _).trans
      (congrArg (c'.inv.app (f.obj X) ≫ ·) ((s.app X).inv_hom_id_map l') |>.trans
        (Category.comp_id _)).symm
  have he := e.hom.naturality (E.inv.app X)
  have hc := c'.inv.naturality (τ.inv)
  simp only [Functor.comp_map] at he hc
  dsimp [p]
  simp only [Functor.map_comp, Category.assoc]
  have hE := (h.mapIso (E.app X)).hom_inv_id_map w'
  dsimp at hE
  rw [← reassoc_of% he, reassoc_of% hE, core, reassoc_of% hc]

include cube in
/-- Dualizing the marked square after changing the restrictions gives the
normalized monoidal comparison on the two paths. -/
theorem markedDualCubePasting
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed C'] [MonoidalClosed D']
    [l.Monoidal] [G.Monoidal] [g.Monoidal] [l'.Monoidal]
    (hj : NatTrans.IsMonoidal j.hom)
    {L : C ⥤ D} {K : D ⥤ D'} {H : C ⥤ C'} {L' : C' ⥤ D'}
    (a : l ≅ L) (a' : G ≅ K) (d : g ≅ H) (d' : l' ≅ L')
    (J : L ⋙ K ≅ H ⋙ L')
    (hJ : ∀ T, K.map (a.inv.app T) ≫ a'.inv.app (l.obj T) ≫ j.hom.app T =
      J.hom.app T ≫ L'.map (d.inv.app T) ≫ d'.inv.app (g.obj T))
    (u : (ihom (w.obj (res.obj X))).obj (𝟙_ D) ≅ L.obj ((ihom (v.obj X)).obj (𝟙_ C)))
    (u' : (ihom (w'.obj (res'.obj Y))).obj (𝟙_ D') ≅ L'.obj ((ihom (v'.obj Y)).obj (𝟙_ C')))
    (hu : u.inv = a.inv.app _ ≫ monoidalInternalDualComparison l (v.obj X) ≫
      (pre (w.map (E.inv.app X) ≫ c.inv.app X)).app (𝟙_ _))
    (hu' : u'.inv = d'.inv.app _ ≫ monoidalInternalDualComparison l' (v'.obj Y) ≫
      (pre (w'.map (E'.inv.app Y) ≫ c'.inv.app Y)).app (𝟙_ _)) :
    let p := h.mapIso (E.symm.app X) ≪≫ i.app X ≪≫ r'.mapIso τ ≪≫ E'.app Y
    (a'.inv.app _ ≫ monoidalInternalDualComparison G (w.obj (res.obj X)) ≫
      (pre (w'.map p.inv ≫ e.hom.app (res.obj X))).app (𝟙_ _)) ≫ u'.hom =
      K.map u.hom ≫ J.hom.app _ ≫
        L'.map (d.inv.app _ ≫ monoidalInternalDualComparison g (v.obj X) ≫
          (pre (v'.map τ.inv ≫ s.inv.app X)).app (𝟙_ _)) := by
  intro p
  exact markedNormalizedPasting l G g l' j hj a a' d d' J hJ
    (w.map (E.inv.app X) ≫ c.inv.app X) (v'.map τ.inv ≫ s.inv.app X)
    (w'.map p.inv ≫ e.hom.app (res.obj X)) (w'.map (E'.inv.app Y) ≫ c'.inv.app Y)
    (markedDualCubeSquare c c' i j s e cube E E' τ) u u' hu hu'

end HodgeAtoms.Stack
