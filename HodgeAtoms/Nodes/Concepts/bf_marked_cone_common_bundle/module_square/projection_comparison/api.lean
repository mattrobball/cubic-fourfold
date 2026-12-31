module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.faithful.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.endpoint_paste.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dm_paste.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.cell_paste.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))
variable {X Y Z W : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
  (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves W)]
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "DC" X:max => DerivedCategory (ModuleSheaves X)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic projections after the two descents agree along the marked chart
when the ordinary comparison preserves their conormal endpoints. -/
theorem markedProjectionComparison
    (e : St Y ≌ St X) (g : St Z ⟶ St X)
    (l : St W ⟶ St Y) (k : St W ⟶ St Z) (α : l ≫ e.hom ≅ k ≫ g)
    (K : DC X)
    {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
    (a : A ⥤ D) (b : B ⥤ E) (c : C ⥤ DC W)
    (L P : A ⥤ B) (M : A ⥤ C) (N : B ⥤ C)
    (U V : D ⥤ E) (F : D ⥤ DC W) (G : E ⥤ DC W) [G.Faithful]
    (β : L ≅ P) (δ : U ≅ V) (d : M ≅ P ⋙ N) (t : F ≅ V ⋙ G)
    (m : a ⋙ F ≅ M ⋙ c) (n : b ⋙ G ≅ N ⋙ c) (v : a ⋙ V ≅ P ⋙ b)
    (R : DC Y ⥤ D) (S : DC Z ⥤ E) :
    let r := g ≫ e.inv
    let η := (α_ k g e.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm e.inv ≪≫
      (α_ l e.hom e.inv) ≪≫ Bicategory.whiskerLeftIso l e.unit.symm ≪≫ (ρ_ l)
    let θ := (α_ g e.inv e.hom) ≪≫ Bicategory.whiskerLeftIso g e.counit ≪≫ (ρ_ g)
    let H := dmStackDerivedPullback r hY hZ
    let J := dmStackDerivedPullback l hY hW
    let I := dmStackDerivedPullback k hZ hW
    let T := (dmStackDerivedPullback e.hom hX hY).obj K
    let T' := (dmStackDerivedPullback g hX hZ).obj K
    let τ := (dmDerivedPullbackCompIso e.hom r hX hY hZ).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hX hZ θ).hom.app K
    ∀ (j : J ≅ R ⋙ F) (i : I ≅ S ⋙ G)
      {Q : DC Y} {Q' : DC Z} {A₀ : A} {B₀ : B}
      (z : T ⟶ Q) (z' : T' ⟶ Q') (x : R.obj Q ⟶ a.obj A₀) (y : S.obj Q' ⟶ b.obj B₀)
      (u : J.obj Q ⟶ c.obj (M.obj A₀)) (u' : I.obj Q' ⟶ c.obj (N.obj B₀))
      (p : U.obj (R.obj T) ⟶ S.obj (H.obj T)) (q : L.obj A₀ ⟶ B₀)
      (s : U.obj (a.obj A₀) ⟶ b.obj (L.obj A₀)),
    t.hom.app (a.obj A₀) ≫ G.map (v.hom.app A₀) ≫ n.hom.app (P.obj A₀) =
      m.hom.app A₀ ≫ c.map (d.hom.app A₀) →
    δ.hom.app (a.obj A₀) ≫ v.hom.app A₀ = s ≫ b.map (β.hom.app A₀) →
    F.map x ≫ m.hom.app A₀ = j.inv.app Q ≫ u →
    G.map y ≫ n.hom.app B₀ = i.inv.app Q' ≫ u' →
    j.hom.app T ≫ t.hom.app (R.obj T) ≫ G.map (δ.inv.app (R.obj T) ≫ p) =
      (dmEtaleDerivedTwoMorphism hY hW η).inv.app T ≫
        (dmDerivedPullbackCompIso r k hY hZ hW).hom.app T ≫ i.hom.app (H.obj T) →
    (dmEtaleDerivedTwoMorphism hX hW α).hom.app K ≫
      (dmDerivedPullbackCompIso g k hX hZ hW).hom.app K ≫ I.map z' ≫ u' =
      (dmDerivedPullbackCompIso e.hom l hX hY hW).hom.app K ≫ J.map z ≫ u ≫
        c.map (d.hom.app A₀ ≫ N.map (β.inv.app A₀ ≫ q)) →
    U.map (R.map z ≫ x) ≫ s ≫ b.map q = (p ≫ S.map τ) ≫ S.map z' ≫ y := by
  intro r η θ H J I T T' τ j i Q Q' A₀ B₀ z z' x y u u' p q s ht hs hx hy hj he
  have hh := markedDerivedChartPasting hX hY hZ hW e.hom g r l k α η θ
    (markedChartCellPasting e g l k α) K
  let h := (dmEtaleDerivedTwoMorphism hY hW η).inv.app T ≫
    (dmDerivedPullbackCompIso r k hY hZ hW).hom.app T
  have hh' : (dmDerivedPullbackCompIso e.hom l hX hY hW).hom.app K ≫ h ≫ I.map τ =
      (dmEtaleDerivedTwoMorphism hX hW α).hom.app K ≫
        (dmDerivedPullbackCompIso g k hX hZ hW).hom.app K := by
    unfold h
    rw [Category.assoc]
    exact hh
  refine markedFaithfulProjection a b c L P M N U V F G β δ d t m n v _ _ _ q s ht hs ?_
  rw [← Category.assoc (δ.inv.app _)]
  refine markedEndpointPasting R S F G J I j i z z' x y _ _ _ u u' τ
    ((dmDerivedPullbackCompIso e.hom l hX hY hW).app K) h _ _ hx hy ?_ ?_
  · unfold h
    rw [Category.assoc]
    exact hj
  · erw [reassoc_of% hh']
    exact he

end HodgeAtoms.Stack
