module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

private theorem bigJFixed_pasted_lift
    {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ C} (u : F ≅ 𝟭 C) (G : D ⥤ C)
    {W W' X Z P : C} {Y A N : D}
    (a : W ≅ F.obj X) (r : W ≅ W') (z : W' ≅ G.obj Y)
    (f : X ⟶ Z) (q : F.obj Z ⟶ P) (g : Y ⟶ N) (s : G.obj N ⟶ P)
    (eq : a.hom ≫ F.map f ≫ q = r.hom ≫ z.hom ≫ G.map g ≫ s)
    (i : A ≅ Y) (d : A ⟶ N) (hi : i.hom ≫ g = d) :
    ∃ j : X ≅ G.obj A, f ≫ u.inv.app Z ≫ q = j.hom ≫ G.map d ≫ s := by
  refine ⟨u.symm.app X ≪≫ a.symm ≪≫ r ≪≫ z ≪≫ (G.mapIso i).symm, ?_⟩
  have h : f ≫ u.inv.app Z = u.inv.app X ≫ F.map f := u.inv.naturality f
  dsimp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← hi, ← Category.assoc, h, Category.assoc, G.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc,
    ← eq]

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option hygiene false in
set_option quotPrecheck false in
local notation "Mod" X:arg => SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (St X)))

set_option backward.isDefEq.respectTransparency false in
/-- Compare the evaluation differential followed by projection to the prestable
base with the differential on the universal curve evaluated on the section. -/
theorem bigJFixed_evaluation_descent
    {S Y M U B C : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hS : IsAlgebraicStack S) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {y : St Y ⟶ St S} {f : St M ⟶ St S}
    {ρ : St U ⟶ St C} {p : St M ⟶ St B}
    {ev : St M ⟶ St Y} {F : St U ⟶ St Y} {σ : St M ⟶ St U}
    {h : St C ⟶ St S} {t : St B ⟶ St C} {b : St B ⟶ St S}
    (uniq : ∀ {a b : St M ⟶ St S} (x y : a ≅ b), x = y)
    (e : ev ≫ y ≅ f ≫ 𝟙 _) (eF : F ≫ y ≅ ρ ≫ h)
    (v : σ ≫ ρ ≅ p ≫ t) (w : 𝟙 _ ≫ f ≅ p ≫ b)
    (θ : ev ≅ σ ≫ F) (β : b ≅ t ≫ h)
    (K : RelativeDmCotangentPresentation y) (L : RelativeDmCotangentPresentation f)
    (N : RelativeDmCotangentPresentation ρ) (P : RelativeDmCotangentPresentation p)
    (Q : RelativeDmCotangentPresentationMap (X := M) (S := S) (X' := M) (S' := B) L P (𝟙 _) b w)
    [HasDerivedCategory.{u + 1} (Mod Y)] [HasDerivedCategory.{u + 1} (Mod M)]
    [HasDerivedCategory.{u + 1} (Mod U)]
    {A : DerivedCategory (Mod U)} (d : A ⟶ N.cotangentObject hU hC)
    (i : A ≅ (dmStackDerivedPullback F hY hU).obj (K.cotangentObject hY hS))
    (hi : i.hom ≫ (RelativeDmCotangentDescent hY hU hS hC y ρ F h eF K N).val = d) :
    ∃ j : (dmStackDerivedPullback ev hY hM).obj (K.cotangentObject hY hS) ≅
        (dmStackDerivedPullback σ hU hM).obj A,
      (RelativeDmCotangentDescent hY hM hS hS y f ev (𝟙 _) e K L).val ≫
        relativeDmCotangentChangeBaseMap b w Q hM hB hS =
      j.hom ≫ (dmStackDerivedPullback σ hU hM).map d ≫
        (RelativeDmCotangentDescent hU hM hC hB ρ p σ t v N P).val := by
  rw [relativeDmCotangentChangeBaseMap_eq_descent b w Q hM hB hS]
  let α := Bicategory.leftUnitor ev ≪≫ θ
  let γ := Bicategory.rightUnitor b ≪≫ β
  have paste := relativeDmCotangentDescent_comp_eq_comp hY hM hU hM hS hS hC hB
    (f := y) (f₁ := f) (f₂ := ρ) (f₃ := p)
    (g₁ := ev) (h₁ := 𝟙 _) (k₁ := 𝟙 _) (l₁ := b)
    (g₂ := F) (h₂ := h) (k₂ := σ) (l₂ := t)
    (e₁ := e) (e₁' := w) (e₂ := eF) (e₂' := v) α γ
    (by apply uniq) K L N P
  let Z := K.cotangentObject hY hS
  exact bigJFixed_pasted_lift
    (C := DerivedCategory (Mod M)) (D := DerivedCategory (Mod U))
    (F := dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St M)) hM hM)
    (W := (dmStackDerivedPullback ((Pseudofunctor.StrongTrans.id (St M)).vcomp ev) hY hM).obj Z)
    (W' := (dmStackDerivedPullback (σ.vcomp F) hY hM).obj Z)
    (X := (dmStackDerivedPullback ev hY hM).obj Z)
    (Z := L.cotangentObject hM hS) (P := P.cotangentObject hM hB)
    (Y := (dmStackDerivedPullback F hY hU).obj Z) (A := A) (N := N.cotangentObject hU hC)
    (dmDerivedPullbackIdentityIso M hM)
    (dmStackDerivedPullback σ hU hM) ((dmDerivedPullbackCompIso ev (Pseudofunctor.StrongTrans.id (St M)) hY hM hM).app Z)
    ((dmEtaleDerivedTwoMorphism hY hM α).app Z) ((dmDerivedPullbackCompIso F σ hY hU hM).app Z)
    (RelativeDmCotangentDescent hY hM hS hS y f ev (𝟙 _) e K L).val
    (RelativeDmCotangentDescent hM hM hS hB f p (𝟙 _) b w L P).val
    (RelativeDmCotangentDescent hY hU hS hC y ρ F h eF K N).val
    (RelativeDmCotangentDescent hU hM hC hB ρ p σ t v N P).val
    paste i d hi

end HodgeAtoms
