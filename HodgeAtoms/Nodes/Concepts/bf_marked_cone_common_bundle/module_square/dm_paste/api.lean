module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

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

/-- Compare the two derived pullbacks of a marked chart by pasting its two triangles. -/
theorem markedDerivedChartPasting (f : St Y ⟶ St X) (g : St Z ⟶ St X) (r : St Z ⟶ St Y)
    (l : St W ⟶ St Y) (k : St W ⟶ St Z) (α : l ≫ f ≅ k ≫ g)
    (β : k ≫ r ≅ l) (θ : r ≫ f ≅ g)
    (h : Bicategory.whiskerRightIso β f ≪≫ α = (α_ k r f) ≪≫ Bicategory.whiskerLeftIso k θ)
    (K : DerivedCategory (ModuleSheaves X)) :
    (dmDerivedPullbackCompIso f l hX hY hW).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hY hW β).inv.app ((dmStackDerivedPullback f hX hY).obj K) ≫
      (dmDerivedPullbackCompIso r k hY hZ hW).hom.app ((dmStackDerivedPullback f hX hY).obj K) ≫
      (dmStackDerivedPullback k hZ hW).map ((dmDerivedPullbackCompIso f r hX hY hZ).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hZ θ).hom.app K) =
    (dmEtaleDerivedTwoMorphism hX hW α).hom.app K ≫
      (dmDerivedPullbackCompIso g k hX hZ hW).hom.app K := by
  have hc := congrArg (fun a => (dmEtaleDerivedTwoMorphism hX hW a).hom.app K) h
  rw [dmEtaleDerivedTwoMorphism_trans_app, dmEtaleDerivedTwoMorphism_trans_app] at hc
  apply (cancel_epi ((dmEtaleDerivedTwoMorphism hX hW (Bicategory.whiskerRightIso β f)).hom.app K)).mp
  rw [← Category.assoc, dmDerivedPullbackCompIso_whiskerRight_app hX hY hW,
    Category.assoc, Iso.hom_inv_id_app_assoc, ← Category.assoc _ ((dmEtaleDerivedTwoMorphism hX hW α).hom.app K),
    hc, Category.assoc _ ((dmEtaleDerivedTwoMorphism hX hW (Bicategory.whiskerLeftIso k θ)).hom.app K),
    dmDerivedPullbackCompIso_whiskerLeft_app hX hZ hW, ← Category.assoc,
    ← dmDerivedPullbackCompIso_assoc_app hX hY hZ hW]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]
end HodgeAtoms.Stack
