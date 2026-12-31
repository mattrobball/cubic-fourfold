module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

/-!
# The top homology of derived pullbacks and a square of Deligne-Mumford stacks
-/

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)
set_option hygiene false in
set_option quotPrecheck false in
/-- The pullback of module sheaves along the morphism of stacks `f : W' ⟶ W`. -/
local notation "Mod[" W "," W' ";" f "," h₁ "," h₂ "]" =>
  modulePullback.{u + 1} (DmRing W) (DmRing W') (inducedEtaleRingedToposMorphism (X := W) (X' := W') f h₁ h₂)

/-- Pasting of two naturality squares. -/
private theorem paste_two {C : Type*} [Category C] {a b c d e f : C} {z : a ⟶ c} {x : a ⟶ b} {v : b ⟶ c}
    {r : c ⟶ d} {q : b ⟶ e} {k : e ⟶ d} {p : a ⟶ f} {k' : f ⟶ e} (h₀ : z = x ≫ v) (h₁ : v ≫ r = q ≫ k)
    (h₂ : x ≫ q = p ≫ k') : z ≫ r = p ≫ k' ≫ k := by
  rw [h₀, Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc]

/-- A naturality square, read for the inverse maps. -/
private theorem inv_square {C : Type*} [Category C] {a b c d : C} (E : a ≅ b) {r : b ⟶ c} {p : a ⟶ d} (k : d ≅ c)
    (h : E.hom ≫ r = p ≫ k.hom) : E.inv ≫ p = r ≫ k.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Cells

variable {X Y Z : StackInGroupoids.{u}}
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Y)))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Z)))]

/-- The top homology and the comparison of the derived pullback along a composite. -/
private theorem topHomology_compIso (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    ∃ κ : Mod[X, Z; (g.vcomp f), hX, hZ] ≅
        Mod[X, Y; f, hX, hY] ⋙
          Mod[Y, Z; g, hY, hZ],
      ∀ (n : ℤ) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))) (hL : L.IsLE n)
        (hF : ((dmStackDerivedPullback f hX hY).obj L).IsLE n),
        (DerivedCategory.homologyFunctor _ n).map ((dmDerivedPullbackCompIso f g hX hY hZ).hom.app L) ≫
            (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism g hY hZ) _ n hF).hom ≫
              Mod[Y, Z; g, hY, hZ].map
                (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism f hX hY) L n hL).hom =
          (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism (X := X) (X' := Z) (g.vcomp f) hX hZ)
              L n hL).hom ≫ κ.hom.app ((DerivedCategory.homologyFunctor _ n).obj L) := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G := inducedEtaleRingedToposMorphism g hY hZ
  refine ⟨modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫ modulePullbackCompIso.{u + 1} F G,
    fun n L hL hF => ?_⟩
  have h₁ := derivedPullbackTopHomologyIso_composition.{u + 1} F G n hL hF
  have h₂ := derivedPullbackTopHomologyIso_twoIso.{u + 1} (etaleRingedToposCompositionIso f g hX hY hZ) n hL
  exact paste_two (Functor.map_comp _ _ _) h₁ h₂

/-- The top homology and the comparison of the derived pullbacks along isomorphic morphisms. -/
private theorem topHomology_twoCell {f g : StackInGroupoids.Hom Y X} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := StackInGroupoids.toSchPseudofunctor Y)
      (G := StackInGroupoids.toSchPseudofunctor X)) f g) :
    ∃ κ : Mod[X, Y; f, hX, hY] ≅
        Mod[X, Y; g, hX, hY],
      ∀ (n : ℤ) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))) (hL : L.IsLE n),
        (DerivedCategory.homologyFunctor _ n).map ((dmEtaleDerivedTwoMorphism hX hY a).hom.app L) ≫
            (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism g hX hY) L n hL).hom =
          (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism f hX hY) L n hL).hom ≫
            κ.hom.app ((DerivedCategory.homologyFunctor _ n).obj L) :=
  ⟨modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hY a), fun n L hL =>
    derivedPullbackTopHomologyIso_twoIso.{u + 1} (etaleRingedToposTwoCellIso hX hY a) n hL⟩

end Cells

/-- **The top homology of the derived pullbacks along the two sides of a square of Deligne-Mumford stacks**: one
natural isomorphism of the pullbacks of module sheaves gives the comparison in every degree. -/
theorem dmDerivedPullback_topHomology_square {X Y Z V : StackInGroupoids.{u}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Y)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Z)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing V)))]
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (a : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (s : V.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (θ : s ≫ m ≅ a ≫ t) :
    ∃ κ : Mod[X, Y; t, hX, hY] ⋙
          Mod[Y, V; a, hY, hV] ≅
        Mod[X, Z; m, hX, hZ] ⋙
          Mod[Z, V; s, hZ, hV],
      ∀ (n : ℤ) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))) (hL : L.IsLE n)
        (ht : ((dmStackDerivedPullback t hX hY).obj L).IsLE n)
        (hm : ((dmStackDerivedPullback m hX hZ).obj L).IsLE n),
        (DerivedCategory.homologyFunctor _ n).map ((dmDerivedPullbackCompIso t a hX hY hV).inv.app L ≫
              (dmEtaleDerivedTwoMorphism hX hV θ).inv.app L ≫ (dmDerivedPullbackCompIso m s hX hZ hV).hom.app L) ≫
            (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism s hZ hV) _ n hm).hom ≫
              (Mod[Z, V; s, hZ, hV]).map
                (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism m hX hZ) L n hL).hom =
          (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism a hY hV) _ n ht).hom ≫
            (Mod[Y, V; a, hY, hV]).map
                (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism t hX hY) L n hL).hom ≫
              κ.hom.app ((DerivedCategory.homologyFunctor _ n).obj L) := by
  obtain ⟨κ₁, h₁⟩ := topHomology_compIso t a hX hY hV
  obtain ⟨κ₂, h₂⟩ := topHomology_twoCell hX hV θ
  obtain ⟨κ₃, h₃⟩ := topHomology_compIso m s hX hZ hV
  refine ⟨κ₁.symm ≪≫ κ₂.symm ≪≫ κ₃, fun n L hL ht hm => ?_⟩
  have e₁ := inv_square ((DerivedCategory.homologyFunctor _ n).mapIso ((dmDerivedPullbackCompIso t a hX hY hV).app L))
    (κ₁.app ((DerivedCategory.homologyFunctor _ n).obj L)) (h₁ n L hL ht)
  have e₂ := inv_square ((DerivedCategory.homologyFunctor _ n).mapIso ((dmEtaleDerivedTwoMorphism hX hV θ).app L))
    (κ₂.app ((DerivedCategory.homologyFunctor _ n).obj L)) (h₂ n L hL)
  exact (paste_two (Functor.map_comp _ _ _) (paste_two (Functor.map_comp _ _ _) (h₃ n L hL hm) e₂) e₁).trans
    (Category.assoc _ _ _)

end HodgeAtoms.Stack
