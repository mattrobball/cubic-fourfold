module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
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

/-- The comparison in top degree along a square is the prescribed
composition of étale module comparison maps. -/
theorem bigJFixed_homology_square {X Y Z V : StackInGroupoids.{u}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Y)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Z)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing V)))]
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (a : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (s : V.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (θ : s ≫ m ≅ a ≫ t) :
    let κ := (etaleModuleCompIso t a hX hY hV).symm ≪≫
      (etaleModuleTwoIso θ hX hV).symm ≪≫ etaleModuleCompIso m s hX hZ hV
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
  intro κ n L hL ht hm
  have paste_two {C : Type (u + 2)} [Category.{u + 1} C] {a b c d e f : C} {z : a ⟶ c} {x : a ⟶ b} {v : b ⟶ c}
      {r : c ⟶ d} {q : b ⟶ e} {k : e ⟶ d} {p : a ⟶ f} {k' : f ⟶ e} (h₀ : z = x ≫ v) (h₁ : v ≫ r = q ≫ k)
      (h₂ : x ≫ q = p ≫ k') : z ≫ r = p ≫ k' ≫ k := by
    rw [h₀, Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc]
  have inv_square {C : Type (u + 2)} [Category.{u + 1} C] {a b c d : C} (E : a ≅ b) {r : b ⟶ c} {p : a ⟶ d} (k : d ≅ c)
      (h : E.hom ≫ r = p ≫ k.hom) : E.inv ≫ p = r ≫ k.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have comp {Y : StackInGroupoids.{u}}
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing Y)))]
      (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom V Y)
      (hY : IsDeligneMumford Y) (hF : ((dmStackDerivedPullback f hX hY).obj L).IsLE n) :
        (DerivedCategory.homologyFunctor _ n).map ((dmDerivedPullbackCompIso f g hX hY hV).hom.app L) ≫
            (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism g hY hV) _ n hF).hom ≫
              Mod[Y, V; g, hY, hV].map
                (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism f hX hY) L n hL).hom =
          (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism (X := X) (X' := V) (g.vcomp f) hX hV)
              L n hL).hom ≫ (etaleModuleCompIso f g hX hY hV).hom.app ((DerivedCategory.homologyFunctor _ n).obj L) := by
    rw [etaleModuleCompIso_eq]
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hY hV
    have h₁ := derivedPullbackTopHomologyIso_composition.{u + 1} F G n hL hF
    have h₂ := derivedPullbackTopHomologyIso_twoIso.{u + 1} (etaleRingedToposCompositionIso f g hX hY hV) n hL
    exact paste_two (Functor.map_comp _ _ _) h₁ h₂
  have h₂ := derivedPullbackTopHomologyIso_twoIso.{u + 1} (etaleRingedToposTwoCellIso hX hV θ) n hL
  unfold κ
  rw [etaleModuleTwoIso_eq]
  have e₁ := inv_square ((DerivedCategory.homologyFunctor _ n).mapIso ((dmDerivedPullbackCompIso t a hX hY hV).app L))
    ((etaleModuleCompIso t a hX hY hV).app ((DerivedCategory.homologyFunctor _ n).obj L)) (comp t a hY ht)
  have e₂ := inv_square ((DerivedCategory.homologyFunctor _ n).mapIso ((dmEtaleDerivedTwoMorphism hX hV θ).app L))
    ((modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hV θ)).app ((DerivedCategory.homologyFunctor _ n).obj L)) (h₂)
  exact (paste_two (Functor.map_comp _ _ _) (paste_two (Functor.map_comp _ _ _) (comp m s hZ hm) e₂) e₁).trans
    (Category.assoc _ _ _)

end HodgeAtoms.Stack
