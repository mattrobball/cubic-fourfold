module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.change_cell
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

/-- The change of section on relative étale cotangents, precomposed with
base change, is the base change of the cotangent map of the section. -/
theorem affineObstruction_change_descent
    {U T S Y Z : StackInGroupoids.{u}}
    (hU : IsDeligneMumford U) (hT : IsDeligneMumford T) (hS : IsAlgebraicStack S)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {p a : T.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {d b : Z.toSchPseudofunctor ⟶ T.toSchPseudofunctor} {l : Y.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {r : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor} {m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (ε : a ≫ q ≅ p ≫ q) (c : d ≫ p ≅ b ≫ p)
    (e : l ≫ q ≅ r ≫ p ≫ q) (lm : m ≫ l ≅ d ≫ a) (rm : m ≫ r ≅ b)
    (h : lm.hom ▷ q ≫ ((α_ d a q) ≪≫ Bicategory.whiskerLeftIso d ε ≪≫
      (α_ d p q).symm ≪≫ Bicategory.whiskerRightIso c q ≪≫ (α_ b p q)).hom =
      (α_ m l q).hom ≫ m ◁ e.hom ≫ (α_ m r (p ≫ q)).inv ≫ rm.hom ▷ (p ≫ q))
    (A : RelativeDmCotangentPresentation q) (B : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation r) (D : RelativeDmCotangentPresentation b)
    [HasDerivedCategory.{u+1} (ModuleSheaves U)] [HasDerivedCategory.{u+1} (ModuleSheaves T)]
    [HasDerivedCategory.{u+1} (ModuleSheaves Y)] [HasDerivedCategory.{u+1} (ModuleSheaves Z)] :
    let L := A.cotangentObject hU hS
    let P := dmStackDerivedPullback m hY hZ
    let E := dmCotangentPresentationIso hY hT r C
    let E' := dmCotangentPresentationIso hZ hT b D
    (dmEtaleDerivedTwoMorphism hU hZ lm.symm).hom.app L ≫
      (dmDerivedPullbackCompIso l m hU hY hZ).hom.app L ≫
      P.map ((RelativeDmCotangentDescent hU hY hS hT.isAlgebraicStack q r l (p ≫ q) e A C).val ≫ E.inv) ≫
      P.map E.hom ≫ (RelativeDmCotangentDescent hY hZ hT.isAlgebraicStack hT.isAlgebraicStack
        r b m (𝟙 _) (rm ≪≫ (ρ_ b).symm) C D).val ≫ E'.inv =
    (dmDerivedPullbackCompIso a d hU hT hZ).hom.app L ≫
      (dmStackDerivedPullback d hT hZ).map
        (RelativeDmCotangentDescent hU hT hS hU.isAlgebraicStack q p a q ε A B).val ≫
      (RelativeDmCotangentDescent hT hZ hU.isAlgebraicStack hT.isAlgebraicStack p b d p c B D).val ≫ E'.inv := by
  intro L P E E'
  have eq := relativeDmCotangentDescent_comp_eq_comp hU hY hT hZ hS hT.isAlgebraicStack
    hU.isAlgebraicStack hT.isAlgebraicStack (e₁ := e) (e₁' := rm ≪≫ (ρ_ b).symm)
    (e₂ := ε) (e₂' := c) lm (λ_ (p ≫ q)) (affineObstruction_change_cell ε c e lm rm h) A C B D
  have hl : (dmEtaleDerivedTwoMorphism hU hZ lm.symm).hom.app L ≫
      (dmEtaleDerivedTwoMorphism hU hZ lm).hom.app L = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app]
  have eq' := congrArg (fun k => (dmEtaleDerivedTwoMorphism hU hZ lm.symm).hom.app L ≫ k ≫ E'.inv) eq
  dsimp only [L] at hl eq'
  simp only [Category.assoc] at eq'
  rw [reassoc_of% hl] at eq'
  rw [P.map_comp, Category.assoc, ← P.map_comp_assoc E.inv E.hom, E.inv_hom_id, P.map_id, Category.id_comp]
  exact eq'

end HodgeAtoms.Stack
