module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_factorizations
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "L(" f "," h "," k ")" => dmStackDerivedPullback f h k
local notation "C(" f "," g "," h "," i "," j ")" => dmDerivedPullbackCompIso f g h i j

/-- Replacing the source and the apex by equivalent DM stacks preserves
invertibility of the base-change comparison over a scheme. -/
theorem dmDerivedBaseChangeComparisonOfCell_isIso_iff_of_equivalent_source
    {X T Y X' Y' : StackInGroupoids.{u}} {S : Scheme.{u}}
    (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (f : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (g : T.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (p : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (p' : Y'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (q' : Y'.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (e : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l : Y'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (he : ∀ a, (e.app a).toFunctor.IsEquivalence)
    (hl : ∀ a, (l.app a).toFunctor.IsEquivalence)
    (c : p ≫ f ≅ q ≫ g) (c' : p' ≫ f' ≅ q' ≫ g)
    (ε : e ≫ f ≅ f') (θ : p' ≫ e ≅ l ≫ p) (β : l ≫ q ≅ q')
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    IsIso ((dmDerivedBaseChangeComparisonOfCell f g p q c hX hS hY hT
      C(g,q,hS,hT,hY) C(f,p,hS,hX,hY)).app E) ↔
    IsIso ((dmDerivedBaseChangeComparisonOfCell f' g p' q' c' hX' hS hY' hT
      C(g,q',hS,hT,hY') C(f',p',hS,hX',hY')).app (L(e,hX,hX').obj E)) := by
  have : L(e,hX,hX').IsEquivalence :=
    dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence
      e.equivalenceOfIsEquivalence hX hX'
  have : L(l,hY,hY').IsEquivalence :=
    dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence
      l.equivalenceOfIsEquivalence hY hY'
  let δ := (α_ l q g).symm ≪≫ Bicategory.whiskerRightIso β g
  let i := dmEtaleDerivedTwoMorphism hS hX' ε.symm ≪≫ C(f,e,hS,hX,hX')
  let j := C(q,l,hT,hY,hY').symm ≪≫ dmEtaleDerivedTwoMorphism hT hY' β
  let k := C(p,l,hX,hY,hY').symm ≪≫
    (dmEtaleDerivedTwoMorphism hX hY' θ).symm ≪≫ C(e,p',hX,hX',hY')
  rw [dmDerivedBaseChangeComparisonOfCell_eq, dmDerivedBaseChangeComparisonOfCell_eq]
  refine mateEquiv_app_isIso_iff_of_factorizations
    L(e,hX,hX') L(l,hY,hY')
    (derivedPullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism q hT hY)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f' hS hX')).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism q' hT hY')).derivedAdj
    i j k C(g,q,hS,hT,hY) ((dmEtaleDerivedTwoMorphism hS hY c).symm ≪≫ C(f,p,hS,hX,hY))
    C(g,q',hS,hT,hY') ((dmEtaleDerivedTwoMorphism hS hY' c').symm ≪≫ C(f',p',hS,hX',hY'))
    C(q ≫ g,l,hS,hY,hY') (dmEtaleDerivedTwoMorphism hS hY' δ) ?_ ?_ E
  · intro K
    apply (cancel_epi ((dmEtaleDerivedTwoMorphism hS hY' (α_ l q g)).hom.app K)).mp
    have hδ : (α_ l q g) ≪≫ δ = Bicategory.whiskerRightIso β g := by
      simp only [δ, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
    simp only [j, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
    rw [← Category.assoc _ ((dmEtaleDerivedTwoMorphism hS hY' δ).hom.app K),
      ← dmEtaleDerivedTwoMorphism_trans_app, hδ, dmDerivedPullbackCompIso_whiskerRight_app,
      ← Category.assoc _ _ ((C(q,l,hT,hY,hY')).inv.app _ ≫ _),
      ← Category.assoc, dmDerivedPullbackCompIso_assoc_app]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  · intro K
    have invCell {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
        {r s : Z.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} (t : r ≅ s) :
        (dmEtaleDerivedTwoMorphism hS hZ t.symm).hom.app K =
          (dmEtaleDerivedTwoMorphism hS hZ t).inv.app K := by
      apply (cancel_epi ((dmEtaleDerivedTwoMorphism hS hZ t).hom.app K)).mp
      rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.self_symm_id,
        dmEtaleDerivedTwoMorphism_refl_app, Iso.hom_inv_id_app]
    have h := dmDerivedPullback_factorisation_coherence hS hX hX' hY hY'
      (q ≫ g) f f' p p' l e c (δ ≪≫ c'.symm).symm ε θ
      (by ext a x; exact Discrete.hom_eq) K
    rw [show (δ ≪≫ c'.symm).symm.symm = δ ≪≫ c'.symm from rfl, dmEtaleDerivedTwoMorphism_trans_app, invCell hY c, invCell hY' c'] at h
    simp only [i, k, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] at h ⊢
    exact h

end HodgeAtoms.Stack
