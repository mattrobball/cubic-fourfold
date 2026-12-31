module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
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


set_option backward.isDefEq.respectTransparency false

theorem traceKernel_unit_paste {C : Type*} [Category* C] {A B D E F : C}
    (i : A ≅ B) (j : A ⟶ D) (k : E ≅ D) (l : F ≅ E) (m : B ⟶ F)
    (h : i.hom ≫ 𝟙 B ≫ m ≫ l.hom ≫ k.hom = j) :
    (i.inv ≫ j) ≫ k.inv ≫ l.inv = m := by
  rw [← h]
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Inserting the identity comparison before transporting a point along a cell
agrees with transport along the original cell. -/
theorem traceKernel_derived_unit_cancel
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    {t r : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (e : t ≅ r)
    {a : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (b : 𝟙 _ ≅ a)
    (K : DerivedCategory (ModuleSheaves X)) :
    let Θ := ((λ_ t) ≪≫ e).symm ≪≫ Bicategory.whiskerRightIso b t
    let L := (dmStackDerivedPullback t hX hY).obj K
    ((dmDerivedPullbackIdentityIso Y hY).inv.app L ≫
      (dmEtaleDerivedTwoMorphism hY hY b).hom.app L) ≫
      (dmDerivedPullbackCompIso t a hX hY hY).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hX hY Θ).inv.app K =
      (dmEtaleDerivedTwoMorphism hX hY e).hom.app K := by
  intro Θ L
  have he : (λ_ t) ≪≫ e ≪≫ Θ = Bicategory.whiskerRightIso b t := by
    dsimp only [Θ]
    rw [← Iso.trans_assoc, Iso.self_symm_id_assoc]
  have ht := dmDerivedPullbackCompIso_whiskerRight_app hX hY hY t b K
  rw [← he, dmEtaleDerivedTwoMorphism_trans_app, dmEtaleDerivedTwoMorphism_trans_app,
    dmEtaleDerivedPullbackLeftUnit] at ht
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.assoc] at ht
  rw [cancel_epi] at ht
  exact traceKernel_unit_paste ((dmDerivedPullbackIdentityIso Y hY).app L)
    ((dmEtaleDerivedTwoMorphism hY hY b).hom.app L)
    ((dmDerivedPullbackCompIso t a hX hY hY).app K)
    ((dmEtaleDerivedTwoMorphism hX hY Θ).app K)
    ((dmEtaleDerivedTwoMorphism hX hY e).hom.app K) ht

end HodgeAtoms.Stack
