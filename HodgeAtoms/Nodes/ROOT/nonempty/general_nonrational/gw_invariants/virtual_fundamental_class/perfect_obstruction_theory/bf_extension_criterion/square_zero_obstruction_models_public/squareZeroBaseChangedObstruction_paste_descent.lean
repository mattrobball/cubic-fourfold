module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_lift_aug

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

/-- Composing the descended cotangent comparison of a square with a composite
refinement comparison to a common refinement equals the derived pullback of
the source refinement comparison followed by the square comparison and the
target refinement comparison. -/
@[blueprint "HodgeAtoms.Stack.dmCotangentDescent_comp_refinement"]
theorem dmCotangentDescent_comp_refinement
    {X0 S0 X1 S1 : StackInGroupoids.{u}}
    (hX0 : IsDeligneMumford X0) (hX1 : IsDeligneMumford X1)
    (hS0 : IsAlgebraicStack S0) (hS1 : IsAlgebraicStack S1)
    {f0 : X0.toSchPseudofunctor ⟶ S0.toSchPseudofunctor}
    {f1 : X1.toSchPseudofunctor ⟶ S1.toSchPseudofunctor}
    {g : X1.toSchPseudofunctor ⟶ X0.toSchPseudofunctor}
    {h : S1.toSchPseudofunctor ⟶ S0.toSchPseudofunctor}
    {e : g ≫ f0 ≅ f1 ≫ h}
    (C : RelativeDmCotangentPresentation f0) (B : RelativeDmCotangentPresentation f1)
    {Cbar : RelativeDmCotangentPresentation f0} {Bbar : RelativeDmCotangentPresentation f1}
    {Bstar : RelativeDmCotangentPresentation f1}
    (Pv : RelativeDmCotangentPresentationMap Cbar Bbar g h e)
    (Rv : RelativeDmCotangentPresentationMap Bbar Bstar (𝟙 X1.toSchPseudofunctor)
      (𝟙 S1.toSchPseudofunctor)
      ((Bicategory.leftUnitor f1).trans (Bicategory.rightUnitor f1).symm))
    (Qv : RelativeDmCotangentPresentationMap B Bbar (𝟙 X1.toSchPseudofunctor)
      (𝟙 S1.toSchPseudofunctor)
      ((Bicategory.leftUnitor f1).trans (Bicategory.rightUnitor f1).symm))
    (Qu : RelativeDmCotangentPresentationMap C Cbar (𝟙 X0.toSchPseudofunctor)
      (𝟙 S0.toSchPseudofunctor)
      ((Bicategory.leftUnitor f0).trans (Bicategory.rightUnitor f0).symm))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X0))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X1))] :
    (RelativeDmCotangentDescent hX0 hX1 hS0 hS1 f0 f1 g h e C B).val ≫
      ((dmDerivedPullbackIdentityIso X1 hX1).inv.app (B.cotangentObject hX1 hS1) ≫
        (((Rv.comp Qv).transport
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 X1.toSchPseudofunctor))
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 S1.toSchPseudofunctor))
          ((Bicategory.leftUnitor f1).trans (Bicategory.rightUnitor f1).symm)
          comp_leftUnitor).cotangentMap hX1 hX1 hS1 hS1)) =
    (dmStackDerivedPullback g hX0 hX1).map
        ((dmDerivedPullbackIdentityIso X0 hX0).inv.app (C.cotangentObject hX0 hS0) ≫
          Qu.cotangentMap hX0 hX0 hS0 hS0) ≫
      Pv.cotangentMap hX0 hX1 hS0 hS1 ≫
      ((dmDerivedPullbackIdentityIso X1 hX1).inv.app (Bbar.cotangentObject hX1 hS1) ≫
        Rv.cotangentMap hX1 hX1 hS1 hS1) := by
  have hRightCompat : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {X₀ S₀ X₁ S₁ : 𝓑}
      {f₀ : X₀ ⟶ S₀} {f₁ : X₁ ⟶ S₁} {g₀ : X₁ ⟶ X₀} {h₀ : S₁ ⟶ S₀}
      (e₀ : g₀ ≫ f₀ ≅ f₁ ≫ h₀),
      Bicategory.whiskerRightIso (Bicategory.rightUnitor g₀) f₀ ≪≫ e₀ =
        ((Bicategory.associator g₀ (𝟙 X₀) f₀) ≪≫
          (Bicategory.whiskerLeftIso g₀
            ((Bicategory.leftUnitor f₀).trans (Bicategory.rightUnitor f₀).symm)) ≪≫
          (Bicategory.associator g₀ f₀ (𝟙 S₀)).symm ≪≫
          (Bicategory.whiskerRightIso e₀ (𝟙 S₀)) ≪≫
          (Bicategory.associator f₁ h₀ (𝟙 S₀))) ≪≫
        Bicategory.whiskerLeftIso f₁ (Bicategory.rightUnitor h₀) := by
    intro 𝓑 _ X₀ S₀ X₁ S₁ f₀ f₁ g₀ h₀ e₀
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    bicategory
  let PvS2 := (Rv.comp Pv).transport
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h) e comp_leftUnitor
  let QL2 := (Rv.comp Qv).transport
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 X1.toSchPseudofunctor))
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 S1.toSchPseudofunctor))
    ((Bicategory.leftUnitor f1).trans (Bicategory.rightUnitor f1).symm) comp_leftUnitor
  have hdesc := relativeDmCotangentDescent_refinement g h e C B hX0 hX1 hS0 hS1 Bstar
    ((PvS2.comp Qu).transport (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h) e (hRightCompat e)) QL2
  have hP1cot : ((PvS2.comp Qu).transport
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h) e
      (hRightCompat e)).cotangentMap hX0 hX1 hS0 hS1 =
      (dmStackDerivedPullback g hX0 hX1).map
          ((dmDerivedPullbackIdentityIso X0 hX0).inv.app (C.cotangentObject hX0 hS0) ≫
            Qu.cotangentMap hX0 hX0 hS0 hS0) ≫
        PvS2.cotangentMap hX0 hX1 hS0 hS1 :=
    (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      hX0 hX1 hS0 hS1 (e := e)).2 Qu PvS2 (hRightCompat e)
  have hPvS2cot : PvS2.cotangentMap hX0 hX1 hS0 hS1 =
      Pv.cotangentMap hX0 hX1 hS0 hS1 ≫
        (dmDerivedPullbackIdentityIso X1 hX1).inv.app (Bbar.cotangentObject hX1 hS1) ≫
        Rv.cotangentMap hX1 hX1 hS1 hS1 :=
    (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      hX0 hX1 hS0 hS1 (e := e)).1 Pv Rv comp_leftUnitor
  exact hdesc.trans (hP1cot.trans (congrArg
    (fun z => (dmStackDerivedPullback g hX0 hX1).map
      ((dmDerivedPullbackIdentityIso X0 hX0).inv.app (C.cotangentObject hX0 hS0) ≫
        Qu.cotangentMap hX0 hX0 hS0 hS0) ≫ z) hPvS2cot))

end HodgeAtoms.Stack
