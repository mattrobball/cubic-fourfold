module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_equalizing_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_eq_of_premate_eq

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

/-- Any two presentation maps lifting the same 2-commutative square between the same
presentations induce the same cotangent comparison on the small étale sites. -/
@[blueprint "relative_dm_cotangent_chart_map_unique"]
theorem cotangentMap_unique
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    (P₁ P₂ : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g h e)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    P₁.cotangentMap hX hX' hS hS' = P₂.cotangentMap hX hX' hS hS' := by
  obtain ⟨B, Q, hLeft, hQFlat, hQEtale, R1, R2, hR1, hR2, ℓX, ℓS, cA, hcA1, hcA2,
    hcAcompat, hchart, hℓX1, hℓX2, hℓS1, hℓS2, hAugX, hAugS, -, -, -, -⟩ :=
    equalizing_refinement_exists P₁ P₂
  have hPre := cotangentMap_homotopy_invariance hX hX' hS hS' R1 R2 ℓX ℓS
    hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS
  have hEq : R1.cotangentMap hX hX' hS hS' = R2.cotangentMap hX hX' hS hS' := by
    refine (R1.cotangentMap_def hX hX' hS hS').trans
      (Eq.trans ?_ (R2.cotangentMap_def hX hX' hS hS').symm)
    -- Infer the total-site derived categories from the two descended maps.
    refine @ringedToposCotangentDescendedMap_eq_of_preMateEq
      _ _ _ _ _ _  _ _ _ _ _ _  _ _ _ _ _ _  _ _ _ _ _ _
      _ _ _ _ _  _ _ (_) (_)  _ _ _ _ _ _ _ _ ?_
    with_reducible exact hPre
  rw [hR1, hR2] at hEq
  exact cotangentMap_cancel hX hX' hS hS' P₁ P₂ Q hQFlat hQEtale hLeft hEq

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
