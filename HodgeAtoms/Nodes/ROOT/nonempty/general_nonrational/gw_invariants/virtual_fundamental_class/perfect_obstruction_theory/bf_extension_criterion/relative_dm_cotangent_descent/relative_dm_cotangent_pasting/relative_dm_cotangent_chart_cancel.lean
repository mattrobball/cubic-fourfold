module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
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

/-- If two lifts of the same square become equal after composing with a common refinement over the identity, then their direct cotangent comparisons are already equal, because the refinement becomes an isomorphism on cotangent objects. -/
@[blueprint "relative_dm_cotangent_chart_cancel"]
theorem cotangentMap_cancel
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
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
    (P1 P2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g h e)
    {B : RelativeDmCotangentPresentation f'}
    (Q : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X') (S' := S')
      A' B (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
        (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm))
    (hQFlat : AlgebraicGeometry.Flat Q.baseMap)
    (hQEtale : AlgebraicGeometry.Etale
      (pullback.lift Q.sourceMap B.chartMap Q.chartsComm))
    (hLeft : _) (hEq : ((Q.comp P1).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft).cotangentMap hX hX' hS hS' =
      ((Q.comp P2).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft).cotangentMap hX hX' hS hS') :
    P1.cotangentMap hX hX' hS hS' = P2.cotangentMap hX hX' hS hS' := by
  have h1 := (cotangentMap_unit_comp hX hX' hS hS').1 P1 Q hLeft
  have h2 := (cotangentMap_unit_comp hX hX' hS hS').1 P2 Q hLeft
  have hPQ : P1.cotangentMap hX hX' hS hS' ≫
      (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
        Q.cotangentMap hX' hX' hS' hS' =
      P2.cotangentMap hX hX' hS hS' ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
          Q.cotangentMap hX' hX' hS' hS' := by
    rw [← h1, ← h2]
    exact hEq
  letI : AlgebraicGeometry.Flat Q.baseMap := hQFlat
  haveI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q hQEtale hX' hS'
  let r := (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
    Q.cotangentMap hX' hX' hS' hS'
  haveI : IsIso r := by dsimp only [r]; infer_instance
  exact (cancel_mono r).mp hPQ

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
