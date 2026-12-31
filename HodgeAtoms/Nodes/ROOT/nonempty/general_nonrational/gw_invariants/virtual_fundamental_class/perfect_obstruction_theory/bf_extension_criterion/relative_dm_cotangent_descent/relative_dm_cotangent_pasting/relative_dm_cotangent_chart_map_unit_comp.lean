module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp_right
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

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

/-- Absorbing a refinement presentation map over an identity square on the left or right
transforms the direct cotangent comparison by the identity-pullback comparison and the
refinement map's cotangent comparison. -/
@[blueprint "relative_dm_cotangent_chart_map_unit_comp"]
theorem cotangentMap_unit_comp
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    (∀ {A : RelativeDmCotangentPresentation f} {B B' : RelativeDmCotangentPresentation f'}
        (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
          A B g h e)
        (Q : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X') (S' := S')
          B B' (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
          ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
            (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm))
        (hLeft : _),
        ((Q.comp P).transport
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
          (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
          e hLeft).cotangentMap hX hX' hS hS' =
          P.cotangentMap hX hX' hS hS' ≫
            (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') ≫
            Q.cotangentMap hX' hX' hS' hS') ∧
      (∀ {A A' : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation f'}
        (Q : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := S)
          A A' (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
          ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
            (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm))
        (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
          A' B g h e)
        (hRight : _),
        ((P.comp Q).transport
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
          (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
          e hRight).cotangentMap hX hX' hS hS' =
          (dmStackDerivedPullback (X := X) (X' := X') g hX hX').map
            ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
              Q.cotangentMap hX hX hS hS) ≫
            P.cotangentMap hX hX' hS hS') := by
  constructor
  · exact cotangentMap_unit_comp_left hX hX' hS hS'
  · exact cotangentMap_unit_comp_right hX hX' hS hS'

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
