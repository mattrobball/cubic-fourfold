module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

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

/-- The left-unit absorption law for relative DM cotangent presentation comparisons. -/
@[blueprint "relative_dm_cotangent_chart_map_unit_comp_left"]
theorem cotangentMap_unit_comp_left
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
            Q.cotangentMap hX' hX' hS' hS') := by
  intro A B B' P Q hLeft
  have hcomp := cotangentMap_comp hX hX' hX' hS hS' hS' Q P
  have htransport :
      ((Q.comp P).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft).cotangentMap hX hX' hS hS' =
        (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)).inv.app
            (A.cotangentObject hX hS) ≫
          (Q.comp P).cotangentMap hX hX' hS hS' :=
    cotangentMap_transport hX hX' hS hS' (Q.comp P)
      (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
      e hLeft
  have hleft :
      dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g) =
        dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX' ≪≫
          Functor.isoWhiskerLeft (dmStackDerivedPullback g hX hX')
            (dmDerivedPullbackIdentityIso X' hX') ≪≫
          Functor.rightUnitor _ :=
    dmEtaleDerivedPullbackLeftUnit hX hX' g
  rw [htransport, hcomp]
  have hTapp :
      (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)).hom.app
            (A.cotangentObject hX hS) =
        (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').hom.app
            (A.cotangentObject hX hS) ≫
          (dmDerivedPullbackIdentityIso X' hX').hom.app
            ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)) := by
    have happ := congrArg
      (fun η => η.hom.app (A.cotangentObject hX hS)) hleft
    simpa using happ
  have hTC :
      (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)).inv.app
            (A.cotangentObject hX hS) ≫
          (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').hom.app
            (A.cotangentObject hX hS) =
        (dmDerivedPullbackIdentityIso X' hX').inv.app
          ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)) := by
    rw [← cancel_mono ((dmDerivedPullbackIdentityIso X' hX').hom.app
      ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)))]
    rw [Category.assoc, ← hTapp, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    rfl
  have hnat : (dmDerivedPullbackIdentityIso X' hX').inv.app
        ((dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)) ≫
      (dmStackDerivedPullback (𝟙 X'.toSchPseudofunctor) hX' hX').map
        (P.cotangentMap hX hX' hS hS') =
      P.cotangentMap hX hX' hS hS' ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') := by
    have h := (dmDerivedPullbackIdentityIso X' hX').inv.naturality
      (P.cotangentMap hX hX' hS hS')
    exact h.symm
  simp only [← Category.assoc, hTC, hnat]

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
