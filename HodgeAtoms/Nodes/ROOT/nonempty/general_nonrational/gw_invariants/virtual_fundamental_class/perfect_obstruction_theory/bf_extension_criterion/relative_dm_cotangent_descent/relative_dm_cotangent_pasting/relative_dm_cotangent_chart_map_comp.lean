module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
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

/-- The direct cotangent comparison on compatible presentations respects composition of
presentation maps, intertwined by the composition isomorphism of derived pullbacks. -/
@[blueprint "relative_dm_cotangent_chart_map_comp"]
theorem cotangentMap_comp
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {C : RelativeDmCotangentPresentation f''}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
    (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
      B C g' h' e')
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X''))] :
    (P'.comp P).cotangentMap hX hX'' hS hS'' =
      (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app
        (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map
          (P.cotangentMap hX hX' hS hS') ≫
        P'.cotangentMap hX' hX'' hS' hS'' := by
  rw [RelativeDmCotangentPresentationMap.cotangentMap_def,
    RelativeDmCotangentPresentationMap.cotangentMap_def,
    RelativeDmCotangentPresentationMap.cotangentMap_def]
  obtain ⟨_, _, ⟨σP, _⟩, ⟨σQ, _⟩⟩ := sourceMap_comp
    hX hX' hX'' hS hS' hS'' P' P
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (a : SmoothAtlas Z.toSchPseudofunctor) : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) a
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idZ a.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let RA := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX.isAlgebraicStack A.source))
  letI := derivedSheafLocallySmall RA
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RA) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RA) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RA)))
  let RB := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X' hX'.isAlgebraicStack B.source))
  letI := derivedSheafLocallySmall RB
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RB) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RB) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RB)))
  let RC := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X'' hX''.isAlgebraicStack C.source))
  letI := derivedSheafLocallySmall RC
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RC) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RC) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RC)))
  let F := inducedEtaleRingedToposMorphism g hX hX'
  let G := inducedEtaleRingedToposMorphism g' hX' hX''
  let GF := inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX''
  let FG := Sheaf.RingedToposMorphism.comp F G
  have hF := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X'.toSchPseudofunctor) F
  have hG := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X'.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) G
  have hFG := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) FG
  have hGF := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) GF
  letI := hF.choose
  letI := hG.choose
  letI := hFG.choose
  letI := hGF.choose
  letI := hF.choose_spec
  letI := hG.choose_spec
  letI := hFG.choose_spec
  letI := hGF.choose_spec
  apply ringedToposCotangentDescendedMap_comp
  · exact σQ
  · convert cotangentMap_comp_pasteSquareIso hX hX' hX'' hS hS' hS'' P' P using 1
  · convert cotangentMap_comp_pasteBaseChange hX hX' hX'' hS hS' hS'' P' P using 1

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
