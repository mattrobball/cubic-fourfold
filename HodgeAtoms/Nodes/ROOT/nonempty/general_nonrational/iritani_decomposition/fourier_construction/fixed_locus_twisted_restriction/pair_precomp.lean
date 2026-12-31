module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.precomp_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- The comparison of the map of scheme stacks of a composite with the composite of the maps. -/
local notation "SchemeMapComp" a:arg b:arg =>
  (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom (yoneda.map_comp a b)) ≪≫
    CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map a) (yoneda.map b))

/-- Precompose two lifts along one étale surjection, using a single refined presentation.
The chart is the one constructed in RelativeDmCotangentPresentationMap.exists_precomp. -/
theorem bigJFixed_pair_precomp
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {G : RelativeDmCotangentPresentation f} {F : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap G F g h e)
    {g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {e₂ : g₂ ≫ f ≅ f' ≫ h}
    (P₂ : RelativeDmCotangentPresentationMap G F g₂ h e₂)
    {V : Scheme.{u}} (v : V ⟶ F.source.U) (hv : Etale v) (hs : Surjective v) :
    ∃ (F' : RelativeDmCotangentPresentation f')
      (P' : RelativeDmCotangentPresentationMap G F' g h e)
      (P₂' : RelativeDmCotangentPresentationMap G F' g₂ h e₂),
      F'.base = F.base ∧ F'.source.U = V ∧
      HEq F'.source.map (Pseudofunctor.StrongTrans.vcomp (SchemeMap v) F.source.map) ∧
      HEq F'.chartMap (v ≫ F.chartMap) ∧
      HEq P'.baseMap P.baseMap ∧ HEq P'.baseComm P.baseComm ∧
      HEq P'.sourceMap (v ≫ P.sourceMap) ∧
      HEq P'.sourceComm
        ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (SchemeMapComp v P.sourceMap) G.source.map).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) (SchemeMap P.sourceMap) G.source.map)).trans
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (SchemeMap v) P.sourceComm)).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) F.source.map g).symm) ∧
      HEq P₂'.baseMap P₂.baseMap ∧ HEq P₂'.baseComm P₂.baseComm ∧
      HEq P₂'.sourceMap (v ≫ P₂.sourceMap) ∧
      HEq P₂'.sourceComm
        ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (SchemeMapComp v P₂.sourceMap) G.source.map).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) (SchemeMap P₂.sourceMap) G.source.map)).trans
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (SchemeMap v) P₂.sourceComm)).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) F.source.map g₂).symm) := by
  have hvE : IsRepresentableWith (HoldsViaSome @Etale)
      (SchemeMap v : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack F.source.U).toSchPseudofunctor) := schemeMap_isRepresentableWith v hv
  have hvS : IsRepresentableWith (HoldsViaSome @Surjective)
      (SchemeMap v : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack F.source.U).toSchPseudofunctor) := schemeMap_isRepresentableWith v hs
  let a : SmoothAtlas X'.toSchPseudofunctor :=
    { U := V
      map := Pseudofunctor.StrongTrans.vcomp (SchemeMap v) F.source.map
      isSmooth := smoothStackEtaleChartComp (X := schemeStack F.source.U) (Q := X') F.source.map
        F.source.isSmooth ⟨AlgSpace.ofScheme.obj V, SchemeMap v, hvE⟩
      isSurjective := compositionRepresentableSurjective _ _ hvE hvS F.source.isSurjective }
  let F' : RelativeDmCotangentPresentation f' :=
    { base := F.base
      source := a
      chartMap := v ≫ F.chartMap
      chartComm := (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (SchemeMapComp v F.chartMap) F.base.map).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) (SchemeMap F.chartMap) F.base.map)).trans
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (SchemeMap v) F.chartComm)).trans
            (Bicategory.associator (B := SchPseudofunctor.{u}) (SchemeMap v) F.source.map f').symm
      etaleCover := F.etaleCover.elim fun r hr => hr.elim fun ex hr => hr.elim fun es hr =>
        ⟨(SchemeMap v : (schemeStack V).toSchPseudofunctor ⟶
            (schemeStack F.source.U).toSchPseudofunctor) ≫ r, _, _,
          presentationCover_precomp (B := SchPseudofunctor.{u})
            (twoFibreProductComm.{u, u + 1} f' F.base.map) (SchemeMapComp v F.chartMap)
            F.chartComm ex es hr.1,
          compositionRepresentableEtale _ _ hvE hr.2.1,
          compositionRepresentableSurjective _ _ hvE hvS hr.2.2⟩ }
  let lift {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {e : g ≫ f ≅ f' ≫ h}
      (P : RelativeDmCotangentPresentationMap G F g h e) : RelativeDmCotangentPresentationMap G F' g h e :=
    { sourceMap := v ≫ P.sourceMap
      baseMap := P.baseMap
      sourceComm := ((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (SchemeMapComp v P.sourceMap) G.source.map).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) (SchemeMap P.sourceMap) G.source.map)).trans
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (SchemeMap v) P.sourceComm)).trans
            (Bicategory.associator (B := SchPseudofunctor.{u})
              (SchemeMap v) F.source.map g).symm)
      baseComm := P.baseComm
      chartsComm := by
        change (v ≫ P.sourceMap) ≫ G.chartMap = (v ≫ F.chartMap) ≫ P.baseMap
        rw [Category.assoc, P.chartsComm, Category.assoc]
      coherent := presentationCells_precomp (B := SchPseudofunctor.{u}) e
        (SchemeMapComp v P.sourceMap) (SchemeMapComp v F.chartMap) P.sourceComm P.baseComm
        G.chartComm F.chartComm _ _ (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) P.coherent }
  exact ⟨F', lift P, lift P₂, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
