module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

/-- The Čech source maps attached to two composable presentation maps compose:
the source (resp. base) map of the composite presentation map is the composite of
the source (resp. base) maps, and the comparison `σP` (resp. `σQ`) between the
ringed-topos morphism of the composite source (resp. base) map and the composite
of the ringed-topos morphisms of the factors is the canonical one: its geometric
direct-image component `beta` is transport along the equality of the composite
map with the composite of the factors, followed by the inverse of the
sheaf-pushforward comparison of `pullbackFunctorCompIso p p'` (resp.
`pullbackFunctorCompIso q q'`). A ringed-topos isomorphism is determined by its
beta component, so this characterizes `σP` (resp. `σQ`) uniquely. This is purely
a statement about the diagram level, with no derived categories. -/
@[blueprint "relative_dm_cotangent_square_source_map_comp"]
theorem sourceMap_comp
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
      A B g h e) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idX'' : X''.toSchPseudofunctor ⟶ X''.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let idS'' : S''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdX'' := stackIdentity_isRepresentable X''
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let hIdS'' := stackIdentity_isRepresentable S''
    let cellX : g ≫ idX ≅ idX' ≫ g :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellX' : g' ≫ idX' ≅ idX'' ≫ g' :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm
    let cellXcomp : (g'.vcomp g) ≫ idX ≅ idX'' ≫ (g'.vcomp g) :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g'.vcomp g)).symm
    let cellS : h ≫ idS ≅ idS' ≫ h :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellS' : h' ≫ idS' ≅ idS'' ≫ h' :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm
    let cellScomp : (h'.vcomp h) ≫ idS ≅ idS'' ≫ (h'.vcomp h) :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (h'.vcomp h)).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source B.source P.sourceMap P.sourceComm
    let p' := relativeCechSquareSourceMap hX'.isAlgebraicStack hX''.isAlgebraicStack
      idX' idX'' hIdX' hIdX'' g' g' cellX' B.source C.source P'.sourceMap P'.sourceComm
    let pComp := relativeCechSquareSourceMap hX.isAlgebraicStack hX''.isAlgebraicStack
      idX idX'' hIdX hIdX'' (g'.vcomp g) (g'.vcomp g) cellXcomp A.source C.source
      (P'.comp P).sourceMap (P'.comp P).sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base B.base P.baseMap P.baseComm
    let q' := relativeCechSquareSourceMap hS' hS'' idS' idS'' hIdS' hIdS'' h' h' cellS'
      B.base C.base P'.baseMap P'.baseComm
    let qComp := relativeCechSquareSourceMap hS hS'' idS idS'' hIdS hIdS''
      (h'.vcomp h) (h'.vcomp h) cellScomp A.base C.base
      (P'.comp P).baseMap (P'.comp P).baseComm
    let rpComp := SimplicialSpaceEtaleSite.ringedToposMorphism pComp
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pComp)
    let rp := SimplicialSpaceEtaleSite.ringedToposMorphism p
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p)
    let rp' := SimplicialSpaceEtaleSite.ringedToposMorphism p'
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p')
    let rqComp := SimplicialSpaceEtaleSite.ringedToposMorphism qComp
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qComp)
    let rq := SimplicialSpaceEtaleSite.ringedToposMorphism q
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q)
    let rq' := SimplicialSpaceEtaleSite.ringedToposMorphism q'
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q')
    pComp = p' ≫ p ∧ qComp = q' ≫ q ∧
      (∃ σP : Sheaf.RingedToposMorphism.Iso rpComp (rp.comp rp'),
        ∀ hwP : pComp = p' ≫ p,
          σP.toGeometricIso.beta =
            eqToIso (congrArg
              (fun m => (SimplicialSpaceEtaleSite.ringedToposMorphism m
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism m)).geometric.R) hwP) ≪≫
            (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
              (SimplicialSpaceEtaleSite.pullbackFunctorCompIso p p') (Type (u + 1)) _
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p').1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p' ≫ p)).1).symm) ∧
      (∃ σQ : Sheaf.RingedToposMorphism.Iso rqComp (rq.comp rq'),
        ∀ hwQ : qComp = q' ≫ q,
          σQ.toGeometricIso.beta =
            eqToIso (congrArg
              (fun m => (SimplicialSpaceEtaleSite.ringedToposMorphism m
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism m)).geometric.R) hwQ) ≪≫
            (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
              (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q q') (Type (u + 1)) _
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q').1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (q' ≫ q)).1).symm) := by
  intro idX idX' idX'' idS idS' idS'' hIdX hIdX' hIdX'' hIdS hIdS' hIdS''
    cellX cellX' cellXcomp cellS cellS' cellScomp p p' pComp q q' qComp
    rpComp rp rp' rqComp rq rq'
  obtain ⟨⟨sc, hsc⟩, ⟨bc, hbc⟩⟩ := comp_atlasCells P' P
  have hp : pComp = p' ≫ p :=
    relativeCechAtlasSource_paste hX.isAlgebraicStack hX'.isAlgebraicStack
      hX''.isAlgebraicStack g g' A.source B.source C.source
      (k := P.sourceMap) (l := P'.sourceMap) (m := (P'.comp P).sourceMap)
      P.sourceComm P'.sourceComm (P'.comp P).sourceComm sc hsc
  have hq : qComp = q' ≫ q :=
    relativeCechAtlasSource_paste hS hS' hS'' h h' A.base B.base C.base
      (k := P.baseMap) (l := P'.baseMap) (m := (P'.comp P).baseMap)
      P.baseComm P'.baseComm (P'.comp P).baseComm bc hbc
  obtain ⟨σP, hσP⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso p p' pComp hp
  obtain ⟨σQ, hσQ⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso q q' qComp hq
  exact ⟨hp, hq, ⟨σP, fun _ => hσP⟩, ⟨σQ, fun _ => hσQ⟩⟩

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
