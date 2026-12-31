module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

open RelativeDmCotangentPresentationMap
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

variable {X S X' S' X'' S'' : StackInGroupoids.{0}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
  {C : RelativeDmCotangentPresentation f''}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
  {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
  {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
variable (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
    B C g' h' e')
variable (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
    A B g h e)
set_option cleanup.letToHave false in
/-- The smooth coefficient comparison for a composite of presentation
maps is the composite of the two comparisons, via derived pullback. -/
theorem bigJFixed_smooth_comp :
    let U := representedSmoothCech S hS A.base
    let V := representedSmoothCech S' hS' B.base
    let W := representedSmoothCech S'' hS'' C.base
    let a := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX
    let b := relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') B.source hX'
    let c := relativeCotangentAugmentation hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable X'') C.source hX''
    let T := P'.comp P
    let p := Ringed (smoothAtlasCechMap g hX'.isAlgebraicStack hX.isAlgebraicStack
      A.source B.source P.sourceMap P.sourceComm)
    let q := Ringed (smoothAtlasCechMap g' hX''.isAlgebraicStack hX'.isAlgebraicStack
      B.source C.source P'.sourceMap P'.sourceComm)
    let n := Ringed (smoothAtlasCechMap (g'.vcomp g) hX''.isAlgebraicStack hX.isAlgebraicStack
      A.source C.source T.sourceMap T.sourceComm)
    let i := (P.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose
    let k := (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose_spec.choose
    let l := (T.totalSquares hX hX'' hS hS'').2.choose_spec.choose_spec.choose
    let F := Ringed (presentationCechMap hX hS A)
    let G := Ringed (presentationCechMap hX' hS' B)
    let D := Ringed (presentationCechMap hX'' hS'' C)
    let x := smoothAtlasCechMap h hS' hS A.base B.base P.baseMap P.baseComm
    let y := smoothAtlasCechMap h' hS'' hS' B.base C.base P'.baseMap P'.baseComm
    let z := smoothAtlasCechMap (h'.vcomp h) hS'' hS A.base C.base T.baseMap T.baseComm
    let d := (P.totalSquares hX hX' hS hS').1.choose_spec.choose
    let d' := (P'.totalSquares hX' hX'' hS' hS'').1.choose_spec.choose
    let d'' := (T.totalSquares hX hX'' hS hS'').1.choose_spec.choose
    ∀ (ha : V = U) (hb : W = V) (hx : HEq x (𝟙 U)) (hy : HEq y (𝟙 V)) (hz : HEq z (𝟙 U))
      (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str U))))
      (M : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str V))))
      (N : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str W))))
      (hm : HEq M L) (hn : HEq N M),
    bigJFixed_smooth_map hX hX'' (g'.vcomp g) a c n l F D z d'' (hb.trans ha) hz L N (hn.trans hm) =
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app _ ≫ (dmStackDerivedPullback g' hX' hX'').map
        (bigJFixed_smooth_map hX hX' g a b p i F G x d ha hx L M hm) ≫
      bigJFixed_smooth_map hX' hX'' g' b c q k G D y d' hb hy M N hn := by
  intro U V W a b c T p q n i k l F G D x y z d d' d'' ha hb hx hy hz L M N hm hn
  have r := sourceMap_comp hX hX' hX'' hS hS' hS'' P' P
  refine bigJFixed_smooth_paste_transport hX hX' hX'' g g' a b c p q n i k l F G D x y z d d' d''
    r.2.2.1.choose r.2.1 (bigJFixed_chart_paste_site hX hX' hX'' hS hS' hS'' P' P)
    ha hb hx hy hz L M N hm hn ?_
  intro Z
  let F := inducedEtaleRingedToposMorphism g hX hX'
  let G := inducedEtaleRingedToposMorphism g' hX' hX''
  let GF := inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX''
  let FG := Sheaf.RingedToposMorphism.comp F G
  have hF := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X'.toSchPseudofunctor) F
  have hG := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing X'.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) G
  have hFG := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) FG
  have hGF := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) GF
  let := hF.choose
  let := hG.choose
  let := hFG.choose
  let := hGF.choose
  let := hF.choose_spec
  let := hG.choose_spec
  let := hFG.choose_spec
  let := hGF.choose_spec
  rw [dmDerivedPullbackCompIso_eq]
  exact bigJFixed_square_app (cotangentMap_comp_pasteSquareIso hX hX' hX'' hS hS' hS'' P' P) Z
end HodgeAtoms.Stack
