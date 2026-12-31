module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.presentation_ext

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- A lifted square restricts to the given lift along an atlas map over the identity
as soon as the source and base comparisons agree before the unit transport. -/
theorem bigJFixed_comp_identity
    {X S Y Z : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {j : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {G : RelativeDmCotangentPresentation f} {B F : RelativeDmCotangentPresentation j}
    {g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ j ≫ h}
    (I : RelativeDmCotangentPresentationMap B F (𝟙 _) (𝟙 _) ((λ_ j) ≪≫ (ρ_ j).symm))
    (R : RelativeDmCotangentPresentationMap G B g h e)
    (P : RelativeDmCotangentPresentationMap G F g h e)
    (T : SchemeMap I.sourceMap ≫ B.source.map ≅ F.source.map)
    (D : SchemeMap I.sourceMap ≫ SchemeMap R.sourceMap ≅ SchemeMap P.sourceMap)
    (hT : T ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) F.source.map).symm = I.sourceComm)
    (hD : (α_ (SchemeMap I.sourceMap) (SchemeMap R.sourceMap) G.source.map) ≪≫
      whiskerLeftIso (SchemeMap I.sourceMap) R.sourceComm ≪≫
      (α_ (SchemeMap I.sourceMap) B.source.map g).symm ≪≫ whiskerRightIso T g =
        whiskerRightIso D G.source.map ≪≫ P.sourceComm)
    (U : SchemeMap I.baseMap ≫ B.base.map ≅ F.base.map)
    (E : SchemeMap I.baseMap ≫ SchemeMap R.baseMap ≅ SchemeMap P.baseMap)
    (hU : U ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) F.base.map).symm = I.baseComm)
    (hE : (α_ (SchemeMap I.baseMap) (SchemeMap R.baseMap) G.base.map) ≪≫
      whiskerLeftIso (SchemeMap I.baseMap) R.baseComm ≪≫
      (α_ (SchemeMap I.baseMap) B.base.map h).symm ≪≫ whiskerRightIso U h =
        whiskerRightIso E G.base.map ≪≫ P.baseComm) :
    (I.comp R).transport (λ_ g) (λ_ h) e (bigJFixed_fold_unitor e) = P := by
  obtain ⟨⟨s, hs⟩, ⟨b, hb⟩⟩ := I.comp_atlasCells R
  apply bigJFixed_presentation_ext
  · refine ((I.comp R).transport_sourcePair (λ_ g) (λ_ h) e (bigJFixed_fold_unitor e)).trans ?_
    refine bigJFixed_atlas_pair _ _ (s ≪≫ D) ?_
    rw [hs]
    exact bigJFixed_fold_cell I.sourceComm R.sourceComm P.sourceComm T D hT hD s
  · refine ((I.comp R).transport_basePair (λ_ g) (λ_ h) e (bigJFixed_fold_unitor e)).trans ?_
    refine bigJFixed_atlas_pair _ _ (b ≪≫ E) ?_
    rw [hb]
    exact bigJFixed_fold_cell I.baseComm R.baseComm P.baseComm U E hU hE b

end HodgeAtoms.Stack
