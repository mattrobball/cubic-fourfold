module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.def.stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.def.chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.affine_projection
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.pullback_epi
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_square
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_fibre
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_eval
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.projected_chart
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scheme_transfer
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The total-space map realizing an étale epimorphism is flat of the pointwise
rank difference. The epimorphism only needs to split on an affine atlas. -/
theorem flatPure_bundle_projection_of_etale_epi {B : Scheme.{u}} [CompactSpace B] [QuasiSeparatedSpace B]
    (X : StackOver B) (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {r s d : ℕ} {E F : StackFiniteLocallyFreeModule X.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX s F)
    (p : E.carrier ⟶ F.carrier) [Epi (stackFiniteLocallyFree_toEtaleMap p)]
    (hr : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (a : x.base),
      (E.pullback x).rank a = (F.pullback x).rank a + d)
    (f : StackInGroupoids.Hom V.total W.total) (hf : f.vcomp W.proj = V.proj)
    (hs : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
      ∃ e : (map W.proj).obj ((map f).obj y) = (map V.proj).obj y,
        W.universal.1 (op ((map f).obj y)) =
          (F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom e).op
            (p.val.app _ (V.universal.1 (op y)))) :
    IsFlatMorphismDMStacks f ∧ IsPureRelativeDimensionDMStacks f d := by
  obtain ⟨U, u, hU, -, huE, huS⟩ := exists_affine_etale_atlas X hX hft
  let R := Γ(U.left, ⊤)
  let T := Spec R
  let t : StackInGroupoids.Hom (schemeStack T) X.X :=
    (schemeStackMap U.left.isoSpec.inv).vcomp u.left
  obtain ⟨htE, htS⟩ := isRepresentableWith_etale_surjective_comp_scheme
    U.left.isoSpec.inv u.left huE huS
  let x : X.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let φ := stackFiniteLocallyFree_pullbackHom p x
  have : Epi φ.hom := stackFiniteLocallyFree_pullbackHom_epi_of_etale X hX
    V.rank_eq W.rank_eq p x
  let P := (totalSpaceScheme T).obj (E.pullback x)
  let Q := (totalSpaceScheme T).obj (F.pullback x)
  let g : P.left ⟶ Q.left := ((totalSpaceScheme T).map φ).left
  obtain ⟨hflat, hpure⟩ := flat_pure_totalSpaceMap_of_epi_spec (R := R) φ d (hr x)
  have : LocallyOfFiniteType g := by
    have : SmoothOfRelativeDimension r P.hom :=
      totalSpaceScheme_smoothOfRelativeDimension (E.pullback x) (V.rank_eq x)
    have : Smooth P.hom := SmoothOfRelativeDimension.smooth r P.hom
    have : LocallyOfFiniteType (g ≫ Q.hom) := by
      rw [show g ≫ Q.hom = P.hom from MorphismProperty.Over.w ((totalSpaceScheme T).map φ)]
      infer_instance
    exact locallyOfFiniteType_of_comp g Q.hom
  obtain ⟨k, sq, hk⟩ := isTwoCartesian_bundleChartMap V.proj W.proj f hf t
  let b : StackInGroupoids.Hom (StackInGroupoids.twoFiberProduct W.proj t) W.total :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} W.proj t
  have hbE : IsRepresentableWith (HoldsViaSome @Etale) b :=
    twoFibreProductFst_isRepresentableWith W.proj t htE
  have hbS : IsRepresentableWith (HoldsViaSome @Surjective) b :=
    twoFibreProductFst_isRepresentableWith W.proj t htS
  obtain ⟨e, he, ev⟩ := exists_bundleChartEquiv_eval V t
  obtain ⟨e', he', ev'⟩ := exists_bundleChartEquiv_eval W t
  suffices H : IsFlatMorphismDMStacks k ∧ IsPureRelativeDimensionDMStacks k d from
    isFlat_and_pure_of_isTwoCartesian_of_locallyLiftable sq
      (locallyLiftable_of_isRepresentableWith b hbE hbS) H.1 H.2
  have : Flat g := hflat
  have : PureRelativeDimension d g := hpure
  refine flatPure_of_chartEquivalences k e e' he he' g (fun z i => ?_)
  let c : CategoricalPullback (V.proj.app ⟨op P.left⟩).toFunctor (t.app ⟨op P.left⟩).toFunctor :=
    (e.app ⟨op P.left⟩).toFunctor.obj ⟨⟨𝟙 P.left⟩⟩
  let a := (ι X.X.toSchPseudofunctor P.left).map c.iso.hom ≫
    (map t).map (schemeStackHomT P.left c.snd.down.as)
  let v : V.total.toSchPseudofunctor.CoGrothendieck := ⟨P.left, c.fst⟩
  let w := (f.app ⟨op P.left⟩).toFunctor.obj c.fst
  let h := congrArg (fun j : StackInGroupoids.Hom V.total X.X =>
    (j.app ⟨op P.left⟩).toFunctor.obj c.fst) hf
  obtain ⟨h₀, hs₀⟩ := hs v
  have hw : W.universal.1 (op ⟨P.left, w⟩) =
      (F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((ι X.X.toSchPseudofunctor P.left).map (eqToHom h)).op
        (p.val.app _ (V.universal.1 (op v))) := by
    rw [eqToHom_map]
    exact hs₀
  have hproj := projected_bundleChartMorphism V W p c.fst w h hw a
  have hi := bundleChartMorphism_left_of_fibre W t i.hom
  refine (ev' P.left z).symm.trans (hi.trans ?_)
  rw [hk (op P.left) c]
  dsimp only [Iso.trans_hom, eqToIso.hom]
  rw [Functor.map_comp, Category.assoc]
  exact hproj.trans ((congrArg (fun l => l ≫ g) (ev P.left (𝟙 P.left))).trans (Category.id_comp g))

end HodgeAtoms.Stack
