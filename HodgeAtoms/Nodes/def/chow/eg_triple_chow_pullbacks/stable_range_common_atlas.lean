module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

/-! # An atlas of the common comparison space

From an étale atlas `U'` of the mixed space of `a`, the flat first projection of pure relative
dimension `dim c` from the common comparison space gives an étale atlas `U_Y` of the common space
with `dim U_Y ≤ dim U' + dim c`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An étale atlas of the common comparison space of `a` and `c`, of Krull dimension at most that
of a given étale atlas of the mixed space of `a` plus the dimension of the good pair of `c`. -/
theorem eg_common_atlas_dim_bound {K : Type u} [Field K] {t : ℕ}
    {Q : StackOver (Spec (CommRingCat.of K))}
    {q : StackOver.Hom Q (quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))} {v d : ℤ}
    (h : EdidinGrahamChowComparisons q v d) (a c : EdidinGrahamStablePair (K := K) t v d)
    (U' : Scheme.{u}) (p' : StackInGroupoids.Hom (schemeStack U') (a.mixed q).X)
    (hp'_et : IsRepresentableWith (HoldsViaSome @Etale) p')
    (hp'_surj : IsRepresentableWith (HoldsViaSome @Surjective) p') :
    ∃ (U_Y : Scheme.{u}) (p_Y : StackInGroupoids.Hom (schemeStack U_Y) (a.common c q).X)
      (s_Y : U_Y ⟶ Spec (CommRingCat.of K)),
      IsRepresentableWith (HoldsViaSome @Etale) p_Y ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p_Y ∧
      LocallyOfFiniteType s_Y ∧
      topologicalKrullDim U_Y ≤ topologicalKrullDim U' + ((c.pair.dimension : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨⟨U_Y, p_pb, hpb_et, hpb_surj⟩, hpure⟩ := (h.fstDim a c) U' p'
  let f_Y : U_Y ⟶ U' := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U_Y) (Y := yoneda.obj U')
    (p_pb.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.commonFst c q).left p')))
  have hf_pure : PureRelativeDimension c.pair.dimension f_Y := hpure U_Y p_pb hpb_et hpb_surj
  let fst_pb := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.commonFst c q).left p'
  have hfst_et : IsRepresentableWith (HoldsViaSome @Etale) fst_pb :=
    twoFiberProductFst_isRepresentableWith_gen (a.commonFst c q).left p'
      (a.common c q).X.isGroupoid (schemeStack U').isGroupoid hp'_et
  have hfst_surj : IsRepresentableWith (HoldsViaSome @Surjective) fst_pb :=
    twoFiberProductFst_isRepresentableWith_gen (a.commonFst c q).left p'
      (a.common c q).X.isGroupoid (schemeStack U').isGroupoid hp'_surj
  let p_Y : StackInGroupoids.Hom (schemeStack U_Y) (a.common c q).X := p_pb.vcomp fst_pb
  have hpY_et : IsRepresentableWith (HoldsViaSome @Etale) p_Y :=
    compositionRepresentableEtale p_pb fst_pb hpb_et hfst_et
  have hpY_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_Y :=
    compositionRepresentableSurjective p_pb fst_pb hpb_et hpb_surj hfst_surj
  have hlft := IntegralSubstack.chart_locallyOfFiniteType (a.common c q) (h.comparisonDM a c).2.2
    U_Y p_Y hpY_et
  have : IsLocallyNoetherian U_Y := @LocallyOfFiniteType.isLocallyNoetherian _ _ _ hlft _
  exact ⟨U_Y, p_Y, _, hpY_et, hpY_surj, hlft,
    topologicalKrullDim_le_add_of_relativeDimensionLE f_Y⟩

end HodgeAtoms.Stack
