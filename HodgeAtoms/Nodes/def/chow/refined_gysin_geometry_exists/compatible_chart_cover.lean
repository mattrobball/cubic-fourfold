module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compatible ambient charts of a base change of a closed immersion induce
a Cartesian square on the centre charts, with matching maps to the old centre. -/
theorem exists_closedChart_centreComparison
    {W W' Z Z' : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {w' : StackInGroupoids.Hom W' Z'}
    {q : StackInGroupoids.Hom W' W} {p : StackInGroupoids.Hom Z' Z}
    (hw : IsClosedImmersion w) (sq : IsTwoCartesian q w' w p)
    {A A' C C' : Scheme.{u}} {i : A ⟶ C} {i' : A' ⟶ C'}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    {j : StackInGroupoids.Hom (schemeStack A) W}
    {j' : StackInGroupoids.Hom (schemeStack A') W'}
    {t : StackInGroupoids.Hom (schemeStack C) Z}
    {t' : StackInGroupoids.Hom (schemeStack C') Z'}
    (h : IsTwoCartesian j (schemeStackMap i) w t)
    (h' : IsTwoCartesian j' (schemeStackMap i') w' t')
    (r : C' ⟶ C) (δ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (t'.vcomp p) ((schemeStackMap r).vcomp t)) :
    ∃ a : A' ⟶ A, IsPullback i' a r i ∧ Nonempty (@Iso _
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap a).vcomp j) (j'.vcomp q)) := by
  have hk := (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i
    (IsPullback.of_hasPullback r i)).trans (centreIdeal sq h h' r δ).symm
  let l := AlgebraicGeometry.IsClosedImmersion.lift (pullback.fst r i) i' hk.le
  have hl : l ≫ pullback.fst r i = i' := AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : IsIso l := AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq i' (pullback.fst r i)
    l hl hk.symm
  let a := l ≫ pullback.snd r i
  have ha : i' ≫ r = a ≫ i := by
    rw [← hl, Category.assoc, pullback.condition, ← Category.assoc]
  refine ⟨a, IsPullback.of_iso_pullback ⟨ha⟩ (asIso l) hl rfl, ?_⟩
  have heq := (schemeStackMap_comp_eq i' r).symm.trans
    ((congrArg schemeStackMap ha).trans (schemeStackMap_comp_eq a i))
  obtain ⟨e⟩ := sq.twoCell
  obtain ⟨e₀⟩ := h.twoCell
  obtain ⟨e₁⟩ := h'.twoCell
  have ecomp : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((j'.vcomp q).vcomp w) (((schemeStackMap a).vcomp j).vcomp w) :=
    Pseudofunctor.StrongTrans.associator j' q w ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j' e ≪≫
    (Pseudofunctor.StrongTrans.associator j' w' p).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₁ p ≪≫
    Pseudofunctor.StrongTrans.associator (schemeStackMap i') t' p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i') δ ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap i') (schemeStackMap r) t).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso heq) t ≪≫
    Pseudofunctor.StrongTrans.associator (schemeStackMap a) (schemeStackMap i) t ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a) e₀.symm ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap a) j w).symm
  obtain ⟨η, -⟩ := HodgeAtoms.IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF w
    (fun b => (isClosedImmersion_fibrewise_fullyFaithful w hw b.as.unop).symm)
    (F := j'.vcomp q) (G := (schemeStackMap a).vcomp j) ecomp
  exact ⟨η.symm⟩

/-- The covering charts required for conormal compatibility exist for an arbitrary
map to the ambient stack, without a smoothness hypothesis on that map. -/
theorem exists_refinedGysin_chartCover {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (hi : IsClosedImmersion i.left)
    (hw : IsClosedImmersion (StackOver.twoFibreProductFst g i).left) :
  (∃ (T_Y : Over (Spec (CommRingCat.of K))) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
     (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
     (_ : IsRepresentableWith (HoldsViaSome @Surjective) t_Y.left)
     (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) (_ : AlgebraicGeometry.IsClosedImmersion i_Y)
     (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
     (_ : IsTwoCartesian j_Y (schemeStackMap i_Y) i.left t_Y.left)
     (T_Z : Over (Spec (CommRingCat.of K))) (t_Z : StackOver.Hom (schemeOverStack T_Z) Z)
     (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Z.left)
     (_ : IsRepresentableWith (HoldsViaSome @Surjective) t_Z.left)
     (U_Z : Scheme.{u}) (i_Z : U_Z ⟶ T_Z.left) (_ : AlgebraicGeometry.IsClosedImmersion i_Z)
     (j_Z : StackInGroupoids.Hom (schemeStack U_Z) (StackOver.twoFibreProduct g i).X)
     (_ : IsTwoCartesian j_Z (schemeStackMap i_Z)
       (StackOver.twoFibreProductFst g i).left t_Z.left)
     (r : T_Z.left ⟶ T_Y.left) (h : U_Z ⟶ U_Y) (_ : IsPullback i_Z h r i_Y),
     (let f : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
        (schemeStackMap r).vcomp t_Y.left
      let f' : (schemeStack T_Z.left).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
        t_Z.left.vcomp g.left
      Nonempty (f ≅ f')) ∧
     (let f : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        (schemeStackMap h).vcomp j_Y
      let f' : (schemeStack U_Z).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
        j_Z.vcomp (StackOver.twoFibreProductSnd g i).left
      Nonempty (f ≅ f'))) := by
  obtain ⟨T, a, hT, hTf, ha, hs⟩ := exists_affine_etale_atlas Y hY.1 hY.2.2
  let Y₀ : StackOver (Spec (CommRingCat.of K)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
  have h₀ : IsSeparatedDMFiniteType Y₀ := schemeStackOver_dm_ft T
  have hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g a) :=
    twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY h₀ hZ a g
  obtain ⟨T', b, -, -, hb, hbs⟩ := exists_affine_etale_atlas _ hP.1 hP.2.2
  let fst := StackOver.twoFibreProductFst g a
  let snd := StackOver.twoFibreProductSnd g a
  have hf : IsRepresentableWith (HoldsViaSome @Etale) fst.left :=
    isRepresentableEtale_twoFiberProduct_fst ha Z.X.isGroupoid g.left
  have hfs : IsRepresentableWith (HoldsViaSome @Surjective) fst.left :=
    twoFiberProductFst_isRepresentableWith_gen g.left a.left Z.X.isGroupoid
      (schemeStack T.left).isGroupoid hs
  let t : StackOver.Hom (schemeOverStack T') Z :=
    Over.homMk (b.left.vcomp fst.left) (by
      change (b.left ≫ fst.left) ≫ Z.toBase = (schemeOverStack T').toBase
      have hf₀ : fst.left ≫ Z.toBase = (StackOver.twoFibreProduct g a).toBase := Over.w fst
      have hb₀ : b.left ≫ (StackOver.twoFibreProduct g a).toBase =
          (schemeOverStack T').toBase := Over.w b
      exact (Category.assoc _ _ _).trans ((congrArg (fun f => b.left ≫ f) hf₀).trans hb₀))
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t.left :=
    compositionRepresentableEtale b.left fst.left hb hf
  have hts : IsRepresentableWith (HoldsViaSome @Surjective) t.left :=
    compositionRepresentableSurjective b.left fst.left hb hbs hfs
  obtain ⟨r, ⟨er⟩⟩ := exists_schemeStackMap_iso (S := T.left) (U := T'.left) (b.left.vcomp snd.left)
  have δ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (t.left.vcomp g.left) ((schemeStackMap r).vcomp a.left) :=
    Pseudofunctor.StrongTrans.associator b.left fst.left g.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.left
        (TauCeti.Stack.twoFiberProduct.iso.{u+1,u} g.left a.left) ≪≫
      (Pseudofunctor.StrongTrans.associator b.left snd.left a.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) er a.left
  obtain ⟨U, j, u, hj, hu⟩ := exists_scheme_closed_chart i.left hi a.left
  obtain ⟨U', j', u', hj', hu'⟩ :=
    exists_scheme_closed_chart (StackOver.twoFibreProductFst g i).left hw t.left
  have sq : IsTwoCartesian (StackOver.twoFibreProductSnd g i).left
      (StackOver.twoFibreProductFst g i).left i.left g.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian g.left i.left)
  obtain ⟨h, hp, he⟩ := exists_closedChart_centreComparison hi sq hu hu' r δ
  exact ⟨T, a, ha, hs, U, j, hj, u, hu, T', t, ht, hts, U', j', hj', u', hu',
    r, h, hp, ⟨δ.symm⟩, he⟩

end HodgeAtoms.Stack
