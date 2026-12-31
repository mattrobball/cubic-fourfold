module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs

import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_formula
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Refine an affine ambient chart by a single affine surjective étale
scheme so that the map to the target factors through an affine étale atlas.
The comparison and both structure maps are retained. -/
theorem regularSpecialization_ambientRefinement {K : Type u} [Field K]
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (P : Over (Spec (CommRingCat.of K))) [IsAffine P.left] [LocallyOfFiniteType P.hom]
    (g : StackOver.Hom (schemeOverStack P) Y) :
    ∃ (T : Over (Spec (CommRingCat.of K))) (a : StackOver.Hom (schemeOverStack T) Y)
      (P' : Over (Spec (CommRingCat.of K))) (l : P'.left ⟶ P.left) (r : P'.left ⟶ T.left),
      IsAffine T.left ∧ LocallyOfFiniteType T.hom ∧
      IsRepresentableWith (HoldsViaSome @Etale) a.left ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a.left ∧
      IsAffine P'.left ∧ LocallyOfFiniteType P'.hom ∧ Etale l ∧ Surjective l ∧
      l ≫ P.hom = P'.hom ∧ r ≫ T.hom = P'.hom ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp a.left) ((schemeStackMap l).vcomp g.left)) := by
  let Z := schemeOverStack P
  have hZ : IsSeparatedDMFiniteType Z := schemeStackOver_dm_ft P
  obtain ⟨T, a, hT, hTf, ha, hs⟩ := exists_affine_etale_atlas Y hY.1 hY.2.2
  let Y₀ : StackOver (Spec (CommRingCat.of K)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
  have h₀ : IsSeparatedDMFiniteType Y₀ := schemeStackOver_dm_ft T
  have hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g a) :=
    twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY h₀ hZ a g
  obtain ⟨T', b, hT', hTf', hb, hbs⟩ := exists_affine_etale_atlas _ hP.1 hP.2.2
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
  obtain ⟨l, ⟨el⟩⟩ := exists_schemeStackMap_iso (S := P.left) (U := T'.left) t.left
  have hl : t.left = schemeStackMap l := hom_schemeStack_eq_of_iso el
  have lr := schemeChart_over_of_iso g a t r δ.symm
  have lp : l ≫ P.hom = T'.hom := by
    have hw : t.left.vcomp (schemeStackMap P.hom) = schemeStackMap T'.hom := Over.w t
    rw [hl, ← schemeStackMap_comp_eq] at hw
    exact eq_of_schemeStackMap_iso (eqToIso hw)
  rw [hl] at ht hts δ
  exact ⟨T, a, T', l, r, hT, hTf, ha, hs, hT', hTf',
    etale_of_isRepresentableWith_etale_schemeStackMap l ht,
    surjective_of_isRepresentableWith_schemeStackMap l hts, lp, lr, ⟨δ.symm⟩⟩
end HodgeAtoms.Stack
