module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_conormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_neighborhood
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "dm" X:arg => schemeStack_isDeligneMumford X

/-- The node map of any smoothing ambient has smooth affine closed charts
covering the node atlas. Each computes the relative complex as the shifted
conormal of its immersion. -/
theorem bigJFixed_smoothing_local {C M : StackOver S} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left)) :
    IsRepresentableWith (HoldsViaSome @Surjective) A.toNodes ∧
    ∀ x : A.locus, ∃ (X Y : Scheme.{0}) (a : X ⟶ A.locus) (b : Y ⟶ A.chart.base)
      (i : X ⟶ Y) (p : Y ⟶ S),
      IsAffine X ∧ IsAffine Y ∧ IsOpenImmersion a ∧ x ∈ Set.range a ∧ Etale b ∧
      AlgebraicGeometry.IsClosedImmersion i ∧ Smooth p ∧ Smooth (i ≫ p) ∧
      i ≫ b = a ≫ A.inclusion ≫ A.chart.family ∧
      let n := (schemeStackMap a).vcomp A.toNodes
      IsRepresentableWith (HoldsViaSome @Etale) n ∧
      Nonempty ((dmStackDerivedPullback n A.nodesDM.1 (dm X)).obj
        (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj
          (dmConormalModule (schemeStackMap i) (dm Y) (dm X)))⟦(1 : ℤ)⟧) := by
  obtain ⟨hn,hs,⟨e⟩,p,hp,hp'⟩ := bigJFixed_smoothing_atlas A
  refine ⟨hs, fun x => ?_⟩
  obtain ⟨X,Y,a,b,i,hX,hY,ha,hb,hi,he,hx⟩ := bigJFixed_smoothing_neighborhood A x
  have h : Smooth (i ≫ b ≫ p) := by
    rw [← Category.assoc, he, Category.assoc]
    infer_instance
  let n := (schemeStackMap a).vcomp A.toNodes
  let m := (schemeStackMap b).vcomp A.chart.toBase
  have hn' := compositionRepresentableEtale _ _ (schemeStackMap_representableEtale a) hn
  have hb' := compositionRepresentableEtale _ _ (schemeStackMap_representableEtale b) A.etale
  refine ⟨X,Y,a,b,i,b ≫ p,hX,hY,ha,hx,hb,hi,inferInstance,h,he,hn',?_⟩
  refine bigJFixed_smoothing_conormal A.nodesDM.1 A.baseDM.1.isAlgebraicStack _ E
    i (b ≫ p) n m hn' hb' ?_
  have eq : (schemeStackMap a).vcomp (schemeStackMap (A.inclusion ≫ A.chart.family)) =
      (schemeStackMap i).vcomp (schemeStackMap b) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, he]
  exact Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ e ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso eq) _ ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _

end HodgeAtoms.Stack
