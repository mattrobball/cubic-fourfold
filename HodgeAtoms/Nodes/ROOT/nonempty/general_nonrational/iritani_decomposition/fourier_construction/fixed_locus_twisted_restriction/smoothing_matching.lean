module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_pull
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Identify the matching term with the restriction of the conormal
of the smoothing parameter, in cohomological degree minus one. -/
theorem bigJFixed_smoothing_matching {C M : StackOver S} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left))
    {Q P D B : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (hD : IsAlgebraicStack D) (hB : IsAlgebraicStack B)
    {n : St P ⟶ St A.nodes.X} {p : St P ⟶ St D} {γ : St D ⟶ St B} {h : St A.base.X ⟶ St B}
    (hc : IsTwoCartesian ((n.vcomp A.inc.left).vcomp A.family.left) p h γ)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) h)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    {q : St Q ⟶ St D} (z : St Q ⟶ St P) (c : z ≫ p ≅ q)
    (G : RelativeDmCotangentPresentation (q ≫ γ))
    (T : RelativeDmCotangentPresentation γ) (hT : G.base = T.base) :
    let K := E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj K
    ∃ (R : RelativeDmCotangentPresentation q)
      (W : StackCotangentTransitivityForComposite q γ hQ hD hB R G),
      Nonempty (W.pullback ≅ ((DerivedCategory.singleFunctor _ 0).obj
        ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj L))⟦(1 : ℤ)⟧) := by
  intro K L
  have rep : IsRepresentableWith (fun _ _ _ => True) n :=
    ⟨hn.1,hn.2.1,fun X x => by
      obtain ⟨R,_⟩ := hn.2.2 X x
      exact ⟨R,trivial⟩⟩
  have hP := isDeligneMumford_of_representable n rep A.nodesDM.1
  let v := A.inc.left.vcomp A.family.left
  have hw : IsTwoCartesian (n.vcomp v) p h γ :=
    isTwoCartesian_of_iso_top_bot
      (Bicategory.associator (B := SchPseudofunctor.{0}) n A.inc.left A.family.left)
      (Iso.refl γ) hc
  obtain ⟨e,he⟩ := exists_twoCartesianCell (isTwoCartesian_swap hw)
  obtain ⟨J,R,W,⟨i⟩⟩ := bigJFixed_matching_pullback hQ hP hD A.baseDM.1 hB he hs z c G T hT
  have hi := relativeDmCotangent_etale_isIso A.nodesDM.1 hP A.baseDM.1.isAlgebraicStack v n hn E J
  obtain ⟨j⟩ := bigJFixed_smoothing_pull A E hQ (z.vcomp n)
  let m := (RelativeDmCotangentDescent A.nodesDM.1 hP A.baseDM.1.isAlgebraicStack
    A.baseDM.1.isAlgebraicStack v (n.vcomp v) n (𝟙 A.base.X.toSchPseudofunctor)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (n.vcomp v)).symm E J).val
  have : IsIso m := hi
  exact ⟨R,W,⟨i.symm ≪≫ (dmStackDerivedPullback z hP hQ).mapIso (asIso m).symm ≪≫
    ((dmDerivedPullbackCompIso n z A.nodesDM.1 hP hQ).app K).symm ≪≫ j⟩⟩

end HodgeAtoms.Stack
