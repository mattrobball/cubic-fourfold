module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_equiv.api
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.def.chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The iterated bundle and the direct sum are properly equivalent over the base,
with both prescribed universal sections as coordinates. -/
theorem coneSpecialization_sumEquiv {B : Scheme.{u}} {W : StackOver B}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ}
    (Q U : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (hG : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 G))
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c)
      (stackFiniteLocallyFree_biprod Q U))
    (hL : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 L))
    (I : AlgebraicVectorBundleTotalSpaceZeroSection G.total hG.1 r
      (stackFiniteLocallyFree_pullback G.proj Q))
    (hI : IsSeparatedDMFiniteType (bundleTotalSpace hG.1 I)) :
    ∃ a : StackOver.Hom (bundleTotalSpace hG.1 I) (bundleTotalSpace hW.1 L),
      IsProperMorphismDMStacks hI hL a ∧ a.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (bundleTotalSpace hG.1 I).X.toSchPseudofunctor)
        (G := W.X.toSchPseudofunctor))
        (a.left.vcomp (bundleProj hW.1 L).left)
        ((bundleProj hG.1 I).left.vcomp (bundleProj hW.1 G).left)) ∧
      a.left.vcomp L.proj = I.proj.vcomp G.proj ∧
      ∀ x : I.total.toSchPseudofunctor.CoGrothendieck,
        let y := (Pseudofunctor.CoGrothendieck.map a.left).obj x
        let t := Opposite.op ((Pseudofunctor.CoGrothendieck.map L.proj).obj y)
        HEq (((stackFiniteLocallyFree_biprod_fst Q U).val.app t)
          (L.universal.1 (Opposite.op y))) (I.universal.1 (Opposite.op x)) ∧
        HEq (((stackFiniteLocallyFree_biprod_snd Q U).val.app t)
          (L.universal.1 (Opposite.op y)))
          (G.universal.1 (Opposite.op ((Pseudofunctor.CoGrothendieck.map I.proj).obj x))) := by
  obtain ⟨f, hf, hproj, hcoords⟩ := coneSpecialization_sumLift Q U G L I
  have hw : f.vcomp (L.proj.vcomp W.toBase) = I.proj.vcomp (G.proj.vcomp W.toBase) := by
    rw [← strongTrans_vcomp_assoc, hproj, strongTrans_vcomp_assoc]
  let a : StackOver.Hom (bundleTotalSpace hG.1 I) (bundleTotalSpace hW.1 L) :=
    Over.homMk f hw
  refine ⟨a, isProperMorphismDMStacks_of_isClosedImmersion hI hL a ?_, hf,
    ⟨eqToIso hproj⟩, hproj, hcoords⟩
  exact (isClosedImmersion_iff_isRepresentableWith _).mpr
    (isRepresentableWith_of_iso (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) a.left)
      ((isClosedImmersion_iff_isRepresentableWith _).mp
        (Stack.IsClosedImmersion.precomp_fiberwiseEquiv a.left hf _ (isClosedImmersion_id L.total))))

end HodgeAtoms
