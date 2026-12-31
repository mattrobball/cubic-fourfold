module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle_map.api
public import HodgeAtoms.Nodes.def.chow.stack_closed_immersion
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed_immersion
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The inclusion of a kernel subbundle is a closed immersion, obtained by
pulling back the zero section in the prescribed bundle coordinates. -/
theorem coneSpecialization_subbundleMap {B : Scheme.{u}} {W : StackOver B}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ}
    (Q U A : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c) A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r Q)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h)) :
    ∃ (i : StackOver.Hom (bundleTotalSpace hW.1 G) (bundleTotalSpace hW.1 V))
      (b : StackOver.Hom (bundleTotalSpace hW.1 V) (bundleTotalSpace hW.1 D)),
      Stack.IsClosedImmersion i.left ∧
      IsTwoCartesian G.proj i.left D.zero b.left ∧
      i.left.vcomp V.proj = G.proj ∧
      (∀ x : G.total.toSchPseudofunctor.CoGrothendieck,
        HEq (V.universal.1 (op ((map i.left).obj x)))
          (j.val.app (op ((map G.proj).obj x)) (G.universal.1 (op x)))) ∧
      b.left.vcomp D.proj = V.proj ∧
      ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        HEq (D.universal.1 (op ((map b.left).obj y)))
          (p.val.app (op ((map V.proj).obj y)) (V.universal.1 (op y))) := by
  obtain ⟨i, b, sq, hi, hi', hb, hb'⟩ := coneSpecialization_kernelMaps hW Q U A G V D j p h hs
  exact ⟨i, b, isClosedImmersion_top_of_isTwoCartesian (isTwoCartesian_swap sq)
    (vectorBundleZeroSection_isClosedImmersion W hW.1 r Q D), sq, hi, hi', hb, hb'⟩

end HodgeAtoms
