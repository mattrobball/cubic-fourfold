module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_assembly
public import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedPullbackTools
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_heights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- On a reduced scheme, if `Z` is a nonzero ideal sheaf contained in `W`, then the support of `W`
is not the whole scheme. -/
theorem supportSet_ne_univ_of_le {Y : Scheme.{u}} [IsReduced Y] {Z W : Y.IdealSheafData}
    (hZ : Z ≠ ⊥) (hle : Z ≤ W) : W.supportSet ≠ Set.univ := by
  intro h
  have hW : W = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.mp (TopologicalSpace.Closeds.ext h)
  exact hZ (le_bot_iff.mp (hW ▸ hle))

/-- An irreducible closed subscheme that is not supported everywhere has generic point of positive
codimension in an irreducible scheme. -/
theorem coheight_generic_ne_zero {Y : Scheme.{u}} [IrreducibleSpace Y] (W : Y.IdealSheafData)
    [IrreducibleSpace W.subscheme] (hW : W.supportSet ≠ Set.univ) :
    Order.coheight (W.subschemeι (genericPoint W.subscheme)) ≠ 0 := by
  intro h
  have hη := TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    (Order.coheight_eq_zero.mp h)
  apply hW
  refine Set.eq_univ_of_forall fun y => ?_
  have hmem : W.subschemeι (genericPoint W.subscheme) ∈ (W.support : Set Y) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  have hspec := genericPoint_specializes (α := Y) y
  rw [← hη] at hspec
  exact hspec.mem_closed W.support.isClosed hmem

/-- A factor, with support disjoint from the other factor, of a smooth center is smooth. -/
theorem smooth_of_mul_factor {Y T : Scheme.{u}} (f : Y ⟶ T) {Z K J : Y.IdealSheafData}
    (hZ : Z = K * J) [Smooth (Z.subschemeι ≫ f)]
    (hdisj : Disjoint (K.support : Set Y) (J.support : Set Y)) :
    Smooth (J.subschemeι ≫ f) := by
  refine smooth_subschemeι_of_comap_eq f (Z := Z) K.support.compl ?_ ?_
  · intro x hx hK
    exact Set.disjoint_left.mp hdisj hK hx
  · have hKtop : K.comap (Scheme.Opens.ι K.support.compl) = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
      exact TopologicalSpace.Closeds.ext (Set.eq_empty_of_forall_notMem fun x hx => x.2 hx)
    rw [hZ, Scheme.IdealSheafData.hironaka_comap_mul, hKtop, ← Scheme.IdealSheafData.one_eq_top,
      one_mul]

/-- Two reduced closed subschemes, one a connected component of `J` and the other an irreducible
connected component of `Z ⊇ J` lying in `J`, are equal once they share a point. -/
theorem eq_component_of_mem {Y : Scheme.{u}} {Z J W V : Y.IdealSheafData}
    [IsReduced W.subscheme] [IsReduced V.subscheme] [IrreducibleSpace V.subscheme]
    (hJZ : (J.support : Set Y) ⊆ Z.support) (hVJ : (V.support : Set Y) ⊆ J.support)
    (hW : ∀ x ∈ (W.support : Set Y),
      (W.support : Set Y) = connectedComponentIn (J.support : Set Y) x)
    (hV : ∀ x ∈ (V.support : Set Y),
      (V.support : Set Y) = connectedComponentIn (Z.support : Set Y) x)
    {y : Y} (hyW : y ∈ (W.support : Set Y)) (hyV : y ∈ (V.support : Set Y)) : W = V := by
  have hVconn : _root_.IsPreconnected (V.support : Set Y) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact isPreconnected_range V.subschemeι.continuous
  have hsub1 : (V.support : Set Y) ⊆ W.support := by
    rw [hW y hyW]
    exact hVconn.subset_connectedComponentIn hyV hVJ
  have hsub2 : (W.support : Set Y) ⊆ V.support := by
    rw [hW y hyW, hV y hyV]
    exact connectedComponentIn_mono y hJZ
  have hs : W.support = V.support :=
    TopologicalSpace.Closeds.ext (Set.Subset.antisymm hsub2 hsub1)
  rw [← Hironaka.Resolution.vanishingIdeal_support_of_isReduced W, hs,
    Hironaka.Resolution.vanishingIdeal_support_of_isReduced V]

/-- If a point of a closed subscheme `Z` of codimension gap at least two lies on a smaller closed
subscheme `W` of constant codimension `r`, then `r` is at least two. -/
theorem two_le_of_gap {Y : Scheme.{u}} {Z W : Y.IdealSheafData} (hle : Z ≤ W) (r : ℕ)
    (hr : ∀ z : W.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (W.subschemeι z))
    (x : Z.subscheme) (w : W.subscheme) (hw : W.subschemeι w = Z.subschemeι x)
    (hx : ∃ m r' : ℕ, 2 ≤ r' ∧ (m : ℕ∞) = Order.coheight x ∧
      ((m + r' : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι x)) : 2 ≤ r := by
  obtain ⟨m, r', hr', hm, hmr⟩ := hx
  obtain ⟨m₁, hm₁, hmr₁⟩ := hr w
  have hcomp : ∀ a, Z.subschemeι (Scheme.IdealSheafData.inclusion hle a) = W.subschemeι a := by
    intro a
    have h := congr($(Scheme.IdealSheafData.inclusion_subschemeι hle) a)
    rwa [Scheme.Hom.comp_apply] at h
  have hinj : Function.Injective (Scheme.IdealSheafData.inclusion hle) := by
    intro a b hab
    apply W.subschemeι.isClosedEmbedding.injective
    rw [← hcomp, ← hcomp, hab]
  have hφ : Scheme.IdealSheafData.inclusion hle w = x :=
    Z.subschemeι.isClosedEmbedding.injective ((hcomp w).trans hw)
  have hle' := coheight_le_of_injective _ hinj w
  rw [hφ, ← hm₁, ← hm] at hle'
  have hle'' : m₁ ≤ m := by exact_mod_cast hle'
  have heq : ((m₁ + r : ℕ) : ℕ∞) = ((m + r' : ℕ) : ℕ∞) := by
    rw [hmr₁, hmr, hw]
  have heq' : m₁ + r = m + r' := by exact_mod_cast heq
  omega

/-- A connected component of the support of `Z`, given as a closed subscheme, is the image of the
topological connected component of any of its points in the subscheme `Z`. -/
theorem support_eq_image_connectedComponent {Y : Scheme.{u}} {Z V : Y.IdealSheafData}
    (hV : ∀ x ∈ (V.support : Set Y),
      (V.support : Set Y) = connectedComponentIn (Z.support : Set Y) x)
    (x : Z.subscheme) (hx : Z.subschemeι x ∈ (V.support : Set Y)) :
    (V.support : Set Y) = Z.subschemeι '' connectedComponent x := by
  rw [image_connectedComponent_subscheme]
  exact hV _ hx

end HodgeAtoms
