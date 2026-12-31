module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point.generic_fibre_point
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- Let `W` and `W'` be integral schemes and `h : W' ⟶ W` a birational morphism: `h` sends the
generic point of `W'` to the generic point of `W` and induces an isomorphism of stalks at the
generic points. If the local ring of `W` at `y` is a discrete valuation ring, then exactly one
point of the fibre product of `h` with `Spec 𝒪_{W,y} ⟶ W` lies over the generic point of
`Spec 𝒪_{W,y}`. -/
@[blueprint "birational_alg_space.codimension_one_open.isomorphism_over_dvr_point.generic_fibre_one_point"]
theorem birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_generic_fibre_one_point
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (h : W' ⟶ W)
    (hgen : h.base (genericPoint W') = genericPoint W)
    (hbir : IsIso (h.stalkMap (genericPoint W')))
    (y : W) [IsDiscreteValuationRing (W.presheaf.stalk y)] :
    ∃! x : (pullback h (W.fromSpecStalk y) : Scheme),
      (pullback.snd h (W.fromSpecStalk y)).base x =
        genericPoint (Spec (W.presheaf.stalk y)) := by
  -- The generic point of `Spec 𝒪_{W,y}` maps to the generic point of `W`.
  have hS : W.fromSpecStalk y (genericPoint (Spec (W.presheaf.stalk y))) = genericPoint W := by
    have hmem : genericPoint W ∈ Set.range (W.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact (genericPoint_spec W).specializes trivial
    obtain ⟨s, hs⟩ := hmem
    have h1 : W.fromSpecStalk y (genericPoint (Spec (W.presheaf.stalk y))) ⤳ genericPoint W := by
      rw [← hs]
      exact ((genericPoint_spec _).specializes trivial).map (W.fromSpecStalk y).continuous
    exact (h1.antisymm ((genericPoint_spec W).specializes trivial)).eq
  -- The only point of `W'` over the generic point of `W` is the generic point of `W'`.
  have hfib := birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_generic_fibre_point
    W W' h hgen hbir
  refine ⟨(Scheme.Pullback.exists_preimage_pullback (f := h) (g := W.fromSpecStalk y)
      (genericPoint W') _ (hgen.trans hS.symm)).choose,
    (Scheme.Pullback.exists_preimage_pullback (f := h) (g := W.fromSpecStalk y)
      (genericPoint W') _ (hgen.trans hS.symm)).choose_spec.2, ?_⟩
  have hfst : ∀ x : (pullback h (W.fromSpecStalk y) : Scheme),
      (pullback.snd h (W.fromSpecStalk y)).base x = genericPoint (Spec (W.presheaf.stalk y)) →
      (pullback.fst h (W.fromSpecStalk y)).base x = genericPoint W' := by
    intro x hx
    apply hfib
    have := congr((($(pullback.condition (f := h) (g := W.fromSpecStalk y))).base x))
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [this, hx, hS]
  intro x hx
  apply (pullback.fst h (W.fromSpecStalk y)).isEmbedding.injective
  rw [hfst x hx, (Scheme.Pullback.exists_preimage_pullback (f := h) (g := W.fromSpecStalk y)
      (genericPoint W') _ (hgen.trans hS.symm)).choose_spec.1]

end HodgeAtoms.Stack
