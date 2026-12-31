module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point.base_change_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point.generic_fibre_one_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point.valuative_section
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- Let `W` and `W'` be integral schemes and `h : W' ⟶ W` a proper birational morphism: `h`
sends the generic point of `W'` to the generic point of `W` and induces an isomorphism of
stalks at the generic points. If the local ring of `W` at `y` is a discrete valuation ring,
then the base change of `h` along `Spec 𝒪_{W,y} ⟶ W` is an isomorphism. -/
@[blueprint "birational_alg_space.codimension_one_open.isomorphism_over_dvr_point"]
theorem birational_algSpace_codimension_one_open_isomorphism_over_dvr_point
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (h : W' ⟶ W) [IsProper h]
    (hgen : h.base (genericPoint W') = genericPoint W)
    (hbir : IsIso (h.stalkMap (genericPoint W')))
    (y : W) [IsDiscreteValuationRing (W.presheaf.stalk y)] :
    IsIso (pullback.snd h (W.fromSpecStalk y)) := by
  let hS := pullback.snd h (W.fromSpecStalk y)
  obtain ⟨s, hs⟩ := birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_valuative_section
    W W' h hgen hbir y
  have hX : IsIntegral (pullback h (W.fromSpecStalk y)) :=
    birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_base_change_integral
      W W' h hgen hbir y
  obtain ⟨x₀, -, hx₀⟩ :=
    birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_generic_fibre_one_point
      W W' h hgen hbir y
  -- `s` is a section of the separated morphism `hS`, hence a closed immersion.
  have hiso : IsIso (s ≫ hS) := by rw [hs]; infer_instance
  have hcl : IsClosedImmersion s := by
    have h1 : IsClosedImmersion (pullback.lift (𝟙 _) s (Category.id_comp (s ≫ hS))) :=
      inferInstance
    have h2 : s = pullback.lift (𝟙 _) s (Category.id_comp (s ≫ hS)) ≫
        pullback.snd (s ≫ hS) hS := (pullback.lift_snd _ _ _).symm
    rw [h2]
    infer_instance
  have h3 : hS.base (s.base (genericPoint (Spec (W.presheaf.stalk y)))) =
      genericPoint (Spec (W.presheaf.stalk y)) := by
    have := congr($(hs).base (genericPoint (Spec (W.presheaf.stalk y))))
    exact this
  -- The generic point of the fibre product lies over the generic point of `S`.
  have hξ : hS.base (genericPoint (pullback h (W.fromSpecStalk y) : Scheme)) =
      genericPoint (Spec (W.presheaf.stalk y)) := by
    have h1 : genericPoint (pullback h (W.fromSpecStalk y) : Scheme) ⤳ s.base (genericPoint _) :=
      (genericPoint_spec _).specializes trivial
    have h2 := h1.map hS.base.hom.continuous
    rw [h3] at h2
    exact (h2.antisymm ((genericPoint_spec _).specializes trivial)).eq
  have hsx : s.base (genericPoint (Spec (W.presheaf.stalk y))) =
      genericPoint (pullback h (W.fromSpecStalk y) : Scheme) := by
    have e1 := hx₀ _ hξ
    have e2 := hx₀ (s.base (genericPoint (Spec (W.presheaf.stalk y)))) h3
    exact e2.trans e1.symm
  have hsurj : Surjective s := by
    refine ⟨fun z => ?_⟩
    have hclosed : IsClosed (Set.range s.base) := s.isClosedEmbedding.isClosed_range
    have hmem : genericPoint (pullback h (W.fromSpecStalk y) : Scheme) ∈ Set.range s.base :=
      ⟨_, hsx⟩
    have hdense : closure {genericPoint (pullback h (W.fromSpecStalk y) : Scheme)} = Set.univ :=
      (genericPoint_spec _).def
    have : Set.range s.base = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hdense]
      exact hclosed.closure_subset_iff.2 (by simpa using hmem)
    exact (this ▸ Set.mem_univ z : z ∈ Set.range s.base)
  have : IsIso s := isIso_of_isClosedImmersion_of_surjective s
  exact IsIso.of_isIso_comp_left s hS

end HodgeAtoms.Stack
