module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Localization

public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- Let `W` and `W'` be integral schemes and `h : W' ⟶ W` a proper birational morphism: `h`
sends the generic point of `W'` to the generic point of `W` and induces an isomorphism of
stalks at the generic points. If the local ring of `W` at `y` is a discrete valuation ring,
then the fibre product of `h` with `Spec 𝒪_{W,y} ⟶ W` is an integral scheme. -/
@[blueprint "birational_alg_space.codimension_one_open.isomorphism_over_dvr_point.base_change_integral"]
theorem birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_base_change_integral
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (h : W' ⟶ W) [IsProper h]
    (hgen : h.base (genericPoint W') = genericPoint W)
    (_hbir : IsIso (h.stalkMap (genericPoint W')))
    (y : W) [IsDiscreteValuationRing (W.presheaf.stalk y)] :
    IsIntegral (pullback h (W.fromSpecStalk y)) := by
  let X := pullback h (W.fromSpecStalk y)
  let p : X ⟶ W' := pullback.fst h (W.fromSpecStalk y)
  -- `Spec 𝒪_{W,y} ⟶ W` is flat: it is a localization followed by an open immersion.
  have hflat : Flat (W.fromSpecStalk y) := by
    obtain ⟨U, hU, hyU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      W.isBasis_affineOpens (show y ∈ (⊤ : W.Opens) from trivial)
    replace hU : IsAffineOpen U := hU
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hyU]
    delta IsAffineOpen.fromSpecStalk
    have : Flat (Spec.map (W.presheaf.germ U y hyU)) := by
      rw [Flat.SpecMap_iff]
      let : Algebra Γ(W, U) (W.presheaf.stalk y) := (W.presheaf.germ U y hyU).hom.toAlgebra
      have := hU.isLocalization_stalk ⟨y, hyU⟩
      exact IsLocalization.flat (W.presheaf.stalk y)
        (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl
    infer_instance
  -- Every stalk map of `p` is bijective: surjective (preimmersion) and injective (flat local).
  have hbij : ∀ x : X, Function.Bijective (p.stalkMap x) := by
    intro x
    refine ⟨?_, p.stalkMap_surjective x⟩
    algebraize [(p.stalkMap x).hom]
    have : Module.FaithfullyFlat (W'.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap p x) (p.toLRSHom.prop x)
    exact ‹RingHom.FaithfullyFlat _›.injective
  have hred : IsReduced X := by
    have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x =>
      isReduced_of_injective (RingEquiv.ofBijective (p.stalkMap x).hom (hbij x)).symm
        (RingEquiv.ofBijective (p.stalkMap x).hom (hbij x)).symm.injective
    exact isReduced_of_isReduced_stalk X
  -- A point of `X` over the generic points of `W'` and `Spec 𝒪_{W,y}`.
  have hmem : genericPoint W ∈ Set.range (W.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec W).specializes trivial
  obtain ⟨s, hs⟩ := hmem
  obtain ⟨ξ, hξ, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := h) (g := W.fromSpecStalk y)
      (genericPoint W') s (hgen.trans hs.symm)
  -- `X` embeds in `W'` and `ξ` maps to the generic point, so `ξ` specializes to every point.
  have hirr : IrreducibleSpace X := by
    have hgenX : IsGenericPoint ξ (Set.univ : Set X) := by
      rw [isGenericPoint_iff_specializes]
      intro x
      simp only [Set.mem_univ, iff_true]
      rw [← p.isEmbedding.isInducing.specializes_iff]
      change pullback.fst h (W.fromSpecStalk y) ξ ⤳ _
      rw [hξ]
      exact (genericPoint_spec W').specializes trivial
    exact (irreducibleSpace_def X).mpr hgenX.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end HodgeAtoms.Stack
