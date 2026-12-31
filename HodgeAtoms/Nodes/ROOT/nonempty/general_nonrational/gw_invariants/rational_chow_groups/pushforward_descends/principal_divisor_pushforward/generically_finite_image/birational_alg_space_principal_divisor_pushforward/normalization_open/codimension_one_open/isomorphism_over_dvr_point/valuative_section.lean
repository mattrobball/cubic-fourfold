module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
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
then the base change of `h` along `Spec 𝒪_{W,y} ⟶ W` has a section. -/
@[blueprint "birational_alg_space.codimension_one_open.isomorphism_over_dvr_point.valuative_section"]
theorem birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_valuative_section
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (h : W' ⟶ W) [IsProper h]
    (hgen : h.base (genericPoint W') = genericPoint W)
    (hbir : IsIso (h.stalkMap (genericPoint W')))
    (y : W) [IsDiscreteValuationRing (W.presheaf.stalk y)] :
    ∃ s : Spec (W.presheaf.stalk y) ⟶ pullback h (W.fromSpecStalk y),
      s ≫ pullback.snd h (W.fromSpecStalk y) = 𝟙 _ := by
  let hS := pullback.snd h (W.fromSpecStalk y)
  have hex : ValuativeCriterion.Existence hS := by
    have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) hS := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact this.1
  let e : Inseparable (h.base (genericPoint W')) (genericPoint W) := Inseparable.of_eq hgen
  let ψ : W'.functionField ⟶ W.functionField :=
    inv (h.stalkMap (genericPoint W')) ≫ (W.presheaf.stalkCongr e).hom
  let j : Spec W.functionField ⟶ W' := Spec.map ψ ≫ W'.fromSpecStalk (genericPoint W')
  have hj : j ≫ h = Spec.map (CommRingCat.ofHom
      (algebraMap (W.presheaf.stalk y) W.functionField)) ≫ W.fromSpecStalk y := by
    have h1 : j ≫ h = W.fromSpecStalk (genericPoint W) := by
      simp only [j, ψ, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, TopCat.Presheaf.stalkCongr_hom]
      exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
    rw [h1]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec W).specializes trivial)).symm
  let i₁ : Spec W.functionField ⟶ pullback h (W.fromSpecStalk y) :=
    pullback.lift j _ hj
  let S : ValuativeCommSq hS :=
    @ValuativeCommSq.mk _ _ hS (W.presheaf.stalk y) (W.presheaf.stalk y).commRing
      inferInstance inferInstance W.functionField _ _ inferInstance i₁ (𝟙 _)
      ⟨by rw [Category.comp_id]; exact pullback.lift_snd _ _ _⟩
  obtain ⟨⟨l⟩⟩ := hex S
  exact ⟨l.l, l.fac_right⟩

end HodgeAtoms.Stack
