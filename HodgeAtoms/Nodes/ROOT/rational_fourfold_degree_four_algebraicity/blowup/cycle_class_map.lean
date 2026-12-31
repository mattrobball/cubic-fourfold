module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- The homological rational cycle class commutes with proper pushforward on Chow groups in every
dimension `k`. -/
theorem projectiveCycleClass_map
    (X Z : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [IsProjective X.hom] [IsProjective Z.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))]
    (p : X ⟶ Z) [IsProper p.left] (k : ℕ)
    (a : TensorProduct ℤ ℚ (ChowGroup X.left (k : ℤ))) :
    projectiveCycleClass Z (k : ℤ)
        (TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap a) =
      homologyMap ℚ (2 * k) (complexAnalytification.map p) (projectiveCycleClass X (k : ℤ) a) := by
  rw (config := { transparency := .all })
    [projectiveCycleClass_ofNat, projectiveCycleClass_ofNat]
  let pushH : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) →ₗ[ℚ]
      Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) :=
    homologyMap ℚ (2 * k) (complexAnalytification.map p)
  change _ = pushH _
  induction a using TensorProduct.inductionOn with
  | tmul q b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      have hTensor : q ⊗ₜ[ℤ] b = q • ((1 : ℚ) ⊗ₜ[ℤ] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hTensor, (Classical.choose rationalEquivalenceAndProperPushforward X k).map_smul,
        pushH.map_smul]
      exact (Classical.choose_spec rationalEquivalenceAndProperPushforward X Z k p q b).1
  | add b c hb hc =>
      simp only [map_add, hb, hc]

end HodgeAtoms
