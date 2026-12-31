module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.compatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.Chow.DivisorClass

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical

namespace HodgeAtoms

/-- A morphism over `ℂ` between projective complex varieties is proper. -/
theorem isProper_left_of_isProjective {Z Y : Over (Spec (CommRingCat.of ℂ))} (g : Z ⟶ Y)
    [IsProjective Z.hom] [IsProjective Y.hom] : IsProper g.left := by
  have : IsProper (g.left ≫ Y.hom) := by rw [Over.w g]; infer_instance
  exact IsProper.of_comp g.left Y.hom

variable (Z : Over (Spec (CommRingCat.of ℂ)))
  [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
  [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))]

omit [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
  [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))] in
private theorem isProjective_id_left : IsProjective (𝟙 Z.left) := by
  have hf : IsProjective (Limits.pullback.fst Z.hom (𝟙 (Spec (.of ℂ)))) :=
    (HodgeAtoms.isProjective_pullback_fst Z.hom (𝟙 (Spec (.of ℂ)))).2
      HodgeAtoms.complexSpecIdentity_isProjective
  have h := HodgeAtoms.isProjective_comp_iso
    (asIso (Limits.pullback.fst Z.hom (𝟙 (Spec (.of ℂ))))).symm hf
  simpa using h

omit [IsLocallyNoetherian Z.left] [IsProjective Z.hom] in
/-- The generic point of a smooth projective variety of dimension `n` is a point of dimension
`n`. -/
theorem genericPoint_mem_pointsOfDimension_of_smooth (n : ℕ) [SmoothOfRelativeDimension n Z.hom] :
    genericPoint Z.left ∈ pointsOfDimension Z.left (n : ℤ) := by
  have hOrder : Order.krullDim Z.left = (n : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Z.hom) (d := n)
  have hDim : topologicalKrullDim Z.left = (n : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  exact (mem_pointsOfDimension_iff_eq_genericPoint ℂ hDim).mpr rfl

/-- The cycle class of the whole of a smooth projective variety is its rational fundamental
class. -/
theorem integralCycleClass_genericPoint (n : ℕ) [SmoothOfRelativeDimension n Z.hom]
    (hξ : genericPoint Z.left ∈ pointsOfDimension Z.left (n : ℤ)) :
    integralCycleClass Z n
        (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩) =
      rationalFundamentalClass n Z := by
  have hOrder : Order.krullDim Z.left = (n : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Z.hom) (d := n)
  have hDim : topologicalKrullDim Z.left = (n : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  let α : cyclesOfDimension Z.left (n : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩
  have hpush : cyclesPushforward ((𝟙 Z : Z ⟶ Z).left) α = α := by
    apply Subtype.ext
    exact (coe_cyclesPushforward (i := 𝟙 Z.left) α).trans (AlgebraicCycle.map_id _ _)
  have hProj : IsProjective ((𝟙 Z : Z ⟶ Z).left) := isProjective_id_left Z
  have hBir : Scheme.BirationalOver ((𝟙 Z : Z ⟶ Z).left) (𝟙 Z.left) :=
    Scheme.BirationalOver.refl _
  have hformula := (Classical.choose_spec
    HodgeAtoms.rationalEquivalenceAndProperPushforward Z Z n (𝟙 Z) 1 (cycleClass α)).2
    Z Z n (𝟙 Z) hDim α rfl Z (𝟙 Z) hBir
  rw [hpush, HodgeAtoms.resolvedCycleCandidate_single Z n Z (𝟙 Z) inferInstance inferInstance
    hDim Z (𝟙 Z) hProj hBir] at hformula
  have hmap : TopCat.ofHom (Point.continuousMap (𝟙 Z ≫ 𝟙 Z)) = 𝟙 (TopCat.of (ComplexPoint Z)) := by
    rw [Category.comp_id]
    exact complexAnalytification.map_id Z
  rw [hmap, homologyMap_id ℚ (TopCat.of (ComplexPoint Z)) (2 * n), LinearMap.id_apply] at hformula
  rw [integralCycleClass_apply, HodgeAtoms.projectiveCycleClass_ofNat]
  exact hformula

variable {Z} {Y : Over (Spec (CommRingCat.of ℂ))}
  [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
  [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]

omit [AlgebraicGeometry.IsIntegral Z.left] [IsProjective Z.hom]
  [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] in
/-- Pushing forward a point with trivial residue extension gives the image point. -/
theorem chowMap_point (g : Z ⟶ Y) [IsProper g.left] {n : ℤ} {z : Z.left} {y : Y.left}
    (hz : z ∈ pointsOfDimension Z.left n) (hy : y ∈ pointsOfDimension Y.left n)
    (h1 : g.left z = y) (h2 : g.left.residueDegree z = 1) :
    HodgeAtoms.Chow.ChowGroup.map ℂ g.left
        (cycleClass ⟨Function.locallyFinsuppWithin.single z (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hz⟩) =
      cycleClass ⟨Function.locallyFinsuppWithin.single y (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hy⟩ := by
  subst h1
  rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  refine (cyclesMap_single ℂ g.left _).trans ?_
  rw [h2, Nat.cast_one, mul_one]

/-- The cycle class of a subvariety is the image of the fundamental class of a resolution. -/
theorem integralCycleClass_point (g : Z ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n Z.hom]
    {y : Y.left} (hy : y ∈ pointsOfDimension Y.left (n : ℤ))
    (h1 : g.left (genericPoint Z.left) = y)
    (h2 : g.left.residueDegree (genericPoint Z.left) = 1) :
    integralCycleClass Y n
        (cycleClass ⟨Function.locallyFinsuppWithin.single y (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hy⟩) =
      homologyMap ℚ (2 * n) (complexAnalytification.map g) (rationalFundamentalClass n Z) := by
  have : IsProper g.left := isProper_left_of_isProjective g
  have hξ := genericPoint_mem_pointsOfDimension_of_smooth Z n
  rw [← chowMap_point g hξ hy h1 h2, integralCycleClass_map, integralCycleClass_genericPoint Z n hξ]

end HodgeAtoms
