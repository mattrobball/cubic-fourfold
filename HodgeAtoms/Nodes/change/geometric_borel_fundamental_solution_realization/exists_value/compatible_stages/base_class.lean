module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.correspondence_class
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.betti_chow_class
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_iso
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fundamental_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme
open TauCeti.AlgebraicGeometry.Chow (cycleClass cyclesPullback)
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The homology class of the fundamental cycle of a smooth projective variety is its fundamental class. -/
theorem projectiveCycleClass_closedSubschemeCycle_id (Z : Over S)
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
    [IsProjective Z.hom] [LocallyOfFiniteType (Z.left ↘ S)] [ConnectedSpace Z.left]
    (n : ℕ) [SmoothOfRelativeDimension n Z.hom] :
    projectiveCycleClass Z (n : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass (Chow.closedSubschemeCycle (𝟙 Z.left) (n : ℤ))) =
      rationalFundamentalClass n Z := by
  classical
  have hξ := genericPoint_mem_pointsOfDimension_of_smooth (Z := Z) n
  have hdim : topologicalKrullDim Z.left = (n : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Z.hom) (d := n)
  rw [Chow.closedSubschemeCycle_eq_single_genericPoint (𝟙 Z.left) n hdim]
  exact (integralCycleClass_apply (Y := Z) n _).symm.trans (integralCycleClass_genericPoint (Z := Z) n hξ)

/-- The homology class of the cycle of a smooth closed subvariety `i : Z ⟶ X` is the image of the
fundamental class of `Z`. -/
theorem projectiveCycleClass_closedSubschemeCycle_of_smoothSubvariety (Z X : Over S)
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
    [IsProjective Z.hom] [LocallyOfFiniteType (Z.left ↘ S)] [ConnectedSpace Z.left]
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
    [IsProjective X.hom] [LocallyOfFiniteType (X.left ↘ S)]
    (n : ℕ) [SmoothOfRelativeDimension n Z.hom] (i : Z ⟶ X) [IsClosedImmersion i.left] :
    projectiveCycleClass X (n : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass (Chow.closedSubschemeCycle i.left (n : ℤ))) =
      homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap i)) (rationalFundamentalClass n Z) := by
  rw [← projectiveCycleClass_closedSubschemeCycle_id Z n]
  refine Eq.trans ?_ (projectiveCycleClass_proper_pushforward Z X i n _)
  congr 1
  rw [TensorProduct.map_tmul]
  congr 1
  have h1 := Chow.closedSubschemeCycle_comp (𝟙 Z.left) i.left (n : ℤ)
  simp only [Category.id_comp] at h1
  change _ = Chow.ChowGroup.map ℂ i.left (cycleClass _)
  rw [Chow.ChowGroup.map_cycleClass, TauCeti.AlgebraicGeometry.Chow.cyclesMap_eq_cyclesPushforward, h1]

/-- The class of a cycle does not depend on how its dimension is written. -/
theorem cast_tmul_cycleClass {X : Scheme.{0}} [IsLocallyNoetherian X] {a b : ℤ} (h : a = b)
    (z : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X a)
    (z' : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X b)
    (hz : (z : AlgebraicCycle X ℤ) = z') :
    (h ▸ ((1 : ℚ) ⊗ₜ[ℤ] cycleClass z) : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X b) =
      (1 : ℚ) ⊗ₜ[ℤ] cycleClass z' := by
  subst h
  rw [Subtype.ext hz]

/-- The cycle of a closed subscheme does not depend on how the dimension is written. -/
theorem coe_closedSubschemeCycle_congr {X Z : Scheme.{0}} [IsLocallyNoetherian X] (j : Z ⟶ X)
    [IsClosedImmersion j] {a b : ℤ} (h : a = b) :
    (Chow.closedSubschemeCycle j a : AlgebraicCycle X ℤ) = Chow.closedSubschemeCycle j b := by
  subst h
  rfl

/-- Base class: for a smooth projective `p' : P' ⟶ B'` and the restriction `f : P ⟶ P'` over a smooth
closed subvariety `i : B ⟶ B'`, one class `w` on `B'` is Poincaré dual to `B`, and its pullback to `P'`
is Poincaré dual to `P`. -/
theorem exists_dualClass_of_isPullback (B B' P P' : Over S)
    [AlgebraicGeometry.IsIntegral B.left] [IsLocallyNoetherian B.left] [IsProjective B.hom]
    [LocallyOfFiniteType (B.left ↘ S)] [ConnectedSpace B.left]
    [AlgebraicGeometry.IsIntegral B'.left] [IsLocallyNoetherian B'.left] [IsProjective B'.hom]
    [LocallyOfFiniteType (B'.left ↘ S)] [ConnectedSpace B'.left]
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom]
    [LocallyOfFiniteType (P.left ↘ S)] [ConnectedSpace P.left]
    [AlgebraicGeometry.IsIntegral P'.left] [IsLocallyNoetherian P'.left] [IsProjective P'.hom]
    [LocallyOfFiniteType (P'.left ↘ S)] [ConnectedSpace P'.left]
    (b b' e m m' d : ℕ) [SmoothOfRelativeDimension b B.hom] [SmoothOfRelativeDimension b' B'.hom]
    [SmoothOfRelativeDimension m P.hom] [SmoothOfRelativeDimension m' P'.hom]
    (i : B ⟶ B') [IsClosedImmersion i.left] (f : P ⟶ P') (p : P ⟶ B) (p' : P' ⟶ B')
    (sq : IsPullback f p p' i) [SmoothOfRelativeDimension e p'.left]
    (hm : b + e = m) (_hm' : b' + e = m') (hb : 2 * d + 2 * b = 2 * b') (hd : 2 * d + 2 * m = 2 * m') :
    ∃ w : (TopCat.of (ComplexPoint B')).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d),
      ((TopCat.of (ComplexPoint B')).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * d) (2 * b) (2 * b') hb w).hom (rationalFundamentalClass b' B') =
          homologyMap ℚ (2 * b) (TopCat.ofHom (Point.continuousMap i)) (rationalFundamentalClass b B) ∧
      ((TopCat.of (ComplexPoint P')).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * d) (2 * m) (2 * m') hd
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap p')) (2 * d)).hom w)).hom
            (rationalFundamentalClass m' P') =
          homologyMap ℚ (2 * m) (TopCat.ofHom (Point.continuousMap f)) (rationalFundamentalClass m P) := by
  have hp : Smooth p'.left := SmoothOfRelativeDimension.smooth e _
  have hsB' : Smooth B'.hom := SmoothOfRelativeDimension.smooth b' _
  have hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension e p'.left :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).1
      inferInstance).2
  have hsm0 : SmoothOfRelativeDimension 0 (𝟙 P' : P' ⟶ P').left :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 P'.left))
  have hpure0 : TauCeti.AlgebraicGeometry.PureRelativeDimension 0 (𝟙 P' : P' ⟶ P').left :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).1
      inferInstance).2
  have hflat0 : Flat (𝟙 P' : P' ⟶ P').left := inferInstanceAs (Flat (𝟙 P'.left))
  have hover0 : (𝟙 P' : P' ⟶ P').left.IsOver S := ⟨Over.w (𝟙 P')⟩
  have hover : p'.left.IsOver S := ⟨Over.w p'⟩
  have sqL : IsPullback f.left p.left p'.left i.left := sq.map (Over.forget S)
  have hf : IsClosedImmersion f.left := MorphismProperty.of_isPullback sqL.flip inferInstance
  let Bs : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨B', ⟨hsB', stacksIsProjective_of_isProjective B'.hom⟩⟩
  obtain ⟨w, -, hw⟩ := BettiWeil.exists_cycleClass_eq_and_cap_eq Bs b' d b hb
    (cycleClass (Chow.closedSubschemeCycle i.left (b : ℤ)))
  have hw' := hw.trans (projectiveCycleClass_closedSubschemeCycle_of_smoothSubvariety B B' b i)
  refine ⟨w, hw', ?_⟩
  have hk : (b : ℤ) + e = m + (0 : ℕ) := by push_cast; omega
  have hheight : ∀ z : B.left, ∃ r : ℕ, Order.height z = r ∧ (r : ℤ) ≤ b := by
    intro z
    have h1 : (Order.height z : WithBot ℕ∞) ≤ (b : WithBot ℕ∞) :=
      (Order.height_le_krullDim z).trans
        (SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := B.hom) (d := b)).le
    have h2 : Order.height z ≤ (b : ℕ∞) := by exact_mod_cast h1
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top b) h2)
    exact ⟨r, hr.symm, by rw [← hr] at h2; exact_mod_cast h2⟩
  have hK := cap_pullback_eq_projectiveCycleClass_of_flatPullback_eq P' B' P' m' b' 0 e (𝟙 P') p'
    (𝟙 P') (Category.comp_id _) d m b hd hb hk
    ((1 : ℚ) ⊗ₜ[ℤ] cycleClass (Chow.closedSubschemeCycle f.left (m : ℤ)))
    ((1 : ℚ) ⊗ₜ[ℤ] cycleClass (Chow.closedSubschemeCycle i.left (b : ℤ))) ?_ w hw
  · rw [Category.id_comp] at hK
    exact hK.trans (projectiveCycleClass_closedSubschemeCycle_of_smoothSubvariety P P' m f)
  · rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change hk ▸ ((1 : ℚ) ⊗ₜ[ℤ] Chow.ChowGroup.flatPullback ℂ p'.left e (cycleClass _)) =
      (1 : ℚ) ⊗ₜ[ℤ] Chow.ChowGroup.flatPullback ℂ (𝟙 P'.left) 0 (cycleClass _)
    rw [Chow.ChowGroup.flatPullback_cycleClass, Chow.ChowGroup.flatPullback_cycleClass]
    apply cast_tmul_cycleClass
    rw [Chow.cyclesFlatPullback_closedSubschemeCycle ℂ p'.left e i.left hheight,
      TauCeti.AlgebraicGeometry.Chow.coe_cyclesPullback_id,
      Chow.closedSubschemeCycle_eq_of_iso (Limits.pullback.fst p'.left i.left) f.left
        sqL.isoPullback.symm (by simp) _]
    exact coe_closedSubschemeCycle_congr f.left (by omega)

end HodgeAtoms
