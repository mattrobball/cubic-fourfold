module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation.source
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.class_zero_expansion
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.pullback_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_value

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The source Fourier image of the dressed series of the unit at exponent zero: in nonnegative loop
degree it is the unit at the trivial monomial, and in loop degree `-1` it is the base Kirwan image
of `λ^n b_i` at the monomial `(i, n)` and zero at every monomial of degree at least two. -/
@[blueprint "master_fourier_images_source_class_zero"]
theorem masterFourierImages_source_class_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i =
      (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let κ : H →ₗ[ℂ] OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
      DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i q, q ≠ degree i → (b i) q = 0) →
      ∀ (f : effectiveNumericalCurveClasses (W[X.over,I]).hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
          LocalizedBorelLoopCohomology F ℂ)
        (bx : N₁[X.over] × (Fin 3 → ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
          OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : N₁[X.over] × (Fin 3 → ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ → OrdinaryCohomologyRing
          (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
        (cz : Fin (r - 1) → (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ),
        MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz →
        (∀ m, ∀ z : ℤ, 0 ≤ z → bx 0 m z = if m = 0 ∧ z = 0 then 1 else 0) ∧
        (∀ c : Fin N ×ₗ ℕ, bx 0 (Finsupp.single c 1) (-1) =
          κ (((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1)) ∧
        ∀ m, m ≠ 0 → (∀ c, m ≠ Finsupp.single c 1) → bx 0 m (-1) = 0 := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  dsimp only
  intro b one degree hb1 hdeg f bx bt cz hf hImg
  obtain ⟨hA, hB, hC⟩ := masterFourierDressedSeries_class_zero_expansion X I g N b one degree hb1
    hdeg f hf
  obtain ⟨e, heC, heX⟩ := borelTrivialActionPolynomial (ComplexPoint X.over) (fun _ _ => rfl)
  have hev := masterBorelKirwanEvaluation_source X I r hr codimension g h bX bZ hUnitX hUnitZ e heX
    heC
  have hinf := masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp)
  have hval : ∀ m, ∃ w : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
      RegularFixedDivisorKirwanValue (ComplexPoint X.over) 0 (localizedBorelPullback (R := ℂ)
        (Point.continuousMap g.infinityComponent) hinf (f 0 m)) w ∧
        ∀ n : ℤ, bx 0 m n = w.coeff n := by
    intro m
    obtain ⟨w, hw, hbx⟩ :=
      masterFourierImages_source_zero_value X I r hr codimension g f bx bt cz hImg m
    refine ⟨w, ?_, hbx⟩
    have hfst := congrArg Prod.fst (masterBorelRestrictionHom_apply X.over I g (f 0 m))
    dsimp only at hfst
    rw [hfst] at hw
    exact hw
  have hcoef : ∀ m (a : ℤ → BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f 0 m) a → ∀ z : ℤ, bx 0 m z =
        (e.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap g.infinityComponent) hinf (a z))).coeff 0 := by
    intro m a ha z
    obtain ⟨w, hw, hbx⟩ := hval m
    rw [hbx]
    exact regularFixedDivisorKirwanValue_coeff_of_pullback_expansion (ComplexPoint X.over) e heX heC
      _ hinf (f 0 m) w a hw ha z
  refine ⟨fun m z hz => ?_, fun c => ?_, fun m hm hns => ?_⟩
  · obtain ⟨a, ha, h0, -⟩ := hA m
    rw [hcoef m a ha z, h0 z hz]
    split_ifs
    · rw [map_one, map_one, Polynomial.coeff_one, ite_eq_left rfl]
    · rw [map_zero (borelCohomologyRingPullback (R := ℂ) _ hinf), map_zero e.symm,
        Polynomial.coeff_zero]
  · obtain ⟨a, ha, -, h1⟩ := hA (Finsupp.single c 1)
    rw [hcoef _ a ha (-1), h1 c rfl]
    have hfst := congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g
      (((Polynomial.X : Polynomial ℂ) ^ (ofLex c).2) • b (ofLex c).1))
    dsimp only at hfst
    rw [← hfst]
    exact hev _
  · obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hm
    have hle : Finsupp.single c 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hc)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single c 1 :=
      ⟨m - Finsupp.single c 1, (tsub_add_cancel_of_le hle).symm⟩
    have hm' : m' ≠ 0 := by
      rintro rfl
      exact hns c (zero_add _)
    by_cases hcz : fourierLeftBulkCoefficient
        (fun c : Fin N ×ₗ ℕ => 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) c m' = 0
    · rw [hcoef _ _ (hB c m' hcz) (-1), map_zero (borelCohomologyRingPullback (R := ℂ) _ hinf),
        map_zero e.symm, Polynomial.coeff_zero]
    · obtain ⟨a, ha, ha0⟩ := hC c m' hm'
      obtain ⟨w, hw, hbx⟩ := hval (m' + Finsupp.single c 1)
      rw [hbx]
      exact regularFixedDivisorKirwanValue_coeff_neg_one_eq_zero (ComplexPoint X.over) e heX heC _
        hinf _ w a _ hcz hw ha ha0

end HodgeAtoms
