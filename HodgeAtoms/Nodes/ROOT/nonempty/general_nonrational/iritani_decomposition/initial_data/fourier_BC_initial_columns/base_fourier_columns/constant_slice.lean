module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api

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

/-- The slice at curve class zero and trivial bulk monomial of the Fourier input given by a
constant class is that class. -/
@[blueprint "master_fourier_constant_input_slice"]
theorem masterFourierHomogeneousInput_constant_slice
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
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
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let J := Fin N ×ₗ ℕ
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    ∀ (w : ℤ) (c : H)
      (R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW),
      MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree w
        (fun (δ : D) (m : J →₀ ℕ) => if δ = 0 ∧ m = 0 then
          Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr c) else 0) R →
      (localizedRationalGiventalToSeries X.over I r hr codimension g ampleW (R 0)).coeff (coord 0) =
        borelLoopToRational F (Polynomial.C c) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H D J lat coord w c R hR
  have hDressed := masterFourierHomogeneousInput_dressed X I r hr codimension g ampleW N
    frame.basis frame.degree w _ R hR
  have hExp := (masterFourierDressedSeries_def X I g N frame.basis frame.degree _ _ hDressed).2
  have hval : (fun i : ℤ => (if (0 : D) = 0 ∧ (0 : J →₀ ℕ) = 0 then
        Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr c) else 0).sum
          fun term c => if (term.2 : ℤ) = i then c • frame.basis term.1 else 0) =
      fun i : ℤ => if 0 ≤ i then (Polynomial.C c : BorelLoopCohomologyRing F ℂ).coeff i.toNat
        else 0 := by
    funext i
    simp only [and_self, ↓reduceIte]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by split_ifs <;> simp [add_smul])]
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.cast_zero, ↓reduceIte, le_refl, Int.toNat_zero, Polynomial.coeff_C_zero]
      exact frame.basis.linearCombination_repr c
    · have hl : (frame.basis.repr c).sum (fun a c' => if ((0 : ℕ) : ℤ) = i then
          c' • frame.basis a else 0) = 0 := by
        rw [Finsupp.sum]
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi]
      refine hl.trans ?_
      split_ifs with h0
      · rw [Polynomial.coeff_C, ite_eq_right (by omega)]
      · rfl
  rw [hval] at hExp
  rw [borelLoopToRational_apply]
  exact borelLoopExpansionAtInfinity_eq_of_same F ℂ hExp
    (borelPolynomialExpansionAtInfinity F ℂ (Polynomial.C c))

/-- If the restriction to the component at infinity of a class is ordinary, so is the restriction
of the corresponding constant loop, with the same value. -/
@[blueprint "master_borel_restriction_constant_loop_ordinary"]
theorem masterBorelRestrictionHom_constant_infinity
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ (c : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (φ : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
      (masterBorelRestriction (R := ℂ) X.over I g c).1 =
        ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) φ →
      (masterBorelRestrictionHom X.over I g
        (borelLoopToRational (ComplexPoint W[X.over,I]) (Polynomial.C c))).1 =
        embedOrdinaryToLocalized (ComplexPoint X.over) φ := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro c φ hφ
  refine (congrArg Prod.fst (masterBorelRestrictionHom_apply X.over I g _)).trans ?_
  refine (localizedBorelPullback_borelLoopToRational
    (Point.continuousMap g.infinityComponent) _ (Polynomial.C c)).trans ?_
  have hC : borelLoopPullback (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
        (iF := g.infinityComponent) (by simp)) (Polynomial.C c) =
      Polynomial.C (ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) φ) := by
    refine (borelLoopPullback_eq_borelLoopMap _ _ _).trans (Polynomial.ext fun n => ?_)
    rw [borelLoopMap_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs
    · refine Eq.trans ?_ hφ
      exact (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g c)).symm
    · exact map_zero _
  refine (congrArg (borelLoopToRational (ComplexPoint X.over)) hC).trans ?_
  refine (borelLoopToRational_C_ordinary (ComplexPoint X.over) (fun _ _ => rfl) φ).trans ?_
  exact (embedOrdinaryToLocalized_spec.1 (ComplexPoint X.over) φ).symm

end HodgeAtoms
