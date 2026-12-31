module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.rescale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.target_completion_degree_even

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] blowupCoefficientRings blowupTargetCompletion actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

/-- The actual inverse substitution gives admissible points on all three targets.
The remaining correlator clause is the string and divisor equations. -/
theorem finiteSliceStringDivisor_of_normalized_inverse
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    : finiteSliceStringDivisorEquations X (masterCenterNormalData X I r hr codimension).1 r hr →
      iritaniFiniteSliceStringDivisorStatement X I r hr codimension g h bX bZ hUnitX hUnitZ N := by
  intro heqs
  unfold iritaniFiniteSliceStringDivisorStatement
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F A H J bulk NX Λ lat D s stride IX IZ K Xt cn columnDegree parity
  refine ⟨?_, heqs⟩
  intro b one degree hb1 hbdeg P hP bXt hbXt ω τIndex dτ hδ energy VSeries mirror generator
    V _ _ hright uX uZ hx hz g₀ D₀ basisX basisZ basisT cX cZ hcX hcZ
  obtain ⟨_, hX, hZ⟩ := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h
    bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  obtain ⟨_, V₀, _, huniq, _, _, _, hsub⟩ :=
    finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  have hV : V = V₀ := huniq V hright
  subst V₀
  let w : K → ℤ := Sum.elim (fun i => (i.1 : ℤ))
    (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hw : ∀ j, w j = (columnDegree j : ℤ) := by
    rintro (i | ⟨q, l, i⟩)
    · rfl
    · change (q : ℤ) + 2 * (l.val : ℤ) + 2 = ((2 * l.val + q + 2 : ℕ) : ℤ)
      push_cast
      ring
  have hind := equivariantCurveLattice_independent X I r hr codimension g₀ g
  have hD : D₀ = D :=
    (blowupTargetCompletion_monoid ℂ X.over I r hr codimension
      (standardProjectiveLineScalingAction S) g₀ ω dτ).trans hind.2.1
  let β' (β : D₀) : D := ⟨β.val, hD.le β.property⟩
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr codimension
    (standardProjectiveLineScalingAction S) g₀ ω dτ
  have hdeg (β : D₀) : tc.2.1 β = lat.1.2.2.2 (β' β).val :=
    (blowupTargetCompletion_deg_apply ℂ X.over I r hr codimension
      (standardProjectiveLineScalingAction S) g₀ ω dτ β).trans
        (DFunLike.congr_fun hind.2.2.2.2 β.val)
  have hev (β : D₀) : Even (tc.2.1 β) :=
    blowupTargetCompletion_degQ_even ℂ X.over I r hr codimension
      (standardProjectiveLineScalingAction S) g₀ ω dτ β
  refine hasAdmissibleSeries_of_slice_degrees X cn.1 I cn.2.1 r hr codimension g₀ ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ dτ τIndex stride basisT basisX basisZ cX cZ
    columnDegree (fun i => i.1) (fun i => i.1) hδ ?_ ?_ ?_ ?_ ?_
  · intro i q hq
    have hi : q ≠ Sum.elim (fun j : IX => j.1)
        (fun j : Σ q, Fin (r - 1) × ιZ q => 2 * j.2.1.val + j.1 + 2) i := by
      rcases i with j | ⟨q', l, j⟩ <;> exact hq
    dsimp only [basisT]
    rw [DFinsupp.mapRange_apply, hbXt i,
      finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ hUnitX hUnitZ i q hi,
      map_zero]
  · intro i q hq
    exact DirectSum.of_eq_of_ne _ _ _ hq
  · intro i q hq
    exact DirectSum.of_eq_of_ne _ _ _ hq
  · intro i β n k _ hn
    rw [hcX i β (β' β) rfl n k] at hn
    refine sliceDegree_rescale columnDegree w hw n i.1 (tc.2.1 β) _ stride k (hev β)
      (du_mul_stride r hr) ?_
    rw [hdeg β]
    by_contra hne
    exact hn (hsub _ _ _ (hX i) (hx i) (β' β) n k hne)
  · intro j i β n k _ hn
    rw [hcZ j i β (β' β) rfl n k] at hn
    refine sliceDegree_rescale columnDegree w hw n i.1 (tc.2.1 β) _ stride k (hev β)
      (du_mul_stride r hr) ?_
    rw [hdeg β]
    by_contra hne
    exact hn (hsub _ _ _ (hZ j i) (hz j i) (β' β) n k hne)

end HodgeAtoms
