module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.GDelta.MetrizableSpace
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.projective_leray_hirsch
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.projectivization_hyperplane_power_coefficients
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.local_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
import TauCeti.Topology.FiberBundle.Trivialization
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Cohomology
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Basic
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

local notation "H[" K "," Y "," n "]" =>
  TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) Y n


/-- Restriction of the raw complex line class is nonzero wherever the
rational exponential-sequence class restricts nontrivially. -/
private theorem lineChernRestrictionNeZero (Y : Over S) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)] [CompactSpace (ComplexPoint Y)]
    (L : InvertibleSheaf Y.left) {A : TopCat.{0}} (i : A ⟶ TopCat.of (ComplexPoint Y))
    (hne : AlgebraicTopology.Singular.cohomologyMap ℚ 2 i
      (integralToRationalCohomology _ 2 (algebraicLineBundleFirstChernClass Y d L)) ≠ 0) :
    (TopCat.singularCohomologyMap i 2).hom (algebraicLineBundleComplexFirstChern Y L) ≠ 0 := by
  let Ytop := TopCat.of (ComplexPoint Y)
  let a := algebraicLineBundleFirstChernClass Y d L
  let c : H[ℚ,Ytop,2] := (integralCoefficientMap Ytop 2).hom ((cochainModelComparison ℤ Ytop 2).hom a)
  have hc : (cochainModelComparison ℚ Ytop 2).hom (integralToRationalCohomology Ytop 2 a) = c := by
    rw [integralToRationalCohomology_apply]
    exact Iso.inv_hom_id_apply (cochainModelComparison ℚ Ytop 2) c
  have hq : TopCat.singularCohomologyMap i 2 c ≠ 0 := by
    rw [← hc, ← rationalCochainModelComparison_naturality]
    intro h0
    apply hne
    apply (cochainModelComparison ℚ A 2).toLinearEquiv.injective
    exact h0.trans (map_zero (cochainModelComparison ℚ A 2).hom.hom).symm
  have he : algebraicLineBundleComplexFirstChern Y L = -rationalToComplexCohomology Ytop 2 c := by
    refine (algebraicLineBundleComplexFirstChern_eq_neg_complexification Y d L).trans ?_
    rw [rationalToComplexCohomology_apply, (rationalToComplexBettiCoefficients Ytop).2.2.1 2]
    rfl
  rw [he, map_neg, rationalToComplexCohomology_naturality, neg_ne_zero]
  have inj : Function.Injective (rationalToComplexCohomology A 2) := by
    let e (K : Type) [Field K] := (HomologicalComplex.homologyFunctor (ModuleCat.{0} K)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso K A).1
    intro x y h
    rw [rationalToComplexCohomology_apply, rationalToComplexCohomology_apply] at h
    apply (e ℚ).symm.toLinearEquiv.injective
    apply singularCoefficientChange_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective A 2
    apply (e ℂ).toLinearEquiv.injective
    exact h
  exact fun h0 => hq (inj (h0.trans (map_zero _).symm))

/-- The projective bundle relation on `D = ℙ(N_{Z/X}) → Z` has unique coefficients
`c_0 = 1, c_1, …, c_r` with `c_i ∈ H^{2i}(Z; ℂ)`. -/
@[blueprint "master_normal_grothendieck_chern"]
theorem masterNormalChernClasses_exists_unique
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    let π := ordinaryCohomologyPullback ℂ (Point.continuousMap (masterExceptionalProj X I))
    let p : OrdinaryCohomologyRing (ComplexPoint D[X,I]) ℂ :=
      DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint D[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
        (masterExceptionalHyperplaneClass X I g)
    ∃! c : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ,
      c 0 = 1 ∧
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.1),
        c i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.1) α) ∧
      ∑ i : Fin (r + 1), π (c i) * p ^ (r - i.1) = 0 := by
  classical
  intro π p
  let TD := TopCat.of (ComplexPoint D[X,I])
  let TZ := TopCat.of (ComplexPoint Z[X,I])
  let f : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap (masterExceptionalProj X I))
  let H (Y : TopCat.{0}) (n : ℕ) : Type :=
    Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  let J (d : ℕ) := {i : Fin r // 2 * i.val = d}
  let e (d : ℕ) (i : J d) : H TD d := (p ^ i.val.val) d
  have lh : Function.Bijective (TopCat.lerayHirsch (k := ℂ) f (2 * r) e) := by
    obtain ⟨n, hn⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace X.hom
    obtain ⟨l, hl⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace
      (I.subschemeι ≫ X.hom)
    have hdim : l + r = n := by
      have : JacobsonSpace I.subscheme :=
        LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
      obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints
        (Set.univ_nonempty (α := I.subscheme)) isClosed_univ.isLocallyClosed
      have hz' : IsClosed ({z} : Set I.subscheme) := hz
      have hi : IsClosed ({I.subschemeι z} : Set X.left) := by
        simpa only [Set.image_singleton] using I.subschemeι.isClosedMap _ hz'
      obtain ⟨m, hm, hmr⟩ := hcodim z
      have em : m = l := Nat.cast_injective (R := ℕ∞) (hm.trans
        (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := I.subschemeι ≫ X.hom) (d := l) z hz'))
      rw [← em]
      exact Nat.cast_injective (R := ℕ∞) (hmr.trans
        (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
          (f := X.hom) (d := n) _ hi))
    have hrn : r ≤ n := by omega
    have hd : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r := by
      rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
            (n := n) X.hom,
          TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
            (n := l) (I.subschemeι ≫ X.hom), ← Nat.cast_add, hdim]
    have : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.hom) := by
      rw [show n - r = l by omega]
      exact hl
    have : AlgebraicGeometry.IsProjective (I.blowUpπ ≫ X.hom) :=
      (blowup_projectivity (X := X) I).2
    have : IsProper D[X,I].hom :=
      inferInstanceAs (IsProper (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom))
    have ht2 : T2Space (ComplexPoint D[X,I]) := separated_analytic_points_t2 D[X,I]
    have : CompactSpace (ComplexPoint D[X,I]) := proper_analytic_points_compact D[X,I]
    have : SmoothOfRelativeDimension (n - 1) D[X,I].hom :=
      smoothOfRelativeDimension_exceptional X.hom n r I hrn
    have hsc : SecondCountableTopology (ComplexPoint D[X,I]) :=
      generalAnalyticLineBundle_finite_type_second_countable D[X,I]
    obtain ⟨m, U, ho, hc, ht⟩ := exceptional_power_basis_hyperplane_comparison_analytic_charts
      X.hom n r I hr hrn hd ht2 hsc
    refine nonzeroProjectiveLerayHirsch f r hr (masterExceptionalHyperplaneClass X I g)
      ?_ m U ho hc ht
    intro z
    rw [masterExceptionalHyperplaneClass_eq, map_neg, neg_ne_zero]
    refine lineChernRestrictionNeZero D[X,I] (n - 1) _ _ ?_
    let L := g.ordinaryCartier.toInvertibleSheaf
    let j := I.exceptionalDivisor.subschemeι
    have hline : algebraicLineBundleFirstChernClass D[X,I] (n - 1)
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback j).obj L.dual)) =
        algebraicLineBundleFirstChernClass D[X,I] (n - 1)
          ((InvertibleSheaf.pullback j).obj L) := by
      rw [algebraicLineBundleFirstChernClass_dual,
        algebraicLineBundleFirstChernClass_eq_of_iso D[X,I] (n - 1)
          (InvertibleSheaf.pullbackDualIso j L),
        algebraicLineBundleFirstChernClass_dual, neg_neg]
    rw [← hline]
    exact exceptional_power_basis_hyperplane_comparison_fiber_power_nonzero
      X.hom n r I hr hrn hd ht2 hsc z ⟨0, by omega⟩
  have hpull : ∀ x : OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ,
      π x = DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f n).hom.toAddMonoidHom) x := by
    intro x
    apply DirectSum.ext
    intro n
    change (ordinaryCohomologyPullback ℂ f.hom x) n = _
    rw [Stack.ordinaryCohomologyPullback_apply, DirectSum.map_apply]
    rfl
  obtain ⟨a, ha, hunique⟩ := chernExpansion (k := ℂ) f r (masterExceptionalHyperplaneClass X I g) lh
  let c : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ :=
    Fin.cons 1 (fun j => DirectSum.of (H TZ) (2 * j.succ.val) (a j))
  have relation (b : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ)
      (hb : b 0 = 1) :
      (∑ i, π (b i) * p ^ (r - i.val)) = 0 ↔
        ∑ j : Fin r, π (b j.succ) * p ^ (r - j.succ.val) = -(p ^ r) := by
    rw [Fin.sum_univ_succ, hb, map_one, one_mul, Fin.val_zero, Nat.sub_zero,
      add_eq_zero_iff_eq_neg']
  have hc : c 0 = 1 := Fin.cons_zero _ _
  refine ⟨c, ⟨hc, ?_, (relation c hc).2 ?_⟩, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨_, hc.trans (DirectSum.of_zero_one (H TZ)).symm⟩
    | succ j => exact ⟨a j, Fin.cons_succ _ _ _⟩
  · simp only [c, Fin.cons_succ, hpull]
    exact ha
  · rintro b ⟨hb, hdeg, hbrel⟩
    choose z hz using hdeg
    have hz' := (relation b hb).1 hbrel
    simp only [hz, hpull] at hz'
    have he := hunique (fun j => z j.succ) hz'
    funext i
    cases i using Fin.cases with
    | zero => exact hb.trans hc.symm
    | succ j =>
      rw [hz, show z j.succ = a j from congrFun he j]
      simp only [c, Fin.cons_succ]
      rfl

end HodgeAtoms
