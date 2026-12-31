module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cycle.FundamentalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_membership_from_smooth_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.DirectSum.Finite
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Flasque.Basic

/-! # The Poincaré dual of a push-forward of a fundamental class has Hodge type `(p,p)` -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped DirectSum Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Let `f : Y ⟶ V` be a morphism from a smooth projective variety of dimension `k` to one of
dimension `d`, and `2 d - 2 k = 2 p`. A class of degree `2 p` that is the Poincaré dual of the
push-forward of the fundamental class of `Y` is a rational Hodge class. -/
theorem mem_hodgeClasses_of_eq_poincareDual_pushforward
    (V : SmoothProjectiveComplexVariety) (d k p : ℕ) [SmoothOfRelativeDimension d V.over.hom]
    (hk : k ≤ d) (h2p : 2 * d - 2 * k = 2 * p)
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom] (f : Y ⟶ V.over)
    (a : H^(2 * p)(V.over; ℚ))
    (ha :
      letI : ∀ U : TopologicalSpace.Opens (ComplexPoint V.over), ParacompactSpace U :=
        fun U => openParacompactSpace V.over U
      let T : TopCat.{0} := TopCat.of (ComplexPoint V.over)
      let sourceSpace : TopCat.{0} := TopCat.of (ComplexPoint Y)
      let cZ : AlgebraicTopology.Singular.Homology ℤ sourceSpace (2 * k) :=
        Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class k Y).2.2.2)
      let cQ : AlgebraicTopology.Singular.Homology ℚ sourceSpace (2 * k) :=
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 sourceSpace (2 * k) cZ
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * p)).mapIso
          (bettiHcCochainIso ℚ T).symm).hom.hom
          (rationalCohomologyLinearEquivSingularCohomology V.over (2 * p) a) =
        Eq.mp (congrArg (fun n : ℕ => ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) n)) h2p)
          (smoothProjectivePoincareDuality V.over d k hk
            (AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
              (TopCat.ofHom (Point.continuousMap f)) cQ))) :
    a ∈ hodgeClasses ℚ V.over p := by
  have hpd : p ≤ d := by omega
  obtain rfl : d = TopologicalSpace.dim V.over.left :=
    (SmoothOfRelativeDimension.dim_eq (f := V.over.hom) d).symm
  obtain rfl : k = TopologicalSpace.dim V.over.left - p := by omega
  let d : ℕ := TopologicalSpace.dim V.over.left
  let k : ℕ := d - p
  let : ∀ U : TopologicalSpace.Opens (ComplexPoint V.over), ParacompactSpace U :=
    fun U => openParacompactSpace V.over U
  apply hodge_membership_from_smooth_component V p a
  apply hodge_type_of_pairing_orthogonality V d p hpd
  intro r s hrs hne y hy
  have hgt : k < r ∨ k < s := by omega
  have hpull : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (r + s)).map
        (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y = 0 :=
    holomorphic_pullback_type_vanishing Y V.over k d f r s hgt y hy
  have hpull' :
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * k)).map
          (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom (hrs ▸ y) = 0 := by
    have hcast : ∀ (n : ℕ) (hn : n = 2 * k)
        (y₀ : (TopCat.of (ComplexPoint V.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n).map
            (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y₀ = 0 →
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (2 * k)).map
            (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom (hn ▸ y₀) = 0 := by
      rintro _ rfl y₀ h; exact h
    exact hcast (r + s) hrs y hpull
  have hcast_pair : ∀ {Q C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
      (B : LinearMap.BilinMap ℂ (DirectSum ℕ C) ℂ) (F : ∀ n, Q n → C n)
      {a₀ m n k₂ : ℕ} (hm : a₀ = m) (hn : n = k₂) (aQ : Q m) (a : Q a₀) (y₀ : C n),
      aQ = Eq.mp (congrArg Q hm) a →
      B (DirectSum.lof ℂ ℕ C a₀ (F a₀ a)) (DirectSum.lof ℂ ℕ C k₂ (hn ▸ y₀)) = 0 →
      B (DirectSum.lof ℂ ℕ C m (F m aQ)) (DirectSum.lof ℂ ℕ C n y₀) = 0 := by
    rintro _ _ _ _ B F a₀ _ _ _ rfl rfl _ a y₀ rfl h; exact h
  let toC : ∀ n : ℕ,
      (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
    fun n a =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint V.over))).1).hom.hom
          ((@complexCoefficients.{0} (ComplexPoint V.over) inferInstance n).1.1
            ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.hom.hom a))
  refine hcast_pair _ toC h2p hrs _ _ y ha ?_
  refine (poincare_dual_pushforward_pairing V.over Y d k (Nat.sub_le d p) f (hrs ▸ y)).trans ?_
  dsimp only
  have hz0 :
      HodgeAtoms.complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * k)
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (2 * k)).map
            (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom (hrs ▸ y)) = 0 := by
    rw [hpull']
    exact (HodgeAtoms.complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * k)).map_zero
  exact (congrArg (integration k Y)
    ((congrArg (DirectSum.lof ℂ ℕ
        (fun n => AlgebraicTopology.Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y)) n)
        (2 * k)) hz0).trans
      (LinearMap.map_zero _))).trans (LinearMap.map_zero _)

end HodgeAtoms
