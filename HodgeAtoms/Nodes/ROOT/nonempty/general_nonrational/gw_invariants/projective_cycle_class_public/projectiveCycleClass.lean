module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Separation.GDelta
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
@[expose] public section
open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The homological cycle class on the rational Chow group of an integral complex projective
variety. In nonnegative degrees, choose the map satisfying the resolved fundamental-class
formula and proper pushforward compatibility. In negative degrees, use the zero map into zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class"]
noncomputable def projectiveCycleClass :
    ∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
      [IsLocallyNoetherian X.left] [IsProjective X.hom]
      [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
      (k : ℤ),
      TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left k) →ₗ[ℚ]
        ↥(show ModuleCat ℚ from
          match k with
          | .ofNat n => AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
          | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)) := by
  intro X _ _ _ _ k
  match k with
  | .ofNat n => exact Classical.choose rationalEquivalenceAndProperPushforward X n
  | .negSucc _ => exact 0


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the complex-oriented rational cap map, transported from a
projective presentation to the analytic complex points of the variety. -/
noncomputable def smoothProjectivePoincareDuality
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (k : ℕ) (hk : k ≤ m) :
    Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k) ≃ₗ[ℚ]
      ↥((TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * m - 2 * k)) := by
  classical
  let P := Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := X.hom))
  let n := P.ambientDimension
  let σ := Fin (n + 1)
  letI : Algebra (ULift.{0} ℤ) ℂ :=
    ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
  letI : Finite σ := inferInstanceAs (Finite (Fin (n + 1)))
  let square := Proj.isPullback_projMap σ (ULift.{0} ℤ) ℂ
  let terminalIso := specULiftZIsTerminal.uniqueUpToIso Limits.terminalIsTerminal
  have hpb : IsPullback (Proj.projToSpec σ ℂ) (Proj.projMap σ (ULift.{0} ℤ) ℂ)
      (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
      (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule σ (ULift.{0} ℤ)))) := by
    refine IsPullback.of_iso square (Iso.refl _) (Iso.refl _) (Iso.refl _) terminalIso ?_ ?_ ?_ ?_
    · simp
    · simp
    · exact Limits.terminalIsTerminal.hom_ext _ _
    · exact Limits.terminalIsTerminal.hom_ext _ _
  let ambient := hpb.isoPullback
  let i := P.immersion ≫ ambient.inv
  letI : IsClosedImmersion P.immersion := P.isClosedImmersion
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (P.immersion ≫ ambient.inv))
  have hi : i ≫ Proj.projToSpec σ ℂ = X.hom := by
    rw [← hpb.isoPullback_hom_fst]
    simpa [i, ambient, ProjectiveSpace.toBase] using P.immersion_toBase
  letI : Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) := by
    rw [← Proj.projToSpec, hi]
    exact SmoothOfRelativeDimension.smooth m X.hom
  let C : Fin 1 → Set X.left := fun _ => Set.univ
  have hC : ∀ a, IsClopen (C a) := fun _ => isClopen_univ
  have hinj : Function.Injective C := fun _ _ _ => Subsingleton.elim _ _
  have hcomp : ∀ a, ∃ x : X.left, C a = connectedComponent x := fun _ =>
    ⟨genericPoint X.left, (PreconnectedSpace.connectedComponent_eq_univ _).symm⟩
  have hsurj : ∀ x : X.left, ∃ a, C a = connectedComponent x := fun x =>
    ⟨0, (PreconnectedSpace.connectedComponent_eq_univ x).symm⟩
  let U : (a : Fin 1) → X.left.Opens := fun a => ⟨C a, (hC a).isOpen⟩
  let eU (a : Fin 1) : (U a).toScheme ≅ X.left :=
    (X.left.isoOfEq (show U a = ⊤ from rfl)) ≪≫ X.left.topIso
  have heU (a : Fin 1) : (eU a).hom = (U a).ι := by
    simp only [eU, Iso.trans_hom, Scheme.topIso_hom, Scheme.isoOfEq_hom_ι]
  let dim (a : Fin 1) : ℕ :=
    (Nodes.component_smooth_relative_dimension n X.left i 1 C hC hinj hcomp hsurj a).choose
  have hdim : ∀ a, dim a = m := by
    intro a
    have hd := (Nodes.component_smooth_relative_dimension n X.left i 1 C hC hinj hcomp hsurj a).choose_spec.1
    have he := (Scheme.homeoOfIso (eU a)).isHomeomorph.topologicalKrullDim_eq _
    have heq : (dim a : WithBot ℕ∞) = (m : WithBot ℕ∞) := by
      rw [← hd, he, Scheme.topologicalKrullDim_eq_orderKrullDim,
        SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.hom) (d := m)]
    exact_mod_cast heq
  letI : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  have hcover :
      projectiveComplexPoints n ((U 0).ι ≫ i) = projectiveComplexPoints n i := by
    have hh := (ComponentSplitting.component_splitting n X.left i 1 C hC hinj hcomp hsurj).2.2.2.2.2.2.1
    rw [← hh]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · exact fun hx => ⟨0, hx⟩
    · rintro ⟨a, ha⟩
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact ha
  have hd := (Nodes.poincare_duality_smooth_targets n X.left i 1 C hC hinj hcomp hsurj).2
  choose hT2 hChart hCompact o analytify hDual using hd
  let PD := ((hDual.2.2.2 m hdim).2 k hk).2.choose
  let eOver : Over.mk ((U 0).ι ≫ i ≫ Proj.projToSpec σ ℂ) ≅ X :=
    Over.isoMk (eU 0) (by
      rw [heU 0, ← hi]
      rfl)
  let eSet : ↥(projectiveComplexPoints n ((U 0).ι ≫ i)) ≃ₜ
      ↥(projectiveComplexPoints n i) := Homeomorph.setCongr hcover
  let eTop : TopCat.of (ComplexPoint X) ≅ TopCat.of ↥(projectiveComplexPoints n i) :=
    (complexAnalytification.mapIso eOver).symm ≪≫
      TopCat.isoOfHomeo (Y := TopCat.of ↥(projectiveComplexPoints n ((U 0).ι ≫ i)))
        (analytify 0) ≪≫ TopCat.isoOfHomeo eSet
  let hom := ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * k)).obj
    (ModuleCat.of ℚ ℚ)).mapIso eTop
  let coh := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
    (ModuleCat.of ℚ ℚ) (2 * m - 2 * k)).mapIso eTop.op
  exact hom.toLinearEquiv.trans (PD.trans coh.toLinearEquiv)

/-- The cohomological cycle class is the Poincaré dual of the rational homological
cycle class. It is zero in negative cycle degrees and in degrees above the dimension. -/
noncomputable def projectiveCohomologicalClass
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (k : ℤ) :
    TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left k) →ₗ[ℚ]
      ↥(show ModuleCat ℚ from
        match 2 * (m : ℤ) - 2 * k with
        | .ofNat d => (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)) := by
  cases k with
  | negSucc _ => exact 0
  | ofNat t =>
    by_cases ht : t ≤ m
    · have h : (2 * (m : ℤ) - 2 * Int.ofNat t) = Int.ofNat (2 * m - 2 * t) := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [h]
      exact (smoothProjectivePoincareDuality X m t ht).toLinearMap.comp
        (projectiveCycleClass X (t : ℤ))
    · exact 0



end HodgeAtoms
