module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Flasque.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.resolved_point_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.pushforward_hodge_class

/-! # The Poincaré dual of the cycle class of one subvariety is a Hodge class -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

open Classical in
/-- Grading transport for the cohomological cycle class: its cast to degree
`2 * ((m : ℤ) - t).toNat` is the Poincaré dual of the homological cycle class,
cast from degree `2 * m - 2 * t`. -/
theorem cast_projectiveCohomologicalClass_ofNat
    (X : SmoothProjectiveComplexVariety) (m t : ℕ) (ht : t ≤ m)
    [SmoothOfRelativeDimension m X.over.hom] [IsLocallyNoetherian X.over.left]
    [LocallyOfFiniteType (X.over.left ↘ Spec ↧ℂ)]
    (a : TensorProduct ℤ ℚ (ChowGroup X.scheme (Int.ofNat t))) :
    Eq.mp (congrArg (fun n : ℤ => ↥(show ModuleCat ℚ from match n with
        | .ofNat d => (TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)))
        (show 2 * (m : ℤ) - 2 * (Int.ofNat t) =
            ((2 * ((m : ℤ) - (Int.ofNat t)).toNat : ℕ) : ℤ) by
          rw [Nat.cast_mul, Nat.cast_ofNat,
            Int.toNat_of_nonneg (by simp only [Int.ofNat_eq_natCast]; omega :
              (0 : ℤ) ≤ (m : ℤ) - (Int.ofNat t))]
          simp only [Int.ofNat_eq_natCast]
          omega))
        (projectiveCohomologicalClass X.over m (Int.ofNat t) a) =
      Eq.mp (congrArg (fun d : ℕ =>
          ↥((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d))
        (show 2 * m - 2 * t = 2 * ((m : ℤ) - (Int.ofNat t)).toNat by
          have hp : ((m : ℤ) - (Int.ofNat t)).toNat = m - t := by
            simp only [Int.ofNat_eq_natCast]
            omega
          rw [hp]; omega))
        (smoothProjectivePoincareDuality X.over m t ht
          (projectiveCycleClass X.over (Int.ofNat t) a)) := by
  have push : ∀ {F G : ModuleCat ℚ} (e : F = G)
      (f : TensorProduct ℤ ℚ (ChowGroup X.over.left (t : ℤ)) →ₗ[ℚ] ↥G)
      (b : TensorProduct ℤ ℚ (ChowGroup X.over.left (t : ℤ))),
      (Eq.mpr (congrArg (fun S : ModuleCat ℚ =>
          TensorProduct ℤ ℚ (ChowGroup X.over.left (t : ℤ)) →ₗ[ℚ] ↥S) e) f) b =
        Eq.mpr (congrArg (fun S : ModuleCat ℚ => ↥S) e) (f b) := by
    intro F G e f b
    cases e
    rfl
  unfold projectiveCohomologicalClass
  dsimp only
  simp only [dite_eq_left ht]
  exact (congrArg (Eq.mp _) (push
    (congrArg (fun n : ℤ => (show ModuleCat ℚ from match n with
        | .ofNat d => (TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)))
      (show 2 * (m : ℤ) - 2 * (t : ℤ) = ((2 * m - 2 * t : ℕ) : ℤ) by
        omega)) _ a)).trans (cast_cast _ _ _)

open Classical in
/-- The Poincaré dual of the cycle class of an integral subvariety of dimension `k`, read in
constant-sheaf cohomology, is a rational Hodge class. -/
theorem poincareDual_single_mem_hodgeClasses
    (X : SmoothProjectiveComplexVariety) (m : ℕ) (k : ℤ)
    [SmoothOfRelativeDimension m X.over.hom] (hk : 0 ≤ k ∧ k ≤ (m : ℤ))
    (x : X.scheme) (hdim : x ∈ pointsOfDimension X.scheme k) :
    letI : IsLocallyNoetherian X.over.left :=
      inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : LocallyOfFiniteType (X.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X.over), ParacompactSpace U :=
      openParacompactSpace X.over
    let p : ℤ := (m : ℤ) - k
    let cycleClassPD := projectiveCohomologicalClass X.over m k
    let T := TopCat.of (ComplexPoint X.over)
    let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
    let cohomologyComparison :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
        (2 * p.toNat)).mapIso (cochainComparison T)
    let degreeEq : 2 * (m : ℤ) - 2 * k = ((2 * p.toNat : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg (sub_nonneg.mpr hk.2)]
      omega
    let singularClass (a : TensorProduct ℤ ℚ (ChowGroup X.scheme k)) :
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p.toNat) :=
      Eq.mp (congrArg (fun n : ℤ => ↥(show ModuleCat ℚ from match n with
        | .ofNat d => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
        | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) degreeEq) (cycleClassPD a)
    (rationalCohomologyLinearEquivSingularCohomology X.over (2 * p.toNat)).symm
        (cohomologyComparison.hom.hom (singularClass ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
          ⟨Function.locallyFinsuppWithin.single x 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hdim⟩))) ∈
      hodgeClasses ℚ X.over p.toNat := by
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
  letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  letI : LocallyOfFiniteType (X.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X.over), ParacompactSpace U :=
    openParacompactSpace X.over
  intro p cycleClassPD T cochainComparison cohomologyComparison degreeEq singularClass
  have ht : t ≤ m := by exact_mod_cast hk.2
  have h2p : 2 * m - 2 * t = 2 * p.toNat := by
    have : p = (m : ℤ) - t := rfl
    omega
  obtain ⟨Y, hYI, hYS, hYP, f, hf⟩ :=
    projectiveCycleClass_single_eq_resolved_pushforward X.over t x hdim
  refine mem_hodgeClasses_of_eq_poincareDual_pushforward X m t p.toNat ht h2p Y f _ ?_
  intro T' sourceSpace cZ cQ
  have hchoose : Classical.choose (betti_hc_cochain_comparison ℚ) T = bettiHcCochainIso ℚ T := by
    apply Iso.ext
    ext j φ
    exact (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 T j φ
  have hinv : ∀ z, (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
      (2 * p.toNat)).mapIso (bettiHcCochainIso ℚ T).symm).hom.hom)
        (cohomologyComparison.hom.hom z) = z := by
    intro z
    change (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
      (2 * p.toNat)).mapIso (bettiHcCochainIso ℚ T).symm).hom.hom)
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
          (2 * p.toNat)).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) T)).hom.hom z) = z
    rw [hchoose]
    exact ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
      (2 * p.toNat)).mapIso (bettiHcCochainIso ℚ T)).toLinearEquiv.symm_apply_apply z
  rw [LinearEquiv.apply_symm_apply]
  refine (hinv _).trans ((cast_projectiveCohomologicalClass_ofNat X m t ht _).trans ?_)
  exact congrArg (fun z => Eq.mp (congrArg (fun n : ℕ => ↥((TopCat.of
    (ComplexPoint X.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)) h2p)
      (smoothProjectivePoincareDuality X.over m t ht z)) hf

end HodgeAtoms
