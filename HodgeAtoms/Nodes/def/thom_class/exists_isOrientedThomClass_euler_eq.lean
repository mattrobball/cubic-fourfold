module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import HodgeAtoms.Nodes.def.thom_class.oriented_local_generator.api
import HodgeAtoms.Nodes.def.thom_class.oriented_local_generator_public.orientedLocalGenerator.api
import HodgeAtoms.Nodes.def.thom_class.exists_isOrientedThomClass_euler_eq_fibre
public import SymplecticGeometry.Topology.VectorBundle.Thom.ChangeOfCoefficients
import TauCeti.CategoryTheory.Linear.Int
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_pair_comparison

public section

open CategoryTheory Bundle Module TauCeti

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

local notation "Zm" => (ModuleCat.of ℤ ℤ)
local notation "Um" => (ModuleCat.of ℤ (ULift ℤ))

/-- The library's integral comparison sends the positive-rank model class to the
generator selected by the same orientation in any Euclidean chart. -/
private theorem uliftIntegralCohomologyEquiv_localCohomologyClass
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ω : Orientation ℝ F (Fin (n + 1))) (h : finrank ℝ F = n + 1)
    (c : F ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).uliftIntegralCohomologyEquiv
        (n + 1) (ω.localCohomologyClass h) =
      orientedLocalGenerator F (n + 1) ω c :=
  (uliftIntegralCohomologyEquiv_eq_pairULiftIso _ (n + 1) (ω.localCohomologyClass h)).trans
    (orientedLocalGenerator_eq_pairULiftIso_localCohomologyClass ω h c).symm

/-- For an oriented real vector bundle of positive rank `n + 1`, the integral Thom class of the
underlying Tau Ceti orientation, carried from `ULift ℤ` to `ℤ` coefficients, is an oriented
Thom class, and its integral Euler value equals the absolute `ULift` comparison of the Euler
class of the orientation in degree `n + 1`. -/
theorem exists_isOrientedThomClass_euler_eq {B : Type} [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {n : ℕ} (h : finrank ℝ F = n + 1)
    (p : TauCeti.VectorBundleOrientation F E (Fin (n + 1)))
    (o : OrientedRealVectorBundle B F E (Fin (finrank ℝ F)))
    (ho : o.toVectorBundleOrientation = p.reindex (finCongr h.symm)) :
    ∃ u : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (finrank ℝ F),
      IsOrientedThomClass o u ∧
        (h ▸ TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) F E (finrank ℝ F) u :
          (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1)) =
          (TopCat.of B).integralCohomologyEquiv (n + 1)
            (((TopCat.of B).uliftIntegralCohomologyIso (n + 1)).hom (p.eulerClass h)) := by
  let U := p.thomClass h
  let v := (thomPair F E).uliftIntegralCohomologyEquiv (n + 1) U
  let u : (thomPair F E).singularCohomology Zm ℤ Zm (finrank ℝ F) := h.symm ▸ v
  refine ⟨u, exists_isOrientedThomClass_euler_eq_fibre h.symm p o ho v ?_, ?_⟩
  · intro e _ b hb chart
    let ω := e.mapOrientation (Fin (n + 1)) hb (p b)
    let f := (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
    refine (TopPair.uliftIntegralCohomologyEquiv_naturality (fiberThomPairMap F E b)
      (n + 1) U).symm.trans ?_
    refine (congrArg (TopPair.uliftIntegralCohomologyEquiv _ (n + 1))
      (p.singularCohomologyMap_fiberThomPairMap_thomClass h e hb)).trans ?_
    refine (TopPair.uliftIntegralCohomologyEquiv_naturality f (n + 1)
      (ω.localCohomologyClass h)).trans ?_
    exact congrArg (TopPair.singularCohomologyMap (R := Zm) (k := ℤ) (M := Zm) f (n + 1))
      (uliftIntegralCohomologyEquiv_localCohomologyClass ω h chart)
  · have transport (k : ℕ) (q : finrank ℝ F = k)
        (x : (thomPair F E).singularCohomology Zm ℤ Zm k) :
        (q ▸ TauCeti.eulerClass Zm ℤ Zm F E (finrank ℝ F) (q.symm ▸ x) :
          (TopCat.of B).singularCohomology Zm ℤ Zm k) =
          TauCeti.eulerClass Zm ℤ Zm F E k x := by
      subst k
      rfl
    refine (transport _ h v).trans ((TauCeti.eulerClass_uliftIntegralCohomologyEquiv
      (n + 1) U).trans ?_)
    exact congrArg (fun x => (TopCat.of B).integralCohomologyEquiv (n + 1)
      (((TopCat.of B).uliftIntegralCohomologyIso (n + 1)).hom x))
      (TauCeti.VectorBundleOrientation.eulerClass_def p h).symm

end HodgeAtoms
