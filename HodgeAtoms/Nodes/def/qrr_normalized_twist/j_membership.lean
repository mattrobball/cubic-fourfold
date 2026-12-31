module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.qrrAdmissibleCompletion
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_family_compatible.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_family_finite_support
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_family_stage_mem
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Ideal.NatInt

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)

/-- The twisted correlators of numerical classes of `F`, in the argument order used for the
J-function. -/
abbrev twistedCorrelators {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (m : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (a : Fin m → CohomologyRing F)
    (k : Fin m → ℕ) : Polynomial ℂ :=
  (qrrTwistedCorrelator F W hW V m k).2 d a

/-- The twisted J-function at an admissible input is an element of degree `2` of the loop module. -/
@[blueprint "qrr_j_function_mem"]
theorem jFamily_mem (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : variableLoop F 𝒜 pos degx)
    (ht : t ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    jFamily F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1 ∈
      loopDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F) 2 := by
  have hlim : ∀ n, loopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n (t.1 (n + 1)) = t.1 n := fun n =>
    ((mem_loopDegree_iff (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
      degx pos (cohomologyPart F) 2 t.1).mp ht.2.1).1 n
  rw [mem_loopDegree_iff]
  constructor
  · intro n
    exact jFamily_compatible F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1 hlim
      (fun n => jFamily_finite_support F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t ht n) n
  · intro n
    exact jFamily_stage_mem F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t ht n

/-- The twisted J-function `J^tw_F(t)`. -/
def jFunction (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs) :
    variableLoop F 𝒜 pos degx :=
  ⟨jFamily F 𝒜 pos degx hW V (twistedCorrelators F hW V) φ deg t.1.1,
    Submodule.mem_iSup_of_mem 2 (jFamily_mem F 𝒜 h𝒜 pos hpos degx hW V φ deg hφ t.1 t.2)⟩

end HodgeAtoms.QRR
