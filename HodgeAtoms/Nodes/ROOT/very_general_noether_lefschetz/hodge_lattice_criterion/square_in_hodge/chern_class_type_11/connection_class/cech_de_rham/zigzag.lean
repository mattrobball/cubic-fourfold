module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.FiberPartition
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
public import Std.Sat.CNF.Basic

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The total-complex coboundary of the local primitives and overlap potentials:
with `D = δ + (-1)^p d`, `D(ψ, -f) = (Ω, 0, -2πi z)`. -/
@[blueprint "cech_de_rham_zigzag"]
theorem cechDeRham_zigzag {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (ψ : κ → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1)
    (_hψ : ∀ j, ∀ y ∈ U j,
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (ψ j x)) y)
    (_hd : ∀ j, ∀ y ∈ U j, TauCeti.mextDeriv (ψ j) y = Ω.1.1 y)
    (f : κ → κ → Y → ℂ)
    (_hf : ∀ j k, ∀ y ∈ U j ⊓ U k, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y)
    (_hdf : ∀ j k, ∀ y ∈ U j ⊓ U k,
      ψ j y - ψ k y =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (f j k)) y) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
        ∀ (y : Y) (hy : y ∈ W),
          let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
            (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
          let m : ℤ := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
          f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
            (2 * Real.pi * Complex.I) * (m : ℂ)) →
      (∀ j, ∀ y ∈ U j, TauCeti.mextDeriv (ψ j) y = Ω.1.1 y) ∧
      (∀ j k, ∀ y ∈ U j ⊓ U k,
        ψ k y - ψ j y +
          TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (f j k)) y = 0) ∧
      (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
        ∀ (y : Y) (hy : y ∈ W),
          let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
            (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
          let m : ℤ := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
          0 - (f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y) =
            -(2 * Real.pi * Complex.I) * (m : ℂ)) := by
  intro X F z hz
  refine ⟨_hd, ?_, ?_⟩
  · intro j k y hy
    have h := _hdf j k y hy
    rw [← h]
    abel
  · intro s W y hy
    have h := hz s y hy
    linear_combination -h

end HodgeAtoms
