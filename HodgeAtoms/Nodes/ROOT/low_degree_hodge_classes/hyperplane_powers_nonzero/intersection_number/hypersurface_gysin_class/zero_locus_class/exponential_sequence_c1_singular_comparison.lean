module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.holomorphic_smooth_exponential_boundary_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Homology.CochainComplexMinus
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds

@[expose] public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The image of the holomorphic exponential-sequence class `δ_exp([L])` under the canonical
constant-sheaf comparison `H²(M, ℤ_M) ≃+ H²_sing(M; ℤ)` is minus the Tau Ceti Euler class of the underlying
real plane bundle with its complex orientation. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison"]
theorem exponentialSequenceC1SingularComparison
    (d : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [CompactSpace M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [∀ x, FiniteDimensional ℝ (L x)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    (hline : ∀ x, Module.finrank ℂ (L x) = 1) :
    let euler := TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      ℂ L (finrank ℝ ℂ)
    ∀ (o : OrientedRealVectorBundle M ℂ L (Fin (finrank ℝ ℂ)))
      (ho : ∀ (x : M) (e : L x ≃ₗ[ℂ] ℂ),
        Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ) (o.toVectorBundleOrientation x) =
          Complex.basisOneI.orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm))
      (u : (thomPair ℂ L).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu : HodgeAtoms.IsOrientedThomClass o u),
      integralFirstChernClass d M L =
        -cast (by rw [Complex.finrank_real_complex])
          ((cochainModelComparison ℤ (TopCat.of M) (finrank ℝ ℂ)).inv (euler.hom u)) := by
  intro euler o ho u hu
  let e : (Fin d → ℂ) ≃L[ℝ] (Fin (2 * d) → ℝ) :=
    (TauCeti.complexToRealPi (Fin d)).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * d) => ℝ)
        (finSumFinEquiv.trans (finCongr (two_mul d).symm)))
  letI : ChartedSpace (Fin (2 * d) → ℝ) (Fin d → ℂ) :=
    e.toHomeomorph.pullbackChartedSpace
  letI : ChartedSpace (Fin (2 * d) → ℝ) M :=
    ChartedSpace.comp (Fin (2 * d) → ℝ) (Fin d → ℂ) M
  letI : IsManifold 𝓘(ℝ, Fin (2 * d) → ℝ) ∞ M := by
    have hG : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℝ, Fin (2 * d) → ℝ)) := by
      refine ⟨fun {c₁ c₂} hc₁ hc₂ => ?_⟩
      rcases hc₁ with ⟨φ₁, hφ₁, ψ₁, hψ₁, rfl⟩
      rcases hc₂ with ⟨φ₂, hφ₂, ψ₂, hψ₂, rfl⟩
      rcases hψ₁ with ⟨r₁, hr₁, rfl⟩
      rcases hψ₂ with ⟨r₂, hr₂, rfl⟩
      change r₁ ∈ {OpenPartialHomeomorph.refl _} at hr₁
      change r₂ ∈ {OpenPartialHomeomorph.refl _} at hr₂
      rw [Set.mem_singleton_iff] at hr₁ hr₂
      subst hr₁; subst hr₂
      have hcomp : φ₁.symm.trans φ₂ ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) :=
        HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) hφ₁ hφ₂
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp ⊢
      obtain ⟨h1, h2⟩ := hcomp
      simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, Set.inter_univ, Set.preimage_id_eq, Function.comp_id,
        Function.id_comp] at h1 h2 ⊢
      have h1' : ContDiffOn ℝ ∞ (φ₁.symm.trans φ₂) (φ₁.symm.trans φ₂).source :=
        (h1.restrict_scalars ℝ).of_le le_top
      have h2' : ContDiffOn ℝ ∞ (φ₂.symm.trans φ₁) (φ₂.symm.trans φ₁).source :=
        (h2.restrict_scalars ℝ).of_le le_top
      constructor
      · have hsub :
            Set.MapsTo e.symm
              ((φ₁.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _))).symm.trans
                (φ₂.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _)))).source
              (φ₁.symm.trans φ₂).source := by
          intro y hy
          simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
            OpenPartialHomeomorph.trans_apply] using hy
        have hcd : ContDiffOn ℝ ∞ (fun y => e ((φ₁.symm.trans φ₂) (e.symm y)))
            ((φ₁.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _))).symm.trans
              (φ₂.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _)))).source :=
          (e.contDiff.comp_contDiffOn (h1'.comp e.symm.contDiff.contDiffOn hsub))
        exact hcd.congr fun y _ => rfl
      · have hsub :
            Set.MapsTo e.symm
              ((φ₂.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _))).symm.trans
                (φ₁.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _)))).source
              (φ₂.symm.trans φ₁).source := by
          intro y hy
          simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
            OpenPartialHomeomorph.trans_apply] using hy
        have hcd : ContDiffOn ℝ ∞ (fun y => e ((φ₂.symm.trans φ₁) (e.symm y)))
            ((φ₂.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _))).symm.trans
              (φ₁.trans (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _)))).source :=
          (e.contDiff.comp_contDiffOn (h2'.comp e.symm.contDiff.contDiffOn hsub))
        exact hcd.congr fun y _ => rfl
    exact IsManifold.mk' _ _ _
  letI : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L
  letI : ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, Fin (2 * d) → ℝ) :=
    { contMDiffOn_coordChangeL := fun φ φ' _ _ => by
        have hC : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
            (fun b : M => (φ.coordChangeL ℂ φ' b : ℂ →L[ℂ] ℂ)) (φ.baseSet ∩ φ'.baseSet) :=
          ContMDiffVectorBundle.contMDiffOn_coordChangeL (n := ω) (IB := 𝓘(ℂ, Fin d → ℂ)) φ φ'
        intro x hx
        rw [contMDiffWithinAt_iff]
        refine ⟨(VectorBundle.continuousOn_coordChange' (R := ℝ) φ φ' x hx), ?_⟩
        have hchart : chartAt (Fin (2 * d) → ℝ) x =
            (chartAt (Fin d → ℂ) x).trans
              (e.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl _)) := rfl
        have hCx := (contMDiffWithinAt_iff.mp (hC x hx)).2
        have hRx : ContDiffWithinAt ℝ ∞
            ((fun b : M => (φ.coordChangeL ℂ φ' b : ℂ →L[ℂ] ℂ)) ∘ (chartAt (Fin d → ℂ) x).symm)
            ((chartAt (Fin d → ℂ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet))
            (chartAt (Fin d → ℂ) x x) := by
          simpa [extChartAt, OpenPartialHomeomorph.extend] using
            (hCx.restrict_scalars ℝ).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
        have hsub :
            Set.MapsTo e.symm
              ((chartAt (Fin (2 * d) → ℝ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet))
              ((chartAt (Fin d → ℂ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet)) := by
          intro y hy
          rw [hchart] at hy
          exact hy
        have hcomp : ContDiffWithinAt ℝ ∞
            (fun y => ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ
              (((fun b : M => (φ.coordChangeL ℂ φ' b : ℂ →L[ℂ] ℂ)) ∘
                (chartAt (Fin d → ℂ) x).symm) (e.symm y)))
            ((chartAt (Fin (2 * d) → ℝ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet))
            (chartAt (Fin (2 * d) → ℝ) x x) := by
          have he := (e.symm.contDiff (n := ∞)).contDiffWithinAt
            (s := (chartAt (Fin (2 * d) → ℝ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet))
            (x := chartAt (Fin (2 * d) → ℝ) x x)
          have h1 : ContDiffWithinAt ℝ ∞
              (((fun b : M => (φ.coordChangeL ℂ φ' b : ℂ →L[ℂ] ℂ)) ∘
                (chartAt (Fin d → ℂ) x).symm) ∘ e.symm)
              ((chartAt (Fin (2 * d) → ℝ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet))
              (chartAt (Fin (2 * d) → ℝ) x x) := by
            have hRx' : ContDiffWithinAt ℝ ∞
                ((fun b : M => (φ.coordChangeL ℂ φ' b : ℂ →L[ℂ] ℂ)) ∘ (chartAt (Fin d → ℂ) x).symm)
                ((chartAt (Fin d → ℂ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet))
                (e.symm (chartAt (Fin (2 * d) → ℝ) x x)) := by
              rw [hchart]
              simpa using hRx
            exact hRx'.comp _ he hsub
          exact (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).contDiff.comp_contDiffWithinAt h1
        have hEq : Set.EqOn
            ((fun b : M => (φ.coordChangeL ℝ φ' b : ℂ →L[ℝ] ℂ)) ∘
              (chartAt (Fin (2 * d) → ℝ) x).symm)
            (fun y => ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ
              (((fun b : M => (φ.coordChangeL ℂ φ' b : ℂ →L[ℂ] ℂ)) ∘
                (chartAt (Fin d → ℂ) x).symm) (e.symm y)))
            ((chartAt (Fin (2 * d) → ℝ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet)) := by
          intro y hy
          ext v
          have hsymm : (chartAt (Fin (2 * d) → ℝ) x).symm y =
              (chartAt (Fin d → ℂ) x).symm (e.symm y) := by
            rw [hchart]
            rfl
          have hy' : (chartAt (Fin d → ℂ) x).symm (e.symm y) ∈ φ.baseSet ∩ φ'.baseSet := by
            simpa [hsymm] using hy
          change (φ.coordChangeL ℝ φ' ((chartAt (Fin (2 * d) → ℝ) x).symm y) : ℂ →L[ℝ] ℂ) v =
            (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ
              (φ.coordChangeL ℂ φ' ((chartAt (Fin d → ℂ) x).symm (e.symm y)))) v
          rw [hsymm]
          simp [Trivialization.coordChangeL_apply φ φ' hy']
        have hxmem : chartAt (Fin (2 * d) → ℝ) x x ∈
            (chartAt (Fin (2 * d) → ℝ) x).symm ⁻¹' (φ.baseSet ∩ φ'.baseSet) := by
          simpa [OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] using hx
        simpa [extChartAt, OpenPartialHomeomorph.extend] using
          hcomp.congr hEq (hEq hxmem) }
  let smoothData := smoothExponentialSequenceAndTransitionClass (2 * d) M L hline
  let cmp := (AddEquiv.ofBijective
    (singularToConstantSheafCohomology d M 2)
    (singularToConstantSheafCohomology_bijective d M 2)).symm
  let integerSheafComparison :=
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat).map
      (AddCommGrpCat.ofHom (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)
  have hnat := HodgeAtoms.holomorphic_smooth_exponential_boundary_naturality d M L hline
  have hsmooth := HodgeAtoms.smoothExponentialBoundaryIsEulerClass
    d d (2 * d) (2 * d) M L hline o ho u hu
  calc
    integralFirstChernClass d M L =
        cmp (Sheaf.H.map integerSheafComparison 2 (exponentialChernClass d M L)) := by
      rfl
    _ = cmp ((smoothExponentialSequenceAndTransitionClass (2 * d) M L hline).1.2.1
        (smoothExponentialSequenceAndTransitionClass (2 * d) M L hline).1.2.2) := by
      rw [hnat]
    _ = -cast (by rw [Complex.finrank_real_complex])
        ((cochainModelComparison ℤ (TopCat.of M) (finrank ℝ ℂ)).inv (euler.hom u)) := by
      exact hsmooth

end HodgeAtoms
