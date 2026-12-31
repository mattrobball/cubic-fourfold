module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.projective_space_cohomology
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The exceptional divisor has finite local product charts over the center, with the
cohomology dimensions of a projective-space fiber. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.local_products"]
theorem exceptional_power_basis_hyperplane_comparison_local_products
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let πOver : YD ⟶ YZ := masterExceptionalProj YX I
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    ∃ (F : TopCat.{0}) (m : ℕ) (U : Fin m → Set TZ),
      ConnectedSpace F ∧
      (∀ d, Module.Finite ℚ (Cohomology ℚ F d)) ∧
      (∀ d, Module.finrank ℚ (Cohomology ℚ F d) =
        if ∃ a : Fin r, d = 2 * a.val then 1 else 0) ∧
      (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = Set.univ ∧
      ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F),
        ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val := by
  classical
  intro YX YZ YD πOver TZ TD πTop
  let F : TopCat := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
  have hConnected : ConnectedSpace F := by infer_instance
  have hFinite : ∀ d, Module.Finite ℚ (Cohomology ℚ F d) := by
    exact (exceptional_power_basis_hyperplane_comparison_projective_space_cohomology r hr).2.1
  have hDimension : ∀ d, Module.finrank ℚ (Cohomology ℚ F d) =
      if ∃ a : Fin r, d = 2 * a.val then 1 else 0 := by
    exact (exceptional_power_basis_hyperplane_comparison_projective_space_cohomology r hr).2.2
  have hCharts : ∃ (m : ℕ) (U : Fin m → Set TZ),
      (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = Set.univ ∧
      ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F),
        ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val :=
    exceptional_power_basis_hyperplane_comparison_analytic_charts
      fX n r I hr hrn hcodim hT2D hSCD
  obtain ⟨m, U, hOpen, hCover, hTrivial⟩ := hCharts
  exact ⟨F, m, U, hConnected, hFinite, hDimension, hOpen, hCover, hTrivial⟩

end HodgeAtoms
