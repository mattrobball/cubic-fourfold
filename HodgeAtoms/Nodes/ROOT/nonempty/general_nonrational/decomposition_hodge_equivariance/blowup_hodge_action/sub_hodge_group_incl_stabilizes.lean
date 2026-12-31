module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.diagonal_center_block.hodge_group_containment.minimality_containment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.circle_preserves_hodge_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.point_preserves_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.hopf_quotient_circle_containment
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension
import Mathlib.Algebra.DirectSum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.Finsupp.Interval
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Algebra AlgebraicTopology.Singular WithConv
open TauCeti.GeneralLinear
open scoped CategoryTheory MonObj
open HodgeAtoms.TwistInvariance
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

attribute [local instance] MvPolynomial.gradedAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- Stabilizer step of `sub_hodge_group_surjection_incl`: the circle action on `H_2`
preserves `im(i)`, so by minimality `Hod H₂ ≤ Stab(im i)`. -/
@[blueprint "sub_hodge_group_incl_stabilizes"]
theorem sub_hodge_group_incl_stabilizes :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (i : H1 →ₗ[ℚ] H2),
        Function.Injective i →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) ≤ D2.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let W := LinearMap.range i
        letI : TauCeti.Comodule ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2)
            (Fin n2 → ℚ) :=
          TauCeti.GeneralLinear.standardComodule ℚ n2
        let stab : TauCeti.ClosedSubgroupScheme
            (TauCeti.GeneralLinear.groupScheme ℚ n2) :=
          TauCeti.ClosedSubgroupScheme.mk
            (TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2
              ((W.map b2.equivFun.toLinearMap).stabilizerHopfIdeal
                (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2)))
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
    (Offline.hodgeGroup H2 D2).1 ≤ stab.1 := by
  classical
  intro H1 H2 instH1 instH2 modH1 modH2 fdH1 fdH2 D1 D2 i hinj hpiece
    _n1 n2 _b1 b2 W instHodge _G2 _G1
  letI : TauCeti.Comodule ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2)
      (Fin n2 → ℚ) := TauCeti.GeneralLinear.standardComodule ℚ n2
  let J := (W.map b2.equivFun.toLinearMap).stabilizerHopfIdeal
    (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n2)
  have hW : W.baseChange ℂ = (i.baseChange ℂ).range := by
    rw [show W = (⊤ : Submodule ℚ H1).map i from (Submodule.map_top i).symm,
      Submodule.baseChange_map, Submodule.baseChange_top, Submodule.map_top]
  have hsup : (⨆ pq : ℤ × ℤ, W.baseChange ℂ ⊓ D2.piece pq) = W.baseChange ℂ := by
    apply le_antisymm
    · exact iSup_le fun pq => inf_le_left
    · have hdecomp : (i.baseChange ℂ).range =
          ⨆ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) := by
        calc
          (i.baseChange ℂ).range = (⊤ : Submodule ℂ (ℂ ⊗[ℚ] H1)).map
              (i.baseChange ℂ) := (Submodule.map_top (i.baseChange ℂ)).symm
          _ = (⨆ pq : ℤ × ℤ, D1.piece pq).map (i.baseChange ℂ) := by
            rw [D1.isInternal.submodule_iSup_eq_top]
          _ = ⨆ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) := by
            rw [Submodule.map_iSup]
      calc
        W.baseChange ℂ = (i.baseChange ℂ).range := hW
        _ = ⨆ pq : ℤ × ℤ, (D1.piece pq).map (i.baseChange ℂ) := hdecomp
        _ ≤ ⨆ pq : ℤ × ℤ, W.baseChange ℂ ⊓ D2.piece pq := by
          refine iSup_le fun pq => le_iSup_of_le pq (le_inf ?_ (hpiece pq))
          calc
            (D1.piece pq).map (i.baseChange ℂ) ≤ (⊤ : Submodule ℂ (ℂ ⊗[ℚ] H1)).map
                (i.baseChange ℂ) := Submodule.map_mono le_top
            _ = (i.baseChange ℂ).range := Submodule.map_top (i.baseChange ℂ)
            _ = W.baseChange ℂ := hW.symm
  have hCircle (z : Circle) : J.toIdeal ≤ RingHom.ker
      ((TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n2 ℝ).symm
        (Offline.circleActionRealSchemePoint H2 n2 b2 D2 z)).ofConv := by
    have hMatrix {K : Type} [Field K] [Algebra ℚ K]
        (q : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (TauCeti.GeneralLinear.groupScheme ℚ n2).X) :
        TauCeti.GeneralLinear.pointToGeneralLinear n2
          ((TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n2 K).symm q) =
            TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) n2 K q := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rw [TauCeti.GeneralLinear.pointToGeneralLinear_apply,
        ← TauCeti.GeneralLinear.schemePointsMulEquiv_apply]
    let q := Offline.circleActionRealSchemePoint H2 n2 b2 D2 z
    let g := (TauCeti.GeneralLinear.groupSchemePointMulEquiv (R := ℚ) n2 ℝ).symm q
    apply (Submodule.stabilizerHopfIdeal_le_ker_iff (W.map b2.equivFun.toLinearMap) g).mpr
    apply (Offline.pointPreservesIff W b2 ℝ g _ (hMatrix q)).mpr
    change (W.baseChange ℝ).map
      (((Algebra.TensorProduct.basis ℝ b2).toGL.symm
        (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) n2 ℝ q))).toLinearMap =
      W.baseChange ℝ
    simp only [q, Offline.circleActionRealSchemePoint, MulEquiv.apply_symm_apply,
      MulEquiv.symm_apply_apply]
    exact Offline.circlePreservesHodgeSubspaceReal W D2 z hsup
  have hContain : Offline.circleImageContained H2 n2 b2 D2 instHodge := by
    change Offline.circleImageContained H2 n2 b2 D2
      (TauCeti.ClosedSubgroupScheme.mk
        (TauCeti.GeneralLinear.hopfIdealInclusion ℚ n2 J))
    exact Offline.circleImageContainedHopfQuotient n2 b2 D2 J hCircle
  exact Offline.minimality_containment H2 D2 instHodge hContain

end HodgeAtoms

end
