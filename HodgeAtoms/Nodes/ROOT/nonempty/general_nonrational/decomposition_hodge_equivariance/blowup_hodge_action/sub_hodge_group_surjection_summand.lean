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
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension
import Mathlib.Algebra.DirectSum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.sub_hodge_group_surjection_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.Finsupp.Interval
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
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Algebra AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

attribute [local instance] MvPolynomial.gradedAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- Direct summand case of `sub_hodge_group_surjection`. -/
@[blueprint "sub_hodge_group_surjection_summand"]
theorem sub_hodge_group_surjection_summand :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2)
        (incl : H1 →ₗ[ℚ] H2) (proj : H2 →ₗ[ℚ] H1),
        proj.comp incl = LinearMap.id →
        Function.Injective incl →
        Function.Surjective proj →
        (∀ pq : ℤ × ℤ, (D1.piece pq).map (incl.baseChange ℂ) ≤ D2.piece pq) →
        (∀ pq : ℤ × ℤ, (D2.piece pq).map (proj.baseChange ℂ) ≤ D1.piece pq) →
        let n1 := Module.finrank ℚ H1
        let n2 := Module.finrank ℚ H2
        let b1 := Module.finBasis ℚ H1
        let b2 := Module.finBasis ℚ H2
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        ∃! φ : G2 ⟶ G1,
          AlgebraicGeometry.Surjective φ.hom.hom.left ∧
          (∀ (A : Type) [CommRing A] [Algebra ℚ A]
              (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2),
              let g2 :=
                (Algebra.TensorProduct.basis A b2).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
                    (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                      (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
              let g1 :=
                (Algebra.TensorProduct.basis A b1).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A))
                    (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ ≫
                      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                        (Subobject.arrow (Offline.hodgeGroup H1 D1).1)))
              (LinearMap.range (incl.baseChange A)).map g2.toLinearMap =
                  LinearMap.range (incl.baseChange A) ∧
                g2.toLinearMap.comp (incl.baseChange A) =
                  (incl.baseChange A).comp g1.toLinearMap ∧
                g1.toLinearMap =
                  (proj.baseChange A).comp (g2.toLinearMap.comp (incl.baseChange A))) ∧
          (∀ Q : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n1),
            (∃ ψ : G2 ⟶ Subobject.underlying.obj Q.1,
                ψ ≫ Q.1.arrow = φ ≫ (Offline.hodgeGroup H1 D1).1.arrow) →
              (Offline.hodgeGroup H1 D1).1 ≤ Q.1) := by
  intro H1 H2 instH1 instH2 modH1 modH2 fdH1 fdH2 D1 D2 incl proj hsplit hinj hsurj hincl hproj
  have hbase := sub_hodge_group_surjection_incl H1 H2 D1 D2 incl hinj hincl
  rcases hbase with ⟨_, ⟨φ, hφ, hφuniq⟩⟩
  refine ⟨φ, ?_, ?_⟩
  · rcases hφ with ⟨hφsurj, hφpoint, hφclosure⟩
    refine ⟨hφsurj, ?_, hφclosure⟩
    intro A instA algA p
    let n1 := Module.finrank ℚ H1
    let n2 := Module.finrank ℚ H2
    let b1 := Module.finBasis ℚ H1
    let b2 := Module.finBasis ℚ H2
    let g2 :=
      (Algebra.TensorProduct.basis A b2).toGL.symm
        ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
          (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
    let g1 :=
      (Algebra.TensorProduct.basis A b1).toGL.symm
        ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A))
          (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ ≫
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
              (Subobject.arrow (Offline.hodgeGroup H1 D1).1)))
    rcases hφpoint A p with ⟨hrange, hcommute⟩
    change g2.toLinearMap.comp (incl.baseChange A) =
      (incl.baseChange A).comp g1.toLinearMap at hcommute
    refine ⟨hrange, hcommute, ?_⟩
    change g1.toLinearMap =
      (proj.baseChange A).comp (g2.toLinearMap.comp (incl.baseChange A))
    have hsplitA :
        (proj.baseChange A).comp (incl.baseChange A) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hsplit, LinearMap.baseChange_id]
    calc
      g1.toLinearMap = (proj.baseChange A).comp
          ((incl.baseChange A).comp g1.toLinearMap) := by
            rw [← LinearMap.comp_assoc, hsplitA]
            simp
      _ = (proj.baseChange A).comp
          (g2.toLinearMap.comp (incl.baseChange A)) := by rw [← hcommute]
  · intro ψ hψ
    apply hφuniq ψ
    refine ⟨hψ.1, ?_, hψ.2.2⟩
    intro A instA algA p
    rcases hψ.2.1 A p with ⟨hrange, hcommute, _⟩
    exact ⟨hrange, hcommute⟩

end HodgeAtoms

end
