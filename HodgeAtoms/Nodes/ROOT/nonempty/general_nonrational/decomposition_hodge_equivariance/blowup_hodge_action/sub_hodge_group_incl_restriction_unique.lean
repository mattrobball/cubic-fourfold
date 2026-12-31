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
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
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

/-- Uniqueness step of `sub_hodge_group_surjection_incl`: the pointwise restriction formula
determines a map `Hod H₂ → Hod H₁`. -/
@[blueprint "sub_hodge_group_incl_restriction_unique"]
theorem sub_hodge_group_incl_restriction_unique :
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
        ∀ φ₁ : G2 ⟶ G1,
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
                    (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ₁ ≫
                      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                        (Subobject.arrow (Offline.hodgeGroup H1 D1).1)))
              (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                  LinearMap.range (i.baseChange A) ∧
                g2.toLinearMap.comp (i.baseChange A) =
                  (i.baseChange A).comp g1.toLinearMap) →
          ∀ φ₂ : G2 ⟶ G1,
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
                      (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ₂ ≫
                        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                          (Subobject.arrow (Offline.hodgeGroup H1 D1).1)))
                (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                    LinearMap.range (i.baseChange A) ∧
                  g2.toLinearMap.comp (i.baseChange A) =
                    (i.baseChange A).comp g1.toLinearMap) →
            φ₁ = φ₂ := by
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hinj hpiece n1 n2 b1 b2 W _stab G2 G1 φ₁ hφ₁ φ₂ hφ₂
  have hbase_inj (A : Type) [CommRing A] [Algebra ℚ A] :
      Function.Injective (i.baseChange A) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      (Module.Flat.lTensor_preserves_injective_linearMap (M := A) i hinj)
  ext
  apply AlgebraicGeometry.Scheme.hom_ext_of_forall_spec
  intro A a
  let f : ℚ →+* A := (Spec.preimage (a ≫ G2.toMon.X.hom)).hom
  letI : Algebra ℚ A := f.toAlgebra
  let p : (Spec A).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2 :=
    Over.homMk a (by
      apply (Spec.homEquiv (R := CommRingCat.of ℚ) (S := A)).injective
      apply CommRingCat.hom_ext
      change (Spec.preimage (a ≫ G2.toMon.X.hom)).hom =
        (Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)))).hom
      rw [Spec.preimage_map]
      change f = algebraMap ℚ A
      exact (RingHom.algebraMap_toAlgebra f).symm)
  let q₁ := p ≫ φ₁.hom.hom ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom
  let q₂ := p ≫ φ₂.hom.hom ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom
  letI : Group ((Spec A).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℚ n1).X) := CategoryTheory.Hom.group
  let g₂ := (Algebra.TensorProduct.basis A b1).toGL.symm
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A)) q₁)
  let g₃ := (Algebra.TensorProduct.basis A b1).toGL.symm
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A)) q₂)
  let g₂big := (Algebra.TensorProduct.basis A b2).toGL.symm
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := A))
      (p ≫ (Subobject.arrow (Offline.hodgeGroup H2 D2).1).hom.hom))
  let e := TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := A)
  have hcomp₁ : g₂big.toLinearMap.comp (i.baseChange A) =
      (i.baseChange A).comp g₂.toLinearMap := by
    exact (hφ₁ A p).2
  have hcomp₂ : g₂big.toLinearMap.comp (i.baseChange A) =
      (i.baseChange A).comp g₃.toLinearMap := by
    exact (hφ₂ A p).2
  have hcomp : (i.baseChange A).comp g₂.toLinearMap =
      (i.baseChange A).comp g₃.toLinearMap := hcomp₁.symm.trans hcomp₂
  have hg : g₂.toLinearMap = g₃.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply hbase_inj A
    exact congrArg (fun L : (A ⊗[ℚ] H1) →ₗ[A] (A ⊗[ℚ] H2) => L x) hcomp
  have hge : g₂ = g₃ := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun L : (A ⊗[ℚ] H1) →ₗ[A] (A ⊗[ℚ] H1) => L x) hg
  have hpoint :
      e q₁ = e q₂ := by
    simpa [e, g₂, g₃] using congrArg ((Algebra.TensorProduct.basis A b1).toGL) hge
  have hq : q₁ = q₂ := by
    calc
      q₁ = e.toEquiv.symm (e.toEquiv q₁) := (e.toEquiv.left_inv q₁).symm
      _ = e.toEquiv.symm (e.toEquiv q₂) := congrArg e.toEquiv.symm hpoint
      _ = q₂ := e.toEquiv.left_inv q₂
  haveI : Mono ((Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom.left) := by
    infer_instance
  haveI : Mono ((Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom) :=
    Over.mono_of_mono_left ((Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom)
  have hcancel : p ≫ φ₁.hom.hom = p ≫ φ₂.hom.hom := by
    apply (cancel_mono ((Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom)).mp
    calc
      (p ≫ φ₁.hom.hom) ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom =
          p ≫ φ₁.hom.hom ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom :=
        Category.assoc _ _ _
      _ = p ≫ φ₂.hom.hom ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom := by
        simpa [q₁, q₂] using hq
      _ = (p ≫ φ₂.hom.hom) ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1).hom.hom :=
        (Category.assoc _ _ _).symm
  have hleft := congrArg Over.Hom.left hcancel
  change Over.Hom.left p ≫ Over.Hom.left φ₁.hom.hom =
    Over.Hom.left p ≫ Over.Hom.left φ₂.hom.hom at hleft
  have hp_left : Over.Hom.left p = a := by
    dsimp only [p]
    exact CategoryTheory.Over.homMk_left
      (X := Spec (CommRingCat.of ℚ))
      (U := (Spec A).asOver (Spec (CommRingCat.of ℚ)))
      (V := (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj G2) a _
  rw [hp_left] at hleft
  exact hleft

end HodgeAtoms

end
