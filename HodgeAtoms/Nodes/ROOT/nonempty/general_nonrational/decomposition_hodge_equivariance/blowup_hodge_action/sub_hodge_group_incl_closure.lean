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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.Abelian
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

/-- Closure step of `sub_hodge_group_surjection_incl`: any `Q` through which the restriction
map factors contains `Hod H₁`. -/
@[blueprint "sub_hodge_group_incl_closure"]
theorem sub_hodge_group_incl_closure :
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
        ∀ φ : G2 ⟶ G1,
          (AlgebraicGeometry.Surjective φ.hom.hom.left ∧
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
                (LinearMap.range (i.baseChange A)).map g2.toLinearMap =
                    LinearMap.range (i.baseChange A) ∧
                  g2.toLinearMap.comp (i.baseChange A) =
                    (i.baseChange A).comp g1.toLinearMap)) →
          ∀ Q : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n1),
            (∃ ψ : G2 ⟶ Subobject.underlying.obj Q.1,
                ψ ≫ Q.1.arrow =
                  φ ≫ (Offline.hodgeGroup H1 D1).1.arrow) →
              (Offline.hodgeGroup H1 D1).1 ≤ Q.1 := by
  classical
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hinj hpiece n1 n2 b1 b2 W _stab
    G2 G1 φ hφ Q hfactor
  have hweight (z : Circle) (x : ℂ ⊗[ℚ] H1) :
      (i.baseChange ℂ) (D1.complexWeightAction z x) =
        D2.complexWeightAction z ((i.baseChange ℂ) x) := by
    have hx : x ∈ ⨆ pq, D1.piece pq := by
      rw [D1.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D1.piece
      (motive := fun y =>
        (i.baseChange ℂ) (D1.complexWeightAction z y) =
          D2.complexWeightAction z ((i.baseChange ℂ) y))
      hx (fun pq y hy => ?_) (by simp)
      (fun x y hx hy => by simp [map_add, hx, hy])
    have hy' : (i.baseChange ℂ) y ∈ D2.piece pq :=
      hpiece pq ⟨y, hy, rfl⟩
    rw [D1.complexWeightAction_apply_of_mem z hy, map_smul,
      D2.complexWeightAction_apply_of_mem z hy']
  have hnat (x : ℝ ⊗[ℚ] H1) :
      (i.baseChange ℂ) (CircleAction.rationalRealFormEquiv H1 x : ℂ ⊗[ℚ] H1) =
        (CircleAction.rationalRealFormEquiv H2 ((i.baseChange ℝ) x) : ℂ ⊗[ℚ] H2) := by
    induction x using TensorProduct.inductionOn with
    | tmul r y => simp [CircleAction.rationalRealFormEquiv_tmul]
    | add x y hx hy => simp [hx, hy]
  have hreal (z : Circle) :
      (i.baseChange ℝ).comp (CircleAction.circle_action D1 z).toLinearMap =
        (CircleAction.circle_action D2 z).toLinearMap.comp (i.baseChange ℝ) := by
    apply LinearMap.ext
    intro x
    apply (CircleAction.rationalRealFormEquiv H2).injective
    apply Subtype.ext
    simp only [LinearMap.comp_apply]
    change (CircleAction.rationalRealFormEquiv H2
        ((i.baseChange ℝ) ((CircleAction.circle_action D1 z) x)) : ℂ ⊗[ℚ] H2) = _
    calc
      _ = (i.baseChange ℂ)
          (CircleAction.rationalRealFormEquiv H1
            ((CircleAction.circle_action D1 z) x) : ℂ ⊗[ℚ] H1) := (hnat _).symm
      _ = (i.baseChange ℂ)
          (D1.complexWeightAction z
            (CircleAction.rationalRealFormEquiv H1 x : ℂ ⊗[ℚ] H1)) := by
            rw [CircleAction.circle_action_apply]
      _ = D2.complexWeightAction z
          ((i.baseChange ℂ)
            (CircleAction.rationalRealFormEquiv H1 x : ℂ ⊗[ℚ] H1)) := hweight z _
      _ = D2.complexWeightAction z
          (CircleAction.rationalRealFormEquiv H2
            ((i.baseChange ℝ) x) : ℂ ⊗[ℚ] H2) := by rw [hnat]
      _ = (CircleAction.rationalRealFormEquiv H2
          ((CircleAction.circle_action D2 z) ((i.baseChange ℝ) x)) : ℂ ⊗[ℚ] H2) := by
            rw [CircleAction.circle_action_apply]
  have hiR : Function.Injective (i.baseChange ℝ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i hinj
  have hCircleQ :
      Offline.circleImageContained H1 (Module.finrank ℚ H1)
        (Module.finBasis ℚ H1) D1 Q := by
    intro c hc
    obtain ⟨z, rfl⟩ := hc
    let F := Grp.forget (Over (Spec (CommRingCat.of ℚ)))
    let c2 := Offline.circleActionRealSchemePoint H2 n2 b2 D2 z
    have hH2Circle :
        Offline.circleImageContained H2 n2 b2 D2 (Offline.hodgeGroup H2 D2) :=
      (Classical.choose_spec
        (HodgeAtoms.exists_unique_smallest_rational_subgroup H2 D2)).1.1
    obtain ⟨p, hp⟩ := hH2Circle c2 ⟨z, rfl⟩
    rcases hfactor with ⟨ψ, hψ⟩
    rcases hφ with ⟨_, hpoint⟩
    let g2 :=
      (Algebra.TensorProduct.basis ℝ b2).toGL.symm
        ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ))
          (p ≫ F.map (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
    let g1 :=
      (Algebra.TensorProduct.basis ℝ b1).toGL.symm
        ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ))
          (p ≫ F.map φ ≫ F.map (Subobject.arrow (Offline.hodgeGroup H1 D1).1)))
    obtain ⟨_, hcomp⟩ := hpoint ℝ p
    have hg2 : g2 = CircleAction.circle_action D2 z := by
      have hp' := congrArg
        (fun q => (Algebra.TensorProduct.basis ℝ b2).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ)) q)) hp
      calc
        g2 = (Algebra.TensorProduct.basis ℝ b2).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ))
              (p ≫ F.map (Subobject.arrow (Offline.hodgeGroup H2 D2).1))) := rfl
        _ = (Algebra.TensorProduct.basis ℝ b2).toGL.symm
            ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ)) c2) := hp'
        _ = CircleAction.circle_action D2 z := by
          simp only [c2, Offline.circleActionRealSchemePoint,
            MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
    have hmaps :
        (i.baseChange ℝ).comp (CircleAction.circle_action D1 z).toLinearMap =
          (i.baseChange ℝ).comp g1.toLinearMap := by
      calc
        _ = (CircleAction.circle_action D2 z).toLinearMap.comp (i.baseChange ℝ) := hreal z
        _ = g2.toLinearMap.comp (i.baseChange ℝ) := by rw [← hg2]
        _ = (i.baseChange ℝ).comp g1.toLinearMap := hcomp
    have hg1 : CircleAction.circle_action D1 z = g1 := by
      apply LinearEquiv.ext
      intro x
      apply hiR
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using
        DFunLike.congr_fun hmaps x
    have hmap1 :
        (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ))
            (p ≫ F.map φ ≫ F.map (Subobject.arrow (Offline.hodgeGroup H1 D1).1)) =
          (Algebra.TensorProduct.basis ℝ b1).toGL (CircleAction.circle_action D1 z) := by
      calc
        _ = (Algebra.TensorProduct.basis ℝ b1).toGL g1 := by
          change _ = (Algebra.TensorProduct.basis ℝ b1).toGL
            ((Algebra.TensorProduct.basis ℝ b1).toGL.symm
              ((TauCeti.GeneralLinear.schemePointsMulEquiv
                (R := ℚ) (n := n1) (A := ℝ))
                (p ≫ F.map φ ≫ F.map (Subobject.arrow (Offline.hodgeGroup H1 D1).1))))
          exact ((Algebra.TensorProduct.basis ℝ b1).toGL.apply_symm_apply _).symm
        _ = (Algebra.TensorProduct.basis ℝ b1).toGL (CircleAction.circle_action D1 z) :=
          congrArg (Algebra.TensorProduct.basis ℝ b1).toGL hg1.symm
    have hpoint1 :
        p ≫ F.map φ ≫ F.map (Subobject.arrow (Offline.hodgeGroup H1 D1).1) =
          Offline.circleActionRealSchemePoint H1 n1 b1 D1 z := by
      let _ : Group ((Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (TauCeti.GeneralLinear.groupScheme ℚ n1).X) := CategoryTheory.Hom.group
      let e := TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ)
      apply e.toEquiv.injective
      change e (p ≫ F.map φ ≫ F.map (Subobject.arrow (Offline.hodgeGroup H1 D1).1)) =
        e (e.symm ((Algebra.TensorProduct.basis ℝ b1).toGL (CircleAction.circle_action D1 z)))
      exact hmap1.trans (e.apply_symm_apply _).symm
    refine ⟨p ≫ F.map ψ, ?_⟩
    rw [Category.assoc, ← F.map_comp, hψ, F.map_comp, ← Category.assoc]
    exact hpoint1
  exact (Classical.choose_spec
    (HodgeAtoms.exists_unique_smallest_rational_subgroup H1 D1)).1.2 Q hCircleQ

end HodgeAtoms

end
