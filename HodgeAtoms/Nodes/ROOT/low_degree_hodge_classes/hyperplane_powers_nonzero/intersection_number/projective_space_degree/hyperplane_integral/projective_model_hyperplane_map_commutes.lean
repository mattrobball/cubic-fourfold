module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Topology.GDelta.MetrizableSpace

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The standard projective hyperplane map and the scheme-theoretic hyperplane map induce the
same map after passing from projectivization to analytic complex points. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_model_hyperplane_map_commutes"]
theorem projectiveModelHyperplaneMapCommutes (n : ℕ) :
    let A (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let T (d : ℕ) : TopCat := TopCat.of (P d)
    let jScheme : (Y n).left ⟶ (Y (n + 1)).left :=
      Limits.pullback.map
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A n)))
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A (n + 1))))
        (𝟙 _) (ProjectiveSpace.hyperplane n (ULift ℤ)) (𝟙 _)
        (by simp) (Limits.terminal.hom_ext _ _)
    let j : T n ⟶ T (n + 1) :=
      TopCat.ofHom (Point.continuousMap (Over.homMk jScheme (Limits.pullback.lift_fst _ _ _)))
    let pToCP (d : ℕ) : TopCat.of (CP d) ⟶ T d :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let f := Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2))
    let hf : Function.Injective f := by
      intro v w h
      funext i
      have hi := congrFun h i.castSucc
      change Function.extend Fin.castSucc v 0 i.castSucc =
        Function.extend Fin.castSucc w 0 i.castSucc at hi
      rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
        Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
    let jCP : TopCat.of (CP n) ⟶ TopCat.of (CP (n + 1)) :=
      TopCat.ofHom
        ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
    (jCP ≫ pToCP (n + 1)) = pToCP n ≫ j := by
  apply TopCat.hom_ext
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨j, hj⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
    have hf : Function.Injective (Function.ExtendByZero.linearMap ℂ ℂ
        (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) := by
      intro a b hab
      funext i
      have hi := congrFun hab i.castSucc
      simpa [Function.ExtendByZero.linearMap_apply,
        Function.Injective.extend_apply (Fin.castSucc_injective (n + 1))] using hi
    have hwcast : ∀ l : Fin (n + 1),
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v
          l.castSucc = v l :=
      fun l => by
        simp [Function.ExtendByZero.linearMap_apply,
          Function.Injective.extend_apply (Fin.castSucc_injective (n + 1))]
    have hwlast : Function.ExtendByZero.linearMap ℂ ℂ
        (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v (Fin.last (n + 1)) = 0 := by
      simp [Function.ExtendByZero.linearMap_apply, Function.extend_apply']
    have hwj : Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v
        j.castSucc ≠ 0 := by
      rw [hwcast j]; exact hj
    have hw : Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v
        ≠ 0 := by
      intro h
      apply hj
      rw [← hwcast j, h]
      rfl
    have heval : ∀ {d : ℕ} (u : ComplexProjectiveSpace.CoordinateSpace d)
        (i k : Fin (d + 1)) (hi : u i ≠ 0),
        ComplexProjectiveSpace.awayCoordinateEvaluation u i hi
          (ComplexProjectiveSpace.chartCoordinate i k) = u k * (u i)⁻¹ := by
      intro d u i k hi
      have e := ComplexProjectiveSpace.awayCoordinateEvaluation_mk u i hi 1
        (MvPolynomial.X k) (by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) k)
      rw [ComplexProjectiveSpace.coordinateEvaluationHom_X, pow_one] at e
      exact e
    have hring : ComplexProjectiveSpace.awayCoordinateEvaluation
        (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v)
        j.castSucc hwj =
        (ComplexProjectiveSpace.awayCoordinateEvaluation v j hj).comp
          (ProjectiveSpace.hyperplaneAwayMap n (ULift ℤ) j) := by
      apply ComplexProjectiveSpace.awayRingHom_ext
      · intro a
        exact DFunLike.congr_fun (ComplexProjectiveSpace.degreeZero_ringHom_unique
          ((ComplexProjectiveSpace.awayCoordinateEvaluation
            (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v)
            j.castSucc hwj).comp (HomogeneousLocalization.fromZeroRingHom _ _))
          (((ComplexProjectiveSpace.awayCoordinateEvaluation v j hj).comp
            (ProjectiveSpace.hyperplaneAwayMap n (ULift.{0} ℤ) j)).comp
            (HomogeneousLocalization.fromZeroRingHom _ _))) a
      · intro m
        induction m using Fin.lastCases with
        | last =>
          simp only [RingHom.comp_apply]
          rw [heval, hwlast, zero_mul]
          have h1 := ProjectiveSpace.hyperplaneAwayMap_awayXDiv (R := ULift ℤ) j
            (Fin.last (n + 1))
          simp only [MvPolynomial.killLast_X_last] at h1
          have e0 := ComplexProjectiveSpace.awayCoordinateEvaluation_mk v j hj 1
            (0 : MvPolynomial (Fin (n + 1)) (ULift ℤ)) (zero_mem _)
          simp only [map_zero, zero_mul] at e0
          exact e0.symm.trans
            (congrArg (ComplexProjectiveSpace.awayCoordinateEvaluation v j hj) h1).symm
        | cast l =>
          simp only [RingHom.comp_apply]
          have hmap : ProjectiveSpace.hyperplaneAwayMap n (ULift ℤ) j
              (ComplexProjectiveSpace.chartCoordinate j.castSucc l.castSucc) =
              ComplexProjectiveSpace.chartCoordinate j l := by
            have h1 := ProjectiveSpace.hyperplaneAwayMap_awayXDiv (R := ULift ℤ) j l.castSucc
            simp only [MvPolynomial.killLast_X_castSucc] at h1
            exact h1
          rw [heval, hmap, heval, hwcast l, hwcast j]
    have hchart : ComplexProjectiveSpace.chartIntegralProjAt
        (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v)
        j.castSucc hwj =
        ComplexProjectiveSpace.chartIntegralProjAt v j hj ≫
          ProjectiveSpace.hyperplane n (ULift ℤ) := by
      calc ComplexProjectiveSpace.chartIntegralProjAt
            (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v)
            j.castSucc hwj
          = AlgebraicGeometry.Spec.map (CommRingCat.ofHom
              (ComplexProjectiveSpace.awayCoordinateEvaluation
                (Function.ExtendByZero.linearMap ℂ ℂ
                  (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v) j.castSucc hwj)) ≫
              AlgebraicGeometry.Proj.awayι (ComplexProjectiveSpace.UniversalGrading (n + 1))
                (MvPolynomial.X j.castSucc) (MvPolynomial.X_mem_homogeneousSubmodule_one _)
                Nat.one_pos := rfl
        _ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom
              ((ComplexProjectiveSpace.awayCoordinateEvaluation v j hj).comp
                (ProjectiveSpace.hyperplaneAwayMap n (ULift ℤ) j))) ≫
              AlgebraicGeometry.Proj.awayι (ComplexProjectiveSpace.UniversalGrading (n + 1))
                (MvPolynomial.X j.castSucc) (MvPolynomial.X_mem_homogeneousSubmodule_one _)
                Nat.one_pos := by rw [hring]
        _ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom
              (ComplexProjectiveSpace.awayCoordinateEvaluation v j hj)) ≫
              (AlgebraicGeometry.Spec.map (CommRingCat.ofHom
                (ProjectiveSpace.hyperplaneAwayMap n (ULift ℤ) j)) ≫
              AlgebraicGeometry.Proj.awayι (ComplexProjectiveSpace.UniversalGrading (n + 1))
                (MvPolynomial.X j.castSucc) (MvPolynomial.X_mem_homogeneousSubmodule_one _)
                Nat.one_pos) := by
            simp only [CommRingCat.ofHom_comp, AlgebraicGeometry.Spec.map_comp, Category.assoc]
        _ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom
              (ComplexProjectiveSpace.awayCoordinateEvaluation v j hj)) ≫
              (AlgebraicGeometry.Proj.awayι (ComplexProjectiveSpace.UniversalGrading n)
                (MvPolynomial.X j) (MvPolynomial.X_mem_homogeneousSubmodule_one _)
                Nat.one_pos ≫ ProjectiveSpace.hyperplane n (ULift ℤ)) := by
            rw [ProjectiveSpace.awayι_comp_hyperplane]
        _ = ComplexProjectiveSpace.chartIntegralProjAt v j hj ≫
              ProjectiveSpace.hyperplane n (ULift ℤ) := rfl
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_ofHom,
      ContinuousMap.coe_mk, AlgebraicGeometry.Point.continuousMap]
    change (ComplexProjectiveSpace.projectivizationToComplexPoint
      (Projectivization.map _ hf (Projectivization.mk ℂ v hv))).left = _
    rw [Projectivization.map_mk, ComplexProjectiveSpace.projectivizationToComplexPoint_mk,
      ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
    change ComplexProjectiveSpace.vectorToProjectiveSpace _ _ =
      ComplexProjectiveSpace.vectorToProjectiveSpace _ _ ≫ _
    apply Limits.pullback.hom_ext
    · calc ComplexProjectiveSpace.vectorToProjectiveSpace
            (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v) hw
            ≫ Limits.pullback.fst (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
              (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading (n + 1))))
          = 𝟙 _ := ComplexProjectiveSpace.vectorToProjectiveSpace_toBase _ _
        _ = (ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
              Limits.pullback.map (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule
                  (Fin (n + 1)) (ULift.{0} ℤ))))
                (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule
                  (Fin (n + 1 + 1)) (ULift.{0} ℤ))))
                (𝟙 _) (ProjectiveSpace.hyperplane n (ULift.{0} ℤ)) (𝟙 _)
                (by simp) (Limits.terminal.hom_ext _ _)) ≫
              Limits.pullback.fst (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading (n + 1)))) := by
            exact ((CategoryTheory.Category.assoc _ _ _).trans
              ((congrArg (CategoryStruct.comp (ComplexProjectiveSpace.vectorToProjectiveSpace v hv))
                (Limits.pullback.lift_fst _ _ _)).trans
              ((congrArg (CategoryStruct.comp (ComplexProjectiveSpace.vectorToProjectiveSpace v hv))
                (CategoryTheory.Category.comp_id _)).trans
                (ComplexProjectiveSpace.vectorToProjectiveSpace_toBase _ _)))).symm
    · calc ComplexProjectiveSpace.vectorToProjectiveSpace
            (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v) hw
            ≫ Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
              (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading (n + 1))))
          = ComplexProjectiveSpace.chartIntegralProj
            (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) v) hw :=
            ComplexProjectiveSpace.vectorToProjectiveSpace_toProj _ _
        _ = ComplexProjectiveSpace.chartIntegralProj v hv ≫
              ProjectiveSpace.hyperplane n (ULift.{0} ℤ) := by
            rw [ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt _ _ j.castSucc hwj,
              ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv j hj, hchart]
        _ = (ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
              Limits.pullback.map (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule
                  (Fin (n + 1)) (ULift.{0} ℤ))))
                (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule
                  (Fin (n + 1 + 1)) (ULift.{0} ℤ))))
                (𝟙 _) (ProjectiveSpace.hyperplane n (ULift.{0} ℤ)) (𝟙 _)
                (by simp) (Limits.terminal.hom_ext _ _)) ≫
              Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading (n + 1)))) := by
            exact ((CategoryTheory.Category.assoc _ _ _).trans
              ((congrArg (CategoryStruct.comp (ComplexProjectiveSpace.vectorToProjectiveSpace v hv))
                (Limits.pullback.lift_snd _ _ _)).trans
              ((CategoryTheory.Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ ProjectiveSpace.hyperplane n (ULift.{0} ℤ))
                  (ComplexProjectiveSpace.vectorToProjectiveSpace_toProj _ _))))).symm

end HodgeAtoms
