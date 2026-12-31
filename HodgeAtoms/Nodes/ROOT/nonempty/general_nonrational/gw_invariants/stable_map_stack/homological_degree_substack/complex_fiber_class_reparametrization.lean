module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- Changing the indexing and the projective-line parametrizations preserves the component sum. -/
@[blueprint "complex_fiber_class_reparametrization"]
theorem stableMapHomologyClass_reparametrization
    (Y : Over B) {V W : Type} [Fintype V] [Fintype W]
    (u : V → (P ⟶ Y)) (w : W → (P ⟶ Y)) (e : V ≃ W)
    (a : V → (P ≅ P)) (h : ∀ v, u v = (a v).hom ≫ w (e v)) :
    stableMapHomologyClass Y V (fun v => Point.continuousMap (u v)) =
      stableMapHomologyClass Y W (fun j => Point.continuousMap (w j)) := by
  classical
  let pObj : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
  letI : SmoothOfRelativeDimension 1 pObj.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : IsProjective pObj.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 pObj.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace pObj.left := HodgeAtoms.projective_line_connected
  let ηₘ : AlgebraicTopology.Singular.Homology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint pObj)) 2 :=
    Classical.choose (HodgeAtoms.integral_complex_fundamental_class 1 pObj)
  let η := (HodgeAtoms.IntegralKronecker.homologyComparison
    (TopCat.of (AlgebraicGeometry.ComplexPoint pObj)) 2).symm ηₘ
  have hterm (v : V) :
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap (u v)))).hom η =
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
        (AddCommGrpCat.of ℤ)).map
          (TopCat.ofHom (Point.continuousMap (w (e v))))).hom η := by
    let f : Diffeomorph (modelWithCornersSelf ℂ (Fin 1 → ℂ))
        (modelWithCornersSelf ℂ (Fin 1 → ℂ))
        (AlgebraicGeometry.ComplexPoint pObj) (AlgebraicGeometry.ComplexPoint pObj) ⊤ := {
      toEquiv := Point.isoMapHomeomorph (a v)
      contMDiff_toFun := HodgeAtoms.complexPoint_map_contMDiff
        pObj pObj (a v).hom 1 1
      contMDiff_invFun := HodgeAtoms.complexPoint_map_contMDiff
        pObj pObj (a v).inv 1 1 }
    have hp := HodgeAtoms.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class
      ηₘ (Classical.choose_spec (HodgeAtoms.integral_complex_fundamental_class 1 pObj)).1 f
    have hauto :
        (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
          (AddCommGrpCat.of ℤ)).map
            (TopCat.ofHom (Point.continuousMap (a v).hom))).hom η = η := by
      have hmap : TopCat.ofHom f.toHomeomorph.toContinuousMap = TopCat.ofHom (Point.continuousMap (a v).hom) := rfl
      rw [← hmap, ← HodgeAtoms.IntegralKronecker.integralHomologyMap_def]
      exact hp
    rw [h v]
    have hcomp : Point.continuousMap ((a v).hom ≫ w (e v)) =
        (Point.continuousMap (w (e v))).comp (Point.continuousMap (a v).hom) := by
      ext x
      rfl
    rw [hcomp,
      show TopCat.ofHom ((Point.continuousMap (w (e v))).comp
          (Point.continuousMap (a v).hom)) =
        TopCat.ofHom (Point.continuousMap (a v).hom) ≫
          TopCat.ofHom (Point.continuousMap (w (e v))) by rfl,
      Functor.map_comp]
    change (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap (w (e v))))).hom
        ((((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
          (AddCommGrpCat.of ℤ)).map
            (TopCat.ofHom (Point.continuousMap (a v).hom))).hom η) = _
    rw [hauto]
  unfold stableMapHomologyClass
  apply Fintype.sum_equiv e
  intro v
  exact hterm v

end HodgeAtoms
