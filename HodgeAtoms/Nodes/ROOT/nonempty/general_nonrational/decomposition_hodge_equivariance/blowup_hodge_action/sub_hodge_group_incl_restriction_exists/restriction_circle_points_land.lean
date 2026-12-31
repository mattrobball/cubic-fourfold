module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_lift
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import Mathlib.RingTheory.TensorProduct.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.circle_preserves_hodge_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api
public section
noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open scoped CategoryTheory MonObj TensorProduct

namespace HodgeAtoms

/-- Compatibility of the restricted action on the real Hodge circle identifies the selected
circle lifts in the two Hodge groups. -/
@[blueprint "restriction_circle_points_land_in_hodge_group"]
theorem restrictionCirclePointsLandInHodgeGroup :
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
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        let GL1 := TauCeti.GeneralLinear.groupScheme ℚ n1
        ∀ (ψ : G2 ⟶ GL1),
          (∀ z : Circle,
            let p2 := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
            let g2 :=
              (Algebra.TensorProduct.basis ℝ b2).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ))
                  (p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                    (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
            let g1 :=
              (Algebra.TensorProduct.basis ℝ b1).toGL.symm
                ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ))
                  (p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ))
            g2.toLinearMap.comp (i.baseChange ℝ) =
              (i.baseChange ℝ).comp g1.toLinearMap) →
          ∀ z : Circle,
            let p2 := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
            (Offline.hodgeGroupCirclePointLift H1 D1 z).1 ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                  (Subobject.arrow (Offline.hodgeGroup H1 D1).1) =
              p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ := by
  intro H1 H2 _ _ _ _ _ _ D1 D2 i hi hpieces n1 n2 b1 b2 G2 _G1 GL1 ψ hcompat z
  have h1 := (Offline.hodgeGroupCirclePointLift H1 D1 z).property
  have h2 := (Offline.hodgeGroupCirclePointLift H2 D2 z).property
  have hweight : ∀ x : ℂ ⊗[ℚ] H1,
      (i.baseChange ℂ) (D1.complexWeightAction z x) =
        D2.complexWeightAction z ((i.baseChange ℂ) x) := by
    intro x
    have hx : x ∈ ⨆ pq : ℤ × ℤ, D1.piece pq := by
      rw [D1.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D1.piece
      (motive := fun y =>
        (i.baseChange ℂ) (D1.complexWeightAction z y) =
          D2.complexWeightAction z ((i.baseChange ℂ) y))
      hx (fun pq y hy => ?_) (by simp)
      (fun y₁ y₂ hy₁ hy₂ => by simp [hy₁, hy₂])
    have hy₂ : (i.baseChange ℂ) y ∈ D2.piece pq :=
      hpieces pq (Submodule.mem_map_of_mem hy)
    rw [D1.complexWeightAction_apply_of_mem z hy,
      D2.complexWeightAction_apply_of_mem z hy₂]
    simp only [map_smul]
  have hreal :
      (i.baseChange ℝ).comp (HodgeAtoms.CircleAction.circle_action D1 z).toLinearMap =
        (HodgeAtoms.CircleAction.circle_action D2 z).toLinearMap.comp (i.baseChange ℝ) := by
    apply LinearMap.ext
    intro x
    change (i.baseChange ℝ) (HodgeAtoms.CircleAction.circle_action D1 z x) =
      HodgeAtoms.CircleAction.circle_action D2 z ((i.baseChange ℝ) x)
    apply (HodgeAtoms.CircleAction.rationalRealFormEquiv H2).injective
    apply Subtype.ext
    calc
      HodgeAtoms.CircleAction.rationalRealFormEquiv H2
          ((i.baseChange ℝ) (HodgeAtoms.CircleAction.circle_action D1 z x)) =
        (i.baseChange ℂ)
          (HodgeAtoms.CircleAction.rationalRealFormEquiv H1
            (HodgeAtoms.CircleAction.circle_action D1 z x)) :=
          HodgeAtoms.Offline.realFormBaseChangeCommutes i _
      _ = (i.baseChange ℂ)
          (D1.complexWeightAction z
            (HodgeAtoms.CircleAction.rationalRealFormEquiv H1 x)) := by
          rw [HodgeAtoms.CircleAction.circle_action_apply]
      _ = D2.complexWeightAction z
          ((i.baseChange ℂ)
            (HodgeAtoms.CircleAction.rationalRealFormEquiv H1 x)) := hweight _
      _ = D2.complexWeightAction z
          (HodgeAtoms.CircleAction.rationalRealFormEquiv H2 ((i.baseChange ℝ) x)) := by
          rw [HodgeAtoms.Offline.realFormBaseChangeCommutes i x]
      _ = HodgeAtoms.CircleAction.rationalRealFormEquiv H2
          (HodgeAtoms.CircleAction.circle_action D2 z ((i.baseChange ℝ) x)) := by
          rw [HodgeAtoms.CircleAction.circle_action_apply]
  let p1 := (Offline.hodgeGroupCirclePointLift H1 D1 z).1
  let p2 := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
  let q1 := p1 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
    (Subobject.arrow (Offline.hodgeGroup H1 D1).1)
  let q2 := p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ
  let g2 := (Algebra.TensorProduct.basis ℝ b2).toGL.symm
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ))
      (p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
        (Subobject.arrow (Offline.hodgeGroup H2 D2).1)))
  let g1 := (Algebra.TensorProduct.basis ℝ b1).toGL.symm
    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ) q2))
  have hmat : g2.toLinearMap.comp (i.baseChange ℝ) =
      (i.baseChange ℝ).comp g1.toLinearMap := by
    have h := hcompat z
    dsimp only at h
    change g2.toLinearMap.comp (i.baseChange ℝ) =
      (i.baseChange ℝ).comp g1.toLinearMap at h
    exact h
  have hq2 := congrArg
    (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n2) (A := ℝ)) h2
  simp [n2, Offline.circleActionRealSchemePoint] at hq2
  have hg2Equiv : g2 = HodgeAtoms.CircleAction.circle_action D2 z := by
    dsimp [g2, p2, n2, b2]
    calc
      _ = (Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H2)).toGL.symm
          ((Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H2)).toGL
            (HodgeAtoms.CircleAction.circle_action D2 z)) :=
        congrArg ((Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H2)).toGL.symm) hq2
      _ = _ := (Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H2)).toGL.symm_apply_apply _
  have hg2 : g2.toLinearMap = (HodgeAtoms.CircleAction.circle_action D2 z).toLinearMap :=
    congrArg (fun e : (ℝ ⊗[ℚ] H2) ≃ₗ[ℝ] (ℝ ⊗[ℚ] H2) => e.toLinearMap) hg2Equiv
  have hcomp : (i.baseChange ℝ).comp
        (HodgeAtoms.CircleAction.circle_action D1 z).toLinearMap =
      (i.baseChange ℝ).comp g1.toLinearMap := by
    calc
      _ = (HodgeAtoms.CircleAction.circle_action D2 z).toLinearMap.comp (i.baseChange ℝ) := hreal
      _ = g2.toLinearMap.comp (i.baseChange ℝ) := by rw [← hg2]
      _ = (i.baseChange ℝ).comp g1.toLinearMap := hmat
  have hiR : Function.Injective (i.baseChange ℝ) := by
    let W : Submodule ℚ H2 := LinearMap.range i
    obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    let e : H1 ≃ₗ[ℚ] W := LinearEquiv.ofBijective (LinearMap.rangeRestrict i)
      ⟨fun x y h => hi (congrArg Subtype.val h), fun y => by
        rcases y with ⟨y, hy⟩
        rcases hy with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        exact Subtype.ext hx⟩
    let s : H2 →ₗ[ℚ] H1 := e.symm.toLinearMap.comp r
    have hs : s.comp i = LinearMap.id := by
      ext x
      change e.symm (r (i x)) = x
      have hri : r (i x) = LinearMap.rangeRestrict i x := by
        have h := LinearMap.congr_fun hr (LinearMap.rangeRestrict i x)
        change r (W.subtype (LinearMap.rangeRestrict i x)) = LinearMap.rangeRestrict i x at h
        simpa using h
      rw [hri]
      exact e.symm_apply_apply x
    have hsR : (s.baseChange ℝ).comp (i.baseChange ℝ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id]
    intro x y hxy
    calc
      x = (s.baseChange ℝ) ((i.baseChange ℝ) x) :=
        (LinearMap.congr_fun hsR x).symm
      _ = (s.baseChange ℝ) ((i.baseChange ℝ) y) := congrArg _ hxy
      _ = y := LinearMap.congr_fun hsR y
  have hlinear :
      (HodgeAtoms.CircleAction.circle_action D1 z).toLinearMap = g1.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact hiR (LinearMap.congr_fun hcomp x)
  have hequiv : HodgeAtoms.CircleAction.circle_action D1 z = g1 := by
    ext x
    exact LinearMap.congr_fun hlinear x
  have hpoints1 :
      (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ) q1) =
        (Algebra.TensorProduct.basis ℝ b1).toGL
          (HodgeAtoms.CircleAction.circle_action D1 z) := by
    simpa [q1, p1, n1, b1, Offline.circleActionRealSchemePoint] using
      congrArg (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ)) h1
  have hpoints2 :
      (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ) q2) =
        (Algebra.TensorProduct.basis ℝ b1).toGL g1 := by
    dsimp [g1]
    exact ((Algebra.TensorProduct.basis ℝ b1).toGL.apply_symm_apply
      (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ) q2)).symm
  change q1 = q2
  apply (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n1) (A := ℝ)).toEquiv.injective
  calc
    _ = (Algebra.TensorProduct.basis ℝ b1).toGL
          (HodgeAtoms.CircleAction.circle_action D1 z) := hpoints1
    _ = (Algebra.TensorProduct.basis ℝ b1).toGL g1 := congrArg _ hequiv
    _ = _ := hpoints2.symm

end HodgeAtoms
end
