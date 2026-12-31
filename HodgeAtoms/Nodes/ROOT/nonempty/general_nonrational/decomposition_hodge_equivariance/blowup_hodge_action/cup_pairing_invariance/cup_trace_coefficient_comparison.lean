module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison.cup_coefficient_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison.trace_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open AlgebraicTopology.Singular
open scoped BigOperators CategoryTheory MonObj TensorProduct

namespace HodgeAtoms

/-- The constructed cup-trace pairing equals the Poincare pairing after the total Betti
coefficient comparison. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison"]
theorem cup_trace_coefficient_comparison
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := TopCat.of (ComplexPoint Y)
    let HQ : ℕ → Type := fun k =>
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op X) : Type)
    let H := DirectSum ℕ HQ
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let D := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
    let G := Subobject.underlying.obj (Offline.hodgeGroup H D).1
    let ρ := hodgeGroupComplexPointActionHom H D
    let P := (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ))
    let V := ℂ ⊗[ℚ] H
    let HQ' : ℕ → Type := fun k =>
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)
    let eQ : H ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eHC : ∀ k : ℕ, X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) k ≃ₗ[ℚ] Cohomology ℚ X k := fun k =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) X)).toLinearEquiv
    let fundamentalZ := Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class n Y))
    let fundamentalQ :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * n) fundamentalZ
    let traceTop :=
      ((Module.Dual.eval ℚ (Homology ℚ X (2 * n)) fundamentalQ).comp
        (cohomologyEquivDualHomology ℚ X (2 * n)).toLinearMap).comp (eHC (2 * n)).toLinearMap
    let traceQ : H →ₗ[ℚ] ℚ :=
      traceTop.comp ((DirectSum.component ℚ ℕ _ (2 * n)).comp eQ.toLinearMap)
    let cupQ : LinearMap.BilinMap ℚ H H :=
      ((LinearMap.mul ℚ _).compr₂ eQ.symm.toLinearMap).compl₁₂ eQ.toLinearMap eQ.toLinearMap
    let BQ : LinearMap.BilinForm ℚ H := cupQ.compr₂ traceQ
    let cup : V →ₗ[ℂ] V →ₗ[ℂ] V := LinearMap.BilinMap.baseChange ℂ cupQ
    let B : LinearMap.BilinForm ℂ V := LinearMap.BilinForm.baseChange ℂ BQ
    let TQ : H → H → H → ℚ := fun x y z => BQ (cupQ x y) z
    let T : V → V → V → ℂ := fun x y z => B (cup x y) z
    let eC := (smoothProjectiveTotalBettiCoefficientComparison Y).1.trans
      (DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.trans
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv))
    let BC := Classical.choose (poincare_pairing n Y)
    ∀ x y, B x y = BC (eC x) (eC y) := by
  intro X HQ H D G ρ P V HQ' eQ eHC fundamentalZ fundamentalQ traceTop traceQ cupQ BQ cup B TQ T eC BC
  let _ : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  letI : ∀ m : ℕ, Module ℚ
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X) : Type)) :=
    fun m ↦ Module.compHom _ (algebraMap ℚ ℂ)
  -- The value of the total Betti coefficient comparison on a tensor `1 ⊗ₜ x`.
  have htc : ∀ (x : H), (smoothProjectiveTotalBettiCoefficientComparison Y).1 (1 ⊗ₜ[ℚ] x) =
      DirectSum.lmap (fun m : ℕ ↦
        (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).1.1) x := by
    intro x
    have h := (smoothProjectiveTotalBettiCoefficientComparison Y).2 (1 : ℂ) x
    rwa [one_smul] at h
  have heCof : ∀ (p : ℕ) (A : HQ p), eC (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A)) =
      DirectSum.of (fun k ↦ Cohomology ℂ X k) p
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) p).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv)
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv
            ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance p).1.1 A))) := by
    intro p A
    show (DirectSum.congrLinearEquiv fun k ↦
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.trans
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv))
      ((smoothProjectiveTotalBettiCoefficientComparison Y).1
        (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A))) = _
    rw [htc (DirectSum.of HQ p A), DirectSum.lmap_of]
    simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of, LinearEquiv.trans_apply]
    rfl
  -- The rational transported cup product on homogeneous elements.
  have heQof : ∀ (m : ℕ) (A : HQ m), eQ (DirectSum.of HQ m A) =
      DirectSum.of HQ' m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv A) := by
    intro m A
    show (DirectSum.congrLinearEquiv fun k ↦
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv)
      (DirectSum.of HQ m A) = _
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    rfl
  have hULsymm : ∀ (m : ℕ) (w : HQ' m),
      (actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).symm.toLinearEquiv w) = w := by
    intro m w
    exact (LinearEquiv.eq_symm_apply
      (actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv).mp rfl
  have hsymm : ∀ (m : ℕ) (w : HQ' m), eQ.symm (DirectSum.of HQ' m w) =
      DirectSum.of HQ m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).symm.toLinearEquiv w) := by
    intro m w
    apply eQ.injective
    rw [LinearEquiv.apply_symm_apply, heQof, hULsymm]
  have hmul : ∀ (p q : ℕ) (U : HQ' p) (V : HQ' q),
      DirectSum.mulHom HQ' (DirectSum.of HQ' p U) (DirectSum.of HQ' q V) =
        DirectSum.of HQ' (p + q)
          (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ) (T := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (P := ModuleCat.of ℚ ℚ)
            (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl U V) := by
    intro p q U V
    rw [DirectSum.mulHom_of_of]
    rfl
  have hcupQ : ∀ (p q : ℕ) (A : HQ p) (B : HQ q),
      cupQ (DirectSum.of HQ p A) (DirectSum.of HQ q B) =
        DirectSum.of HQ (p + q)
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).symm.toLinearEquiv
            (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ) (T := ModuleCat.of ℚ ℚ)
              (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (P := ModuleCat.of ℚ ℚ)
              (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B))) := by
    intro p q A B
    show eQ.symm (DirectSum.mulHom HQ' (eQ (DirectSum.of HQ p A)) (eQ (DirectSum.of HQ q B))) = _
    rw [heQof, heQof]
    rw [hmul p q ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
      ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B)]
    exact hsymm _ _
  have heF : ∀ (k : ℕ)
      (w : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint Y))) : Type)),
      (((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint Y))))).toLinearEquiv w)
        = (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint Y)))).toLinearEquiv w) := by
    intro k w
    simp only [HomologicalComplex.homologyFunctor_obj, HomologicalComplex.linearDualCochainComplex_X,
      Finsupp.lmapDomain_apply, HomologicalComplex.shortComplexFunctor_obj_X₂,
      HomologicalComplex.shortComplexFunctor_obj_X₃, HomologicalComplex.shortComplexFunctor_obj_g, Iso.refl_trans]
  have heSymm : ∀ (k : ℕ)
      (w : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint Y))) : Type)),
      (((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint Y))))).toLinearEquiv).symm
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint Y)))).toLinearEquiv w) = w := by
    intro k w
    erw [← heF k w, LinearEquiv.symm_apply_apply]
  have hBC : ∀ (p q : ℕ) (A : HQ p) (B : HQ q),
      BC (DirectSum.of (fun k ↦ Cohomology ℂ X k) p
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) p).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
            ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv
              ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance p).1.1 A))))
        (DirectSum.of (fun k ↦ Cohomology ℂ X k) q
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
            ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv
              ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance q).1.1 B))))
      = integration n Y (DirectSum.of (fun k ↦ Cohomology ℂ X k) (p + q)
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
            (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
              (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ)
              (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
              ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv
                ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance p).1.1 A))
              ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv
                ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance q).1.1 B))))) := by
    intro p q A B
    have h := (Classical.choose_spec (poincare_pairing n Y)).1 p q
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) p).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance p).1.1 A)))
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance q).1.1 B)))
    rw [h]
    dsimp only []
    erw [heF, heSymm (k := p) ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance p).1.1 A)),
        heSymm (k := q) ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance q).1.1 B))]
  have hcomp : ∀ (r : ℕ) (U : HQ' r),
      DirectSum.component ℚ ℕ HQ' (2 * n) (DirectSum.of HQ' r U) =
        if hr : r = 2 * n then Eq.recOn hr U else 0 := by
    intro r U
    rw [← DirectSum.lof_eq_of (R := ℚ), DirectSum.component.of]
  -- The rational trace on homogeneous elements.
  have htr : ∀ (r : ℕ) (C : HQ r), traceQ (DirectSum.of HQ r C) =
      if hr : r = 2 * n then
        cohomologyEquivDualHomology ℚ X (2 * n)
          (eHC (2 * n) (Eq.recOn (motive := fun j _ ↦
              (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) hr
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ r).toLinearEquiv C))) fundamentalQ
      else 0 := by
    intro r C
    show traceTop (DirectSum.component ℚ ℕ HQ' (2 * n) (eQ (DirectSum.of HQ r C))) = _
    rw [heQof]
    rw [hcomp r ((actualComplexPointSingularCohomologyULiftIso Y ℚ r).toLinearEquiv C)]
    split_ifs with hr
    · rfl
    · simp
  have hcompC : ∀ (r : ℕ) (D : Cohomology ℂ X r),
      DirectSum.component ℂ ℕ (fun k ↦ Cohomology ℂ X k) (2 * n)
          (DirectSum.of (fun k ↦ Cohomology ℂ X k) r D) =
        if hr : r = 2 * n then Eq.recOn hr D else 0 := by
    intro r D
    rw [← DirectSum.lof_eq_of (R := ℂ), DirectSum.component.of]
  -- Integration on homogeneous elements.
  have hintval : ∀ v : DirectSum ℕ (fun k ↦ Cohomology ℂ X k),
      integration n Y v = cohomologyEquivDualHomology ℂ X (2 * n) (v (2 * n))
        (integralToComplexHomology (ComplexPoint Y) (2 * n) fundamentalZ) := by
    intro v
    rfl
  have hint : ∀ (r : ℕ) (D : Cohomology ℂ X r),
      integration n Y (DirectSum.of (fun k ↦ Cohomology ℂ X k) r D) =
      if hr : r = 2 * n then
        cohomologyEquivDualHomology ℂ X (2 * n) (Eq.recOn (motive := fun j _ ↦ (Cohomology ℂ X j : Type)) hr D)
          (integralToComplexHomology (ComplexPoint Y) (2 * n) fundamentalZ)
      else 0 := by
    intro r D
    rw [hintval (DirectSum.of (fun k ↦ Cohomology ℂ X k) r D),
      DirectSum.apply_eq_component (R := ℂ), hcompC]
    split_ifs with hr
    · rfl
    · simp
  have castUQ : ∀ (m m' : ℕ) (h : m = m') (w : HQ m),
      Eq.recOn (motive := fun j _ ↦ (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j : Type)) h ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv w)
        = (actualComplexPointSingularCohomologyULiftIso Y ℚ m').toLinearEquiv
          (Eq.recOn (motive := fun j _ ↦ HQ j) h w) := by
    intro m m' h w
    cases h
    rfl
  have castUC : ∀ (m m' : ℕ) (h : m = m')
      (w : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X) : Type)),
      Eq.recOn (motive := fun j _ ↦ (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) j : Type)) h ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv w)
        = (actualComplexPointSingularCohomologyULiftIso Y ℂ m').toLinearEquiv
          (Eq.recOn (motive := fun j _ ↦ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ))
              ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) j).obj (Opposite.op X) : Type)) h w) := by
    intro m m' h w
    cases h
    rfl
  have castJ : ∀ (m m' : ℕ) (h : m = m') (w : HQ m),
      Eq.recOn (motive := fun j _ ↦ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ))
          ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) j).obj (Opposite.op X) : Type)) h
        ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).1.1 w)
        = (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m').1.1
          (h ▸ w) := by
    intro m m' h w
    cases h
    rfl
  have castHC : ∀ (m m' : ℕ) (h : m = m')
      (w : (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m : Type)),
      Eq.recOn (motive := fun j _ ↦ (Cohomology ℂ X j : Type)) h
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv w)
        = (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m').mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
          (Eq.recOn (motive := fun j _ ↦ (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) j : Type)) h w)) := by
    intro m m' h w
    cases h
    rfl
  let F : ∀ k : ℕ, HQ k → Cohomology ℂ X k := fun k w =>
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
      (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv)
      ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
        ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1 w))
  have castF : ∀ (m m' : ℕ) (h : m = m') (w : HQ m),
      Eq.recOn (motive := fun j _ ↦ Cohomology ℂ X j) h (F m w) =
        F m' (Eq.recOn (motive := fun j _ ↦ HQ j) h w) := by
    intro m m' h w
    cases h
    rfl
  have key : ∀ (p q : ℕ) (A : HQ p) (E : HQ q),
      B (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A)) (1 ⊗ₜ[ℚ] (DirectSum.of HQ q E))
        = BC (eC (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A))) (eC (1 ⊗ₜ[ℚ] (DirectSum.of HQ q E))) := by
    intro p q A E
    have hB' : B (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A)) (1 ⊗ₜ[ℚ] (DirectSum.of HQ q E))
        = algebraMap ℚ ℂ (BQ (DirectSum.of HQ p A) (DirectSum.of HQ q E)) := by
      show LinearMap.BilinForm.baseChange ℂ BQ (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A))
          (1 ⊗ₜ[ℚ] (DirectSum.of HQ q E)) = _
      rw [LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
    rw [hB', heCof, heCof, hBC]
    show algebraMap ℚ ℂ (traceQ (cupQ (DirectSum.of HQ p A) (DirectSum.of HQ q E))) = _
    rw [hcupQ, htr]
    erw [← cup_coefficient_change n Y p q A E]
    dsimp only []
    rw [hint]
    split_ifs with hr
    · let cupClass : HQ (p + q) :=
        (actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).symm.toLinearEquiv
          (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ) (T := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (P := ModuleCat.of ℚ ℚ)
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv E))
      convert (trace_coefficient_change n Y (2 * n)
        (show HQ (2 * n) from hr ▸ cupClass) fundamentalZ).symm
      all_goals
        try exact castF (p + q) (2 * n) hr cupClass
        try erw [castUQ, castHC, castUC, castJ]
        try simp only [eHC, X, castUQ, castHC, castUC, castJ]
        try rfl
    · simp
  have h10 : ∀ (a b : H),
      B (1 ⊗ₜ[ℚ] a) (1 ⊗ₜ[ℚ] b) = BC (eC (1 ⊗ₜ[ℚ] a)) (eC (1 ⊗ₜ[ℚ] b)) := by
    intro a b
    induction a using DirectSum.induction_on with
    | zero =>
      simp [TensorProduct.tmul_zero]
    | of p A =>
      induction b using DirectSum.induction_on with
      | zero =>
        simp [TensorProduct.tmul_zero]
      | of q B => exact key p q A B
      | add b₁ b₂ ih₁ ih₂ =>
        have h1 : eC (1 ⊗ₜ[ℚ] (b₁ + b₂)) = eC (1 ⊗ₜ[ℚ] b₁) + eC (1 ⊗ₜ[ℚ] b₂) := by
          rw [TensorProduct.tmul_add, map_add]
        rw [h1, TensorProduct.tmul_add, map_add (B (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A))),
          map_add (BC (eC (1 ⊗ₜ[ℚ] (DirectSum.of HQ p A)))), ih₁, ih₂]
    | add a₁ a₂ ih₁ ih₂ =>
      have h1 : eC (1 ⊗ₜ[ℚ] (a₁ + a₂)) = eC (1 ⊗ₜ[ℚ] a₁) + eC (1 ⊗ₜ[ℚ] a₂) := by
        rw [TensorProduct.tmul_add, map_add]
      rw [h1, TensorProduct.tmul_add, map_add (B), LinearMap.add_apply,
        map_add (BC), LinearMap.add_apply, ih₁, ih₂]
  -- The final assembly.
  have hsc : ∀ (z w : ℂ) (u v : V), B (z • u) (w • v) = (z * w) • B u v := by
    intro z w u v
    have hu : B (z • u) = z • B u := map_smul B z u
    have hv : B u (w • v) = w • B u v := map_smul (B u) w v
    rw [hu, LinearMap.smul_apply, hv, smul_smul]
  have hscR : ∀ (z w : ℂ) (u v : V), BC (eC (z • u)) (eC (w • v)) = (z * w) • BC (eC u) (eC v) := by
    intro z w u v
    have he1 : eC (z • u) = z • eC u := map_smul eC z u
    have he2 : eC (w • v) = w • eC v := map_smul eC w v
    have hv2 : BC (eC u) (w • eC v) = w • BC (eC u) (eC v) := map_smul (BC (eC u)) w (eC v)
    have hu2 : BC (z • eC u) = z • BC (eC u) := map_smul BC z (eC u)
    rw [he1, he2, hu2, LinearMap.smul_apply, hv2, smul_smul]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul w b =>
      have hza : (z ⊗ₜ[ℚ] a) = z • (1 ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul']
        congr 1
        simp [Algebra.smul_def]
      have hwb : (w ⊗ₜ[ℚ] b) = w • (1 ⊗ₜ[ℚ] b) := by
        rw [TensorProduct.smul_tmul']
        congr 1
        simp [Algebra.smul_def]
      rw [hza, hwb, hsc, hscR, h10 a b]
    | add y₁ y₂ i₁ i₂ =>
      rw [map_add, map_add, map_add, i₁, i₂]
  | add x₁ x₂ i₁ i₂ =>
    intro y
    have e1 : B (x₁ + x₂) y = B x₁ y + B x₂ y := by
      rw [map_add, LinearMap.add_apply]
    have e2 : BC (eC (x₁ + x₂)) (eC y) = BC (eC x₁) (eC y) + BC (eC x₂) (eC y) := by
      simp only [map_add, LinearMap.add_apply]
    rw [e1, e2, i₁, i₂]

end HodgeAtoms

end
