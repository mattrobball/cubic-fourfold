module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_ring.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) (𝒜 : InvertibleSheaf F.over.left)
  (h𝒜 : IsAmple F.over.left 𝒜) {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)

local notation "ωF" => energyOnEffectiveNumericalClasses F.over.hom 𝒜

local notation "qF" => polyQuotientData (novikovDegree F) ωF degx pos

/-- The stages of a homogeneous element with given homogeneous projections. -/
theorem stageProjection_of_degreeProj (n : ℕ) (u : ℤ) (x : ((qF).quotientTower u).lim)
    (y : Stage ωF degx pos n) (hx : x.val n = qrrStageDegreeProj F 𝒜 pos degx n u y)
    (z : ⨁ v : ℤ, TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
      (filtration ωF degx pos n) v)
    (hz : ∀ u, qrrStageDegreeProj F 𝒜 pos degx n u y =
      qrrQuotientPieceToTower F 𝒜 pos degx n u (z u)) :
    stageProjection (novikovDegree F) ωF degx pos n (degreewiseCompletionOf qF u x) = (z u).1 := by
  obtain ⟨p, hp, hpz⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
    (polyGrading (novikovDegree F) degx).piece (filtration ωF degx pos n)).mp (z u).2
  rw [stageProjection_of (novikovDegree F) ωF degx pos n u x ⟨p, hp⟩ ?_]
  · exact hpz
  · rw [hx, hz u, qrrQuotientPieceToTower_eq_quotientsPi F 𝒜 pos degx n u (z u) p hp hpz]
    exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ _ _ n _

/-- The stages of the coordinates of an element of the loop module. -/
theorem stageProjection_qrrLoopCoeffFamily {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (degree : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i))
    (h : variableLoop F 𝒜 pos degx) (n : ℕ) (k : ℤ) (i : Fin L) :
    stageProjection (novikovDegree F) ωF degx pos n
        (qrrLoopCoeffFamily F 𝒜 pos degx φ degree hφ h k i) =
      ((φ.baseChange (Stage ωF degx pos n)).repr (loopCoeff ωF degx pos n k (h.1 n))) i := by
  classical
  obtain ⟨z, hzy, hz⟩ := qrrStageDegreeProj_eq F 𝒜 pos degx n
    (((φ.baseChange (Stage ωF degx pos n)).repr (loopCoeff ωF degx pos n k (h.1 n))) i)
  have hterm : ∀ u, stageProjection (novikovDegree F) ωF degx pos n (degreewiseCompletionOf qF u
      ⟨fun n => qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage ωF degx pos n)).repr (loopCoeff ωF degx pos n k (h.1 n)) i),
        qrrLoopCoeff_compatible F 𝒜 pos degx φ degree hφ h k i u⟩) = (z u).1 := fun u =>
    stageProjection_of_degreeProj F 𝒜 pos degx n u _ _ rfl z hz
  rw [qrrLoopCoeffFamily_def, map_sum, Finset.sum_congr rfl fun u _ => hterm u]
  conv_rhs => rw [← hzy, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  have hout : ∀ u, u ∉ (qrrLoopCoeff_finiteSupport F 𝒜 pos degx φ degree hφ h k i).toFinset →
      (z u).1 = 0 := by
    intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    have h0 : ∀ m, qrrStageDegreeProj F 𝒜 pos degx m u
        ((φ.baseChange (Stage ωF degx pos m)).repr (loopCoeff ωF degx pos m k (h.1 m)) i) = 0 :=
      fun m => by
        by_contra hm
        exact hu ⟨m, hm⟩
    rw [← hterm u]
    have hx : (⟨fun n => qrrStageDegreeProj F 𝒜 pos degx n u
        ((φ.baseChange (Stage ωF degx pos n)).repr (loopCoeff ωF degx pos n k (h.1 n)) i),
        qrrLoopCoeff_compatible F 𝒜 pos degx φ degree hφ h k i u⟩ : ((qF).quotientTower u).lim) = 0 :=
      Subtype.ext (funext h0)
    rw [hx, map_zero, map_zero]
  rw [Finset.sum_subset Finset.subset_union_left fun u _ hu => hout u hu]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_
  rw [DFinsupp.notMem_support_iff.mp hu]
  rfl

/-- The stages of the extension of the graded Novikov ring to the coefficient ring. -/
theorem stageProjection_qrrNovikovExtension (n : ℕ)
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    stageProjection (novikovDegree F) ωF degx pos n (qrrNovikovExtension F 𝒜 h𝒜 pos degx r) =
      ∑ d ∈ ((ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜).2 (n + 1)).toFinset,
        r.val.coeff d • Ideal.Quotient.mk (filtration ωF degx pos n)
          (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d) := by
  classical
  have hfin : (novikovDegree F '' r.val.support).Finite := by
    rw [novikovDegree_eq_ordinaryNovikovDegree F]
    exact r.2
  have hterm : ∀ w, stageProjection (novikovDegree F) ωF degx pos n (degreewiseCompletionOf qF w
      (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w)) =
      ∑ d ∈ (r.val.finite_lt (n + 1 : ℝ)).toFinset with novikovDegree F d = w,
        r.val.coeff d • Ideal.Quotient.mk (filtration ωF degx pos n)
          (polyMonomial (effectiveNumericalCurveClasses F.over.hom) degx 0 d) := by
    intro w
    rw [stageProjection_of (novikovDegree F) ωF degx pos n w _
      (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n) (by
        rw [qrrNovikovExtensionPiece_val]
        exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ _ _ n _),
      qrrNovikovTruncPoly_val]
    refine (map_sum (Ideal.Quotient.mkₐ ℂ (filtration ωF degx pos n)) _ _).trans ?_
    exact Finset.sum_congr (by congr) fun d _ =>
      map_smul (Ideal.Quotient.mkₐ ℂ (filtration ωF degx pos n)) _ _
  have hE : qrrNovikovExtension F 𝒜 h𝒜 pos degx r = ∑ w ∈ hfin.toFinset,
      degreewiseCompletionOf qF w (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w) := by
    rw [qrrNovikovExtension_apply, qrrNovikovExtensionFun_def]
  rw [hE, map_sum, Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_fiberwise_of_maps_to]
  · refine Finset.sum_subset (fun d hd => ?_) fun d hd hd' => ?_
    · rw [Set.Finite.mem_toFinset] at hd ⊢
      exact hd.2
    · rw [Set.Finite.mem_toFinset] at hd hd'
      have h0 : r.val.coeff d = 0 := by
        by_contra h
        exact hd' ⟨h, hd⟩
      rw [h0, zero_smul]
  · intro d hd
    rw [Set.Finite.mem_toFinset] at hd ⊢
    exact ⟨d, TauCeti.NovikovSeries.mem_support.mpr hd.1, rfl⟩

end HodgeAtoms.QRR
