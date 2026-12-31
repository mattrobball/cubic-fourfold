module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_projective_embedding
public import Mathlib.Topology.Defs.Induced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding

@[expose] public section

namespace HodgeAtoms

noncomputable section

/-- The normalized Hermitian projector realizes projective complex points as a topological
embedding into the real vector space of Hermitian matrices. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_embedding_properties"]
theorem hermitianProjectiveEmbedding_isEmbedding (n : ℕ) :
    Topology.IsEmbedding (hermitianProjectiveEmbedding n) := by
  classical
  have hφcont :
      Continuous (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
        (n := n)) :=
    AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint
  have hφsurj :
      Function.Surjective
        (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
    AlgebraicGeometry.ComplexProjectiveSpace.surjective_projectivizationToComplexPoint
  have hφinj :
      Function.Injective
        (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
    HodgeAtoms.projectivization_injective n
  have hφ : Topology.IsClosedEmbedding
      (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
    hφcont.isClosedEmbedding hφinj
  have hφemb : Topology.IsEmbedding
      (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
    hφ.isEmbedding
  let e : Projectivization ℂ (AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n) ≃ₜ
      AlgebraicGeometry.ComplexPoint (CategoryTheory.Over.mk
        (ProjectiveSpace.toBase (Fin (n + 1)) (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))) :=
    hφemb.toHomeomorphOfSurjective hφsurj
  let idxEquiv :
      (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (n + 1)) ≃
        Fin (n + 1) × Fin (n + 1) × Bool :=
    { toFun := Sum.elim (fun p => (p.1, p.2, false)) (fun p => (p.1, p.2, true))
      invFun := fun q => if q.2.2 then Sum.inr (q.1, q.2.1) else Sum.inl (q.1, q.2.1)
      left_inv := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
      right_inv := by rintro ⟨i, j, b⟩; cases b <;> rfl }
  let toRealCoord :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →
        (Fin (n + 1) × Fin (n + 1) × Bool → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ => ℝ) idxEquiv ∘
      (TauCeti.complexToRealPi (Fin (n + 1) × Fin (n + 1))).toHomeomorph ∘
      Homeomorph.piCurry.symm
  have hHemb :
      Topology.IsEmbedding
        (toRealCoord ∘
          (Projectivization.hermitianProjector :
            Projectivization ℂ (Fin (n + 1) → ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
    ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) idxEquiv).isEmbedding.comp <|
      (TauCeti.complexToRealPi (Fin (n + 1) × Fin (n + 1))).toHomeomorph.isEmbedding.comp
        Homeomorph.piCurry.symm.isEmbedding).comp
      (Projectivization.isClosedEmbedding_hermitianProjector (ι := Fin (n + 1)) (𝕜 := ℂ)).isEmbedding
  have heq :
      hermitianProjectiveEmbedding n =
        (toRealCoord ∘
          (Projectivization.hermitianProjector :
            Projectivization ℂ (Fin (n + 1) → ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ∘
          ⇑e.symm := by
    funext p
    let v : {v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n // v ≠ 0} :=
      Function.surjInv
        (AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint (n := n)) p
    have hv : AlgebraicGeometry.ComplexProjectiveSpace.vectorToComplexPoint v.1 v.2 = p :=
      Function.rightInverse_surjInv
        (AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint (n := n)) p
    have hmk :
        AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (Projectivization.mk ℂ v.1 v.2) = p := by
      rw [AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
      exact hv
    have hsymm : e.symm p = Projectivization.mk ℂ v.1 v.2 :=
      hφinj (by
        calc AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (e.symm p) = p :=
              Homeomorph.apply_symm_apply e p
        _ = AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
              (Projectivization.mk ℂ v.1 v.2) := hmk.symm)
    have hdot :
        star v.1 ⬝ᵥ v.1 =
          ((∑ k : Fin (n + 1), Complex.normSq (v.1 k) : ℝ) : ℂ) := by
      simp [dotProduct, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    funext ⟨i, j, b⟩
    change hermitianProjectiveEmbedding n p (i, j, b) =
      toRealCoord (Projectivization.hermitianProjector (e.symm p)) (i, j, b)
    rw [hsymm, Projectivization.hermitianProjector_mk]
    cases b
    · have hrhs : toRealCoord (TauCeti.rankOneHermitianProjector v.1) (i, j, false) =
          (TauCeti.rankOneHermitianProjector v.1 i j).re :=
        (Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℝ) idxEquiv
          (TauCeti.complexToRealPi (Fin (n + 1) × Fin (n + 1))
            (Homeomorph.piCurry.symm (TauCeti.rankOneHermitianProjector v.1)))
          (Sum.inl (i, j))).trans (by
            rw [TauCeti.complexToRealPi_apply, Sum.elim_inl]
            rfl)
      rw [hrhs, TauCeti.rankOneHermitianProjector_apply, hdot]
      simp [hermitianProjectiveEmbedding, v]
    · have hrhs : toRealCoord (TauCeti.rankOneHermitianProjector v.1) (i, j, true) =
          (TauCeti.rankOneHermitianProjector v.1 i j).im :=
        (Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℝ) idxEquiv
          (TauCeti.complexToRealPi (Fin (n + 1) × Fin (n + 1))
            (Homeomorph.piCurry.symm (TauCeti.rankOneHermitianProjector v.1)))
          (Sum.inr (i, j))).trans (by
            rw [TauCeti.complexToRealPi_apply, Sum.elim_inr]
            rfl)
      rw [hrhs, TauCeti.rankOneHermitianProjector_apply, hdot]
      simp [hermitianProjectiveEmbedding, v]
  rw [heq]
  exact Topology.IsEmbedding.comp hHemb e.symm.isEmbedding

end

end HodgeAtoms
