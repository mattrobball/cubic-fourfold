module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api

@[expose] public section

open AlgebraicGeometry DirectSum TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Identifying either graded ring of Veronese sections with the other and returning
gives the identity, by the two component identifications. -/
@[blueprint "veronese_section_maps_inverse"]
theorem veroneseSectionMaps_inverse {X : Scheme} (A : GradedQuasicoherentAlgebra X)
    (d : ℕ) [NeZero d] (U : X.Opens) :
    let maps := veroneseSectionMaps A d
    let toVeronese := (maps.1 U).toRingHom.toFun
    let fromVeronese := (maps.2 U).toRingHom.toFun
    Function.RightInverse toVeronese fromVeronese ∧
      Function.LeftInverse toVeronese fromVeronese := by
  show Function.RightInverse ((veroneseSectionMaps A d).1 U).toRingHom.toFun
      ((veroneseSectionMaps A d).2 U).toRingHom.toFun ∧
    Function.LeftInverse ((veroneseSectionMaps A d).1 U).toRingHom.toFun
      ((veroneseSectionMaps A d).2 U).toRingHom.toFun
  have hsymm_eq : ∀ w : ⨁ k, TauCeti.GradedAlgebra.veroneseGrading
        (A.obj.gradedSectionsGrading U) d k,
      (DirectSum.decompose (TauCeti.GradedAlgebra.veroneseGrading
          (A.obj.gradedSectionsGrading U) d)).symm w =
        DirectSum.coeAddMonoidHom (TauCeti.GradedAlgebra.veroneseGrading
          (A.obj.gradedSectionsGrading U) d) w := fun w ↦ rfl
  have key : ∀ w : ⨁ k, TauCeti.GradedAlgebra.veroneseGrading
        (A.obj.gradedSectionsGrading U) d k,
      ((veroneseSectionMaps A d).1 U).toRingHom.toFun
          (((veroneseSectionMaps A d).2 U).toRingHom.toFun
            ((DirectSum.decompose (TauCeti.GradedAlgebra.veroneseGrading
              (A.obj.gradedSectionsGrading U) d)).symm w)) =
        (DirectSum.decompose (TauCeti.GradedAlgebra.veroneseGrading
          (A.obj.gradedSectionsGrading U) d)).symm w := by
    intro w
    induction w using DirectSum.induction_on with
    | zero =>
      simp only [RingHom.toFun_eq_coe]
      rw [hsymm_eq]
      simp only [map_zero]
    | of k z =>
      rw [DirectSum.decompose_symm_of, veroneseSectionMaps_snd_of]
      erw [veroneseSectionMaps_fst_of, Scheme.Modules.eqToHom_app_eqToHom_symm_app]
      apply Subtype.ext
      show DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)
          ((z.1.1 : ⨁ n, Γ(A.obj.X n, U)) (d * k)) = z.1.1
      have hzmem : (z.1.1 : ⨁ n, Γ(A.obj.X n, U)) ∈
          A.obj.gradedSectionsGrading U (d * k) :=
        TauCeti.GradedAlgebra.mem_veroneseGrading.mp z.2
      obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hzmem
      rw [← ha, DirectSum.of_eq_same]
    | add w₁ w₂ ih₁ ih₂ =>
      simp only [RingHom.toFun_eq_coe] at ih₁ ih₂ ⊢
      rw [hsymm_eq] at ih₁ ih₂ ⊢
      simp only [map_add, ih₁, ih₂]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => simp only [RingHom.toFun_eq_coe, map_zero]
    | of k a =>
      erw [veroneseSectionMaps_fst_of]
      have hz : (⟨DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)
            ((CategoryTheory.eqToHom (CategoryTheory.CommMon.veronese_X A.obj d k)).app U a),
          TauCeti.GradedAlgebra.mem_veronese_of_mem
            (A.obj.of_mem_gradedSectionsGrading (d * k) _)⟩ :
          TauCeti.GradedAlgebra.veronese (A.obj.gradedSectionsGrading U) d) ∈
          TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading U) d k :=
        TauCeti.GradedAlgebra.mem_veroneseGrading.mpr
          (A.obj.of_mem_gradedSectionsGrading (d * k) _)
      have h2 := veroneseSectionMaps_snd_of A d U k
        ⟨⟨DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)
            ((CategoryTheory.eqToHom (CategoryTheory.CommMon.veronese_X A.obj d k)).app U a),
          TauCeti.GradedAlgebra.mem_veronese_of_mem
            (A.obj.of_mem_gradedSectionsGrading (d * k) _)⟩, hz⟩
      dsimp only at h2
      rw [DirectSum.of_eq_same] at h2
      exact h2.trans (congrArg _ (Scheme.Modules.eqToHom_app_eqToHom_symm_app
        (CategoryTheory.CommMon.veronese_X A.obj d k).symm U a))
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [RingHom.toFun_eq_coe] at ih₁ ih₂ ⊢
      simp only [map_add, ih₁, ih₂]
  · simpa only [Equiv.symm_apply_apply] using key (DirectSum.decompose _ y)

end HodgeAtoms
