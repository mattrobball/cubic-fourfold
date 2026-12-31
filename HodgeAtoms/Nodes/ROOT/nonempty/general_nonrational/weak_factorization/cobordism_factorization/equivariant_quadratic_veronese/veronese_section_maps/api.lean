module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory DirectSum
  TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra

namespace HodgeAtoms

universe u

/-- The first Veronese section map sends a homogeneous section of degree `k` to the
same section in degree `d * k` of the graded sections of `A`. -/
theorem veroneseSectionMaps_fst_of {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X)
    (d : ℕ) [NeZero d] (U : X.Opens) (k : ℕ)
    (x : Γ((veroneseGradedAlgebra A d).obj.X k, U)) :
    ((veroneseSectionMaps A d).1 U).toRingHom.toFun
        (DirectSum.of (fun j ↦ Γ((veroneseGradedAlgebra A d).obj.X j, U)) k x) =
      ⟨DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)
        ((eqToHom (CommMon.veronese_X A.obj d k)).app U x),
       mem_veronese_of_mem (A.obj.of_mem_gradedSectionsGrading (d * k) _)⟩ := by
  unfold veroneseSectionMaps
  dsimp only
  exact DirectSum.toSemiring_of _ _ _ _ _

/-- The second Veronese section map sends a homogeneous section of degree `k` of the
Veronese subalgebra to the section of the Veronese algebra obtained by transporting
its degree `d * k` component back to degree `k`. -/
theorem veroneseSectionMaps_snd_of {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X)
    (d : ℕ) [NeZero d] (U : X.Opens) (k : ℕ)
    (z : veroneseGrading (A.obj.gradedSectionsGrading U) d k) :
    ((veroneseSectionMaps A d).2 U).toRingHom.toFun z.1 =
      DirectSum.of (fun j ↦ Γ((veroneseGradedAlgebra A d).obj.X j, U)) k
        ((eqToHom (CommMon.veronese_X A.obj d k).symm).app U
          ((z.1.1 : ⨁ n, Γ(A.obj.X n, U)) (d * k))) := by
  unfold veroneseSectionMaps
  dsimp only
  simp only [RingHom.toFun_eq_coe, RingHom.comp_apply]
  have hdecomp :
      (DirectSum.decomposeRingEquiv (veroneseGrading (A.obj.gradedSectionsGrading U) d)).toRingHom
          z.1 =
        DirectSum.of (fun k ↦ veroneseGrading (A.obj.gradedSectionsGrading U) d k) k z :=
    DirectSum.decompose_of_mem _ z.2
  rw [hdecomp]
  exact DirectSum.toSemiring_of _ _ _ _ _

end HodgeAtoms
