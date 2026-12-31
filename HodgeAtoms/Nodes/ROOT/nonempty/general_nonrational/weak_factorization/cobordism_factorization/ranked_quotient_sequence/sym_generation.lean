module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Over an affine open, the basic opens of degree-one elements cover the `Proj` of the
sections of a symmetric algebra. -/
@[blueprint "HodgeAtoms.iSup_basicOpen_gradedSymmetricAlgebra_eq_top"]
theorem iSup_basicOpen_gradedSymmetricAlgebra_eq_top {Y : Scheme.{0}} (D : QuasicoherentSheaf Y)
    (U : Y.Opens) (hU : IsAffineOpen U) :
    ⨆ f : ((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading U 1,
      Proj.basicOpen (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading U) f = ⊤ :=
  Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
    (CommMon.isGeneratedInDegreeOne_iff.1
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra D) U hU)

/-- A symmetric algebra of a sheaf with finitely generated sections on a locally Noetherian
scheme is, near every point, finitely generated in degree one over a Noetherian degree zero. -/
@[blueprint "HodgeAtoms.exists_noetherian_degreeOne_generators_gradedSymmetricAlgebra"]
theorem exists_noetherian_degreeOne_generators_gradedSymmetricAlgebra {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (D : QuasicoherentSheaf Y)
    (hfin : ∀ U : Y.Opens, IsAffineOpen U →
      Module.Finite Γ(Y, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj)) (y : Y) :
    ∃ U : Y.AffineZariskiSite, y ∈ U.toOpens ∧
      IsNoetherianRing (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading U.toOpens 0) ∧
      ∃ (k : ℕ) (x : Fin k →
          DirectSum ℕ fun d => Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, U.toOpens)),
        (∀ j, x j ∈ ((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading U.toOpens 1) ∧
        Algebra.adjoin
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading U.toOpens 0)
          (Set.range x) = ⊤ := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := ⊤)
    (by trivial)
  refine ⟨⟨U, hU⟩, hy, ?_⟩
  let A := ((gradedSymmetricAlgebra Y).obj D).obj
  let e := gradedSymmetricAlgebraSectionsEquiv D hU
  have hNoeth : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have h0 : ∀ r : Γ(Y, U),
      algebraMap Γ(Y, U) (DirectSum ℕ fun d => Γ(A.X d, U)) r ∈ A.gradedSectionsGrading U 0 :=
    fun r => SetLike.algebraMap_mem_graded (A.gradedSectionsGrading U) r
  let ρ : Γ(Y, U) →+* A.gradedSectionsGrading U 0 :=
    (algebraMap Γ(Y, U) (DirectSum ℕ fun d => Γ(A.X d, U))).codRestrict
      (SetLike.GradeZero.subsemiring (A.gradedSectionsGrading U)) h0
  have hρ : Function.Surjective ρ := by
    rintro ⟨z, hz⟩
    have h1 := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D hU 0 (e.symm z)).1
      (by rw [e.apply_symm_apply]; exact hz)
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero, Submodule.mem_one] at h1
    obtain ⟨r, hr⟩ := h1
    refine ⟨r, Subtype.ext ?_⟩
    change algebraMap Γ(Y, U) (DirectSum ℕ fun d => Γ(A.X d, U)) r = z
    refine (e.commutes r).symm.trans ?_
    exact (congrArg e hr).trans (e.apply_symm_apply z)
  refine ⟨isNoetherianRing_of_surjective _ _ ρ hρ, ?_⟩
  have := hfin U hU
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := Γ(Y, U))
    (M := (Scheme.Modules.sectionsFunctor U).obj D.obj)
  let ι := SymmetricAlgebra.ι Γ(Y, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj)
  let f := e.toLinearMap.comp ι
  have hmem : ∀ j, e (ι (v j)) ∈ A.gradedSectionsGrading U 1 := fun j =>
    (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D hU 1 _).2
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ (v j))
  refine ⟨k, fun j => e (ι (v j)), hmem, ?_⟩
  have h1 : (A.gradedSectionsGrading U 1 : Set (DirectSum ℕ fun d => Γ(A.X d, U))) ⊆
      Submodule.span Γ(Y, U) (Set.range fun j => e (ι (v j))) := by
    intro z hz
    have h2 := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D hU 1 (e.symm z)).1
      (by rw [e.apply_symm_apply]; exact hz)
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one] at h2
    obtain ⟨m, hm⟩ := h2
    have h3 : f m ∈ Submodule.map f (Submodule.span Γ(Y, U) (Set.range v)) :=
      Submodule.mem_map_of_mem (hv ▸ Submodule.mem_top)
    rw [Submodule.map_span, ← Set.range_comp] at h3
    have h4 : f m = z := (congrArg e hm).trans (e.apply_symm_apply z)
    exact h4 ▸ h3
  have h5 : Algebra.adjoin Γ(Y, U) (Set.range fun j => e (ι (v j))) = ⊤ := by
    refine top_unique ?_
    rw [← adjoin_gradedSectionsGrading_one_gradedSymmetricAlgebra_eq_top D hU]
    exact Algebra.adjoin_le (h1.trans (Algebra.span_le_adjoin _ _))
  refine top_unique fun z _ => ?_
  have hz : z ∈ Algebra.adjoin Γ(Y, U) (Set.range fun j => e (ι (v j))) := h5 ▸ trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact Subalgebra.algebraMap_mem _ (ρ r)
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)

end HodgeAtoms
