module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle.affine_projective_bundle_chart_of_linear_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType

public section
open AlgebraicGeometry CategoryTheory
universe u
namespace HodgeAtoms

/-- A global free trivialization reduces local smoothness of the projective bundle to the affine free-module case. -/
@[blueprint "projective_bundle_free_smooth_local"]
theorem projectiveBundle_free_smooth_local {Z : Scheme.{u}} (F : Z.Modules)
    [F.IsQuasicoherent] (r : ℕ) (hr : 1 ≤ r)
    (h : Nonempty (F ≅ SheafOfModules.free (ULift.{u} (Fin r))))
    (haffine : ∀ (R : Type u) [CommRing R],
      SmoothOfRelativeDimension (r - 1)
        (AlgebraicGeometry.affineProjectiveBundle.π R (ULift.{u} (Fin r) → R))) :
    ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      SmoothOfRelativeDimension (r - 1)
        ((Scheme.Modules.restrictFunctor U.ι).obj F).projectiveBundleπ := by
  obtain ⟨e⟩ := h
  intro z
  obtain ⟨U, hUaff, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := z) (U := (⊤ : Z.Opens)) (by trivial)
  refine ⟨U, hzU, ?_⟩
  haveI : IsAffine (U : Scheme.{u}) := hUaff
  set G := (Scheme.Modules.restrictFunctor U.ι).obj F with hGdef
  haveI : G.IsQuasicoherent := inferInstance
  have hG : G ≅ SheafOfModules.free (ULift.{u} (Fin r)) :=
    (Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫
      AlgebraicGeometry.Scheme.Modules.restrictFreeIso U.ι (ULift.{u} (Fin r))
  have h1 : SmoothOfRelativeDimension (r - 1) G.projectiveBundleπ := by
    let X : Scheme.{u} := (U : Scheme.{u})
    have eSec : Γ(G, (⊤ : X.Opens)) ≃ₗ[Γ(X, (⊤ : X.Opens))]
        (ULift.{u} (Fin r) → Γ(X, (⊤ : X.Opens))) :=
      ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).mapIso hG).toLinearEquiv.trans
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsLinearEquiv
          (ULift.{u} (Fin r)) (⊤ : X.Opens))
    obtain ⟨φ, hφ, -⟩ :=
      HodgeAtoms.affine_projective_bundle_chart_of_linear_equiv eSec
    have hAffN := haffine Γ(X, (⊤ : X.Opens))
    have hAffM : SmoothOfRelativeDimension (r - 1)
        (AlgebraicGeometry.affineProjectiveBundle.π
          Γ(X, (⊤ : X.Opens)) Γ(G, (⊤ : X.Opens))) := by
      letI : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension (r - 1)) :=
        HasRingHomProperty.instIsZariskiLocalAtTarget
          (P := @SmoothOfRelativeDimension (r - 1))
      letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (r - 1)) :=
        (show IsZariskiLocalAtTarget (@SmoothOfRelativeDimension (r - 1)) from
          inferInstance).toRespects
      let α : Arrow.mk (AlgebraicGeometry.affineProjectiveBundle.π
            Γ(X, (⊤ : X.Opens)) Γ(G, (⊤ : X.Opens))) ≅
          Arrow.mk (AlgebraicGeometry.affineProjectiveBundle.π
            Γ(X, (⊤ : X.Opens)) (ULift.{u} (Fin r) → Γ(X, (⊤ : X.Opens)))) :=
        Arrow.isoMk φ (Iso.refl _) hφ
      exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension (r - 1)) α).mpr hAffN
    haveI : IsAffine X := inferInstance
    let V : X.affineOpens := ⟨(⊤ : X.Opens), isAffineOpen_top X⟩
    haveI : IsIso (CategoryTheory.Limits.colimit.ι ((projectiveBundleGluingData G).functor) V) :=
      HodgeAtoms.projectiveBundle_topChart_isIso X G
    have h1smooth : SmoothOfRelativeDimension (r - 1) G.projectiveBundleπ := by
      have hIso : IsIso (CategoryTheory.Limits.colimit.ι ((projectiveBundleGluingData G).functor) V) :=
        HodgeAtoms.projectiveBundle_topChart_isIso X G
      haveI := hIso
      letI : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension (r - 1)) :=
        HasRingHomProperty.instIsZariskiLocalAtTarget
          (P := @SmoothOfRelativeDimension (r - 1))
      letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (r - 1)) :=
        (show IsZariskiLocalAtTarget (@SmoothOfRelativeDimension (r - 1)) from
          inferInstance).toRespects
      have hNat : SmoothOfRelativeDimension (r - 1)
          ((projectiveBundleGluingData G).natTrans.app V) := by
        have htop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
        let β : Arrow.mk (AlgebraicGeometry.affineProjectiveBundle.π
              Γ(X, (⊤ : X.Opens)) Γ(G, (⊤ : X.Opens))) ≅
            Arrow.mk ((projectiveBundleGluingData G).natTrans.app V) :=
          Arrow.isoMk (Iso.refl _) (htop.isoSpec.symm) (by rfl)
        exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension (r - 1))
          β).mp hAffM
      have h₁ := (projectiveBundleGluingData G).isPullback_natTrans_ι_toBase V
      let α : Arrow.mk ((projectiveBundleGluingData G).natTrans.app V) ≅
          Arrow.mk G.projectiveBundleπ :=
        Arrow.isoMk (@asIso _ _ _ _ (CategoryTheory.Limits.colimit.ι
          ((projectiveBundleGluingData G).functor) V) hIso) (X.topIso)
          (by
            have hw := h₁.w
            rw [Scheme.topIso_hom] at *
            exact hw.symm)
      exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension (r - 1))
        α).mp hNat
    exact h1smooth
  exact h1
end HodgeAtoms
