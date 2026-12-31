module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.affine_projection_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.biprod_lift_sections
import Mathlib.LinearAlgebra.Pi

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- A bundle of quotients of a sum of two trivial lines over an affine scheme
is the projective line over the original coefficient ring. -/
theorem projectiveBundle_twoUnits {R : Type u} [CommRing R]
    (E : (Spec (.of R)).Modules) [E.IsQuasicoherent]
    (h : E ≅ Scheme.Modules.unit (Spec (.of R)) ⊞ Scheme.Modules.unit (Spec (.of R))) :
    ∃ e : projectiveBundle (Spec (.of R)) E ≅ projectiveLine R,
      e.hom ≫ (projectiveLine R ↘ Spec (.of R)) =
        projectiveBundle.projection (Spec (.of R)) E := by
  let X := Spec (.of R)
  let A := Γ(X, ⊤)
  let O := Scheme.Modules.unit X
  obtain ⟨b, _⟩ := biprodLiftSections (⊤ : X.Opens) O O
  let c : Γ(E, ⊤) ≃ₗ[A] Γ(O ⊞ O, ⊤) :=
    ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).mapIso h).toLinearEquiv
  let e : (Fin 2 → A) ≃ₗ[A] Γ(E, ⊤) :=
    (LinearEquiv.piFinTwo A (fun _ => A)).trans (c.trans b).symm
  obtain ⟨i, hi⟩ := affineProjectionChart_of_equiv E e
  let : Algebra R A := (Scheme.ΓSpecIso (.of R)).inv.hom.toAlgebra
  have hpb : IsPullback (projectiveLine.baseChangeProjection R A)
      (projectiveLine A ↘ Spec (.of A)) (projectiveLine R ↘ Spec (.of R)) X.isoSpec.inv := by
    rw [Scheme.isoSpec_Spec_inv]
    exact projectiveLine.isPullback_baseChangeProjection R A
  have := hpb.isIso_fst_of_isIso
  refine ⟨i ≪≫ asIso (projectiveLine.baseChangeProjection R A), ?_⟩
  change (i.hom ≫ projectiveLine.baseChangeProjection R A) ≫ _ = _
  rw [Category.assoc, hpb.w, ← Category.assoc]
  change (i.hom ≫ TauCeti.SymmetricAlgebra.projToSpec A (Fin 2 → A)) ≫ X.isoSpec.inv = _
  rw [hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
