module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_dual_sections_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_transport

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MonoidalCategory MonoidalClosed Opposite

/-- On an affine scheme, finite presentation of the module dual of an ideal
gives finite presentation of its sheaf dual. -/
theorem idealDualSpec_isFinitePresentation {R : CommRingCat.{u}}
    (I : (Spec R).IdealSheafData) [I.sheaf.IsFinitePresentation]
    (h : Module.FinitePresentation R
      (↥((I.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom) →ₗ[R] R)) :
    ((ihom I.sheaf).obj (𝟙_ (Spec R).Modules)).IsFinitePresentation := by
  let M := (ihom I.sheaf).obj (𝟙_ (Spec R).Modules)
  let S := Γ(Spec R, ⊤)
  let e : R ≃+* S := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.of_ringEquiv_symm e
  let J := I.sections ⊤
  obtain ⟨c, _⟩ := idealDualSections_affine I
  obtain ⟨E, _⟩ := expansionModule_semilinearEquiv (e : R →+* S) J ⊤
  rw [Ideal.comap_top] at E
  let L := (expansionModule_top_equiv S J).trans c.symm
  let F : expansionModule R (J.comap (e : R →+* S)) ⊤ ≃ₗ[R] Γ(M, ⊤) :=
    { toEquiv := E.toEquiv.trans L.toEquiv
      map_add' := fun x y => by
        change L (E (x + y)) = L (E x) + L (E y)
        rw [map_add, map_add]
      map_smul' := fun r x => by
        change L (E (r • x)) = r • (L (E x) : Γ(M, ⊤))
        rw [E.map_smulₛₗ, L.map_smul, Scheme.Modules.smul_Spec_def,
          Subsingleton.elim (⊤ : (Spec R).Opens).leTop (𝟙 ⊤), op_id,
          CategoryTheory.Functor.map_id, CommRingCat.id_apply]
        rfl }
  have h₁ := (expansionModule_top_equiv R (J.comap (e : R →+* S))).finitePresentation_iff.mpr h
  have h₂ : Module.FinitePresentation R (moduleSpecΓFunctor.obj M) :=
    F.finitePresentation_iff.mp h₁
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    (asIso (C := (Spec R).Modules) M.fromTildeΓ) ((ModuleCat.isFinitePresentation_tilde_iff
      (moduleSpecΓFunctor.obj M)).mpr h₂)

end HodgeAtoms.Stack
