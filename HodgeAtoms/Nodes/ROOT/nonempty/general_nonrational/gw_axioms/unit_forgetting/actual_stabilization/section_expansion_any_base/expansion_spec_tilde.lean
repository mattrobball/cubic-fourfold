module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_transport

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Opposite

/-- On a spectrum, any presentation of the algebraic expansion module
gives the same presentation of the expansion sheaf by sheafification. -/
theorem expansionSheaf_specTilde {R : CommRingCat.{u}}
    (I J : (Spec R).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    {M : Type u} [AddCommGroup M] [Module R M]
    (c : M ≃ₗ[R] expansionModule R
      ((I.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom)
      ((J.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom)) :
    Nonempty (tilde (ModuleCat.of R M) ≅ expansionSheaf (Spec R) I J) := by
  let K := expansionSheaf (Spec R) I J
  let S := Γ(Spec R, ⊤)
  let e : R ≃+* S := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.of_ringEquiv_symm e
  obtain ⟨T, _⟩ := expansionModule_semilinearEquiv (e : R →+* S) (I.sections ⊤) (J.sections ⊤)
  obtain ⟨_, _, L, _⟩ := expansionSheafSections_affine I J
  let E : M ≃ₛₗ[(e : R →+* S)] expansionModule S (I.sections ⊤) (J.sections ⊤) :=
    c.trans T
  let F : M ≃ₗ[R] Γ(K, ⊤) :=
    { toEquiv := E.toEquiv.trans L.toEquiv
      map_add' := fun x y => by
        change L (E (x + y)) = L (E x) + L (E y)
        rw [map_add, map_add]
      map_smul' := fun r x => by
        change L (E (r • x)) = r • (L (E x) : Γ(K, ⊤))
        rw [E.map_smulₛₗ, L.map_smul, Scheme.Modules.smul_Spec_def,
          Subsingleton.elim (⊤ : (Spec R).Opens).leTop (𝟙 ⊤), op_id,
          CategoryTheory.Functor.map_id, CommRingCat.id_apply]
        rfl }
  let a : ModuleCat.of R M ≅ moduleSpecΓFunctor.obj K := F.toModuleIso
  have hK : K.IsQuasicoherent := expansionSheaf_isQuasicoherent (Spec R) I J
  haveI : IsIso K.fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ K).mp hK
  have h := asIso (C := (Spec R).Modules) K.fromTildeΓ
  exact ⟨(tilde.functor R).mapIso a ≪≫ h⟩

end HodgeAtoms.Stack
