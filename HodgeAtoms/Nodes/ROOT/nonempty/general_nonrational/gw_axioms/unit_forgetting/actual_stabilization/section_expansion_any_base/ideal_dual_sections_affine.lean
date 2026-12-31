module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.AffineSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.dual_section

public section

open CategoryTheory Opposite MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On an affine scheme a section of the dual of an ideal sheaf is a functional on the
ideal of global sections. The comparison evaluates at the terminal object of the slice.
This also applies to the ideal of a section passing through a node. -/
theorem idealDualSections_affine {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    ∃ e : Γ((ihom I.sheaf).obj (𝟙_ X.Modules), ⊤) ≃ₗ[Γ(X, ⊤)]
        (I.sections ⊤ →ₗ[Γ(X, ⊤)] Γ(X, ⊤)),
      ∀ s x, e s x = ((I.sheaf.ihomObjEquiv (𝟙_ X.Modules) ⊤ s).val.app
        (op (Over.mk (𝟙 (⊤ : X.Opens))))) ((I.sheafSectionsEquiv ⊤).symm x) := by
  let O := 𝟙_ X.Modules
  let H := (ihom I.sheaf).obj O
  let E := I.sheafSectionsEquiv ⊤
  let q : Γ(H, ⊤) →ₗ[Γ(X, ⊤)] (I.sections ⊤ →ₗ[Γ(X, ⊤)] Γ(X, ⊤)) :=
    { toFun := fun s =>
        { toFun := fun x => (I.sheaf.ihomObjEquiv O ⊤ s).val.app
            (op (Over.mk (𝟙 (⊤ : X.Opens)))) (E.symm x)
          map_add' := fun x y => by
            erw [map_add, map_add]
            rfl
          map_smul' := fun r x => by
            rw [map_smul]
            exact ((I.sheaf.ihomObjEquiv O ⊤ s).val.app
              (op (Over.mk (𝟙 (⊤ : X.Opens))))).hom.map_smul r _ }
      map_add' := by
        intro a b
        ext x
        exact SheafOfModules.ihomObjEquiv_add_app (R := X.sheaf) I.sheaf O
          ⊤ a b (𝟙 _) (E.symm x)
      map_smul' := by
        intro r a
        ext x
        have h := SheafOfModules.ihomObjEquiv_smul_app (R := X.sheaf) I.sheaf O
          ⊤ r a (𝟙 _) (E.symm x)
        erw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h
        exact h }
  let c : (I.sheaf ⟶ O) ≃ Γ(H, ⊤) :=
    (Iso.homCongr (ρ_ I.sheaf).symm (Iso.refl O)).trans
      (((ihom.adjunction I.sheaf).homEquiv O O).trans (Scheme.Modules.unitHomEquivTop H))
  let d : (I.sheaf ⟶ O) ≃ (I.sections ⊤ →ₗ[Γ(X, ⊤)] Γ(X, ⊤)) :=
    (Equiv.ofBijective _ (Stacks.Algebraization.sectionsTop_bijective I.sheaf O)).trans
      (LinearEquiv.arrowCongr E (LinearEquiv.refl Γ(X, ⊤) Γ(X, ⊤))).toEquiv
  have hq : ⇑q = c.symm.trans d := by
    funext s
    obtain ⟨f, rfl⟩ := c.surjective s
    change q (c f) = d (c.symm (c f))
    rw [c.symm_apply_apply]
    have hc : c f = (I.sheaf.ihomObjEquiv O ⊤).symm (SheafOfModules.Hom.over f ⊤) := by
      change Scheme.Modules.unitHomEquivTop H (curry (C := X.Modules) (((ρ_ I.sheaf).hom ≫ f) ≫ 𝟙 O)) = _
      rw [Category.comp_id, HodgeAtoms.curry_rightUnitor_eq_unitHomEquivTop_symm]
      exact Equiv.apply_symm_apply _ _
    ext x
    change ((I.sheaf.ihomObjEquiv O ⊤ (c f)).val.app
      (op (Over.mk (𝟙 (⊤ : X.Opens))))) (E.symm x) = _
    rw [hc]
    erw [Equiv.apply_symm_apply]
    rfl
  have hbij : Function.Bijective q := hq.symm ▸ (c.symm.trans d).bijective
  exact ⟨LinearEquiv.ofBijective q hbij, fun _ _ => rfl⟩

end HodgeAtoms.Stack
