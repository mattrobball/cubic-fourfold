module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inverse affine symmetric-algebra sections comparison in degree one sends the
degree-one component of a section to its generator. -/
@[blueprint "graded_symmetric_algebra_sections_equiv_symm_of_one"]
theorem gradedSymmetricAlgebraSectionsEquiv_symm_of_one {S : Scheme.{u}}
    (E : QuasicoherentSheaf S) (W : S.affineOpens) (t : Γ(E.obj, W.1)) :
    (gradedSymmetricAlgebraSectionsEquiv E W.2).symm
        (DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso E).inv.app W.1 t)) =
      SymmetricAlgebra.ι Γ(S, W.1) ((Scheme.Modules.sectionsFunctor W.1).obj E.obj) t := by
  have hof := gradedSymmetricAlgebraSectionsEquiv_symm_of (F := E) (U := W.1) W.2 1
    ((gradedSymmetricAlgebraXOneIso E).inv.app W.1 t)
  rw [hof, gradedSymmetricAlgebraXOneIso_inv]
  set_option backward.isDefEq.respectTransparency false in
  have hS : (Scheme.Modules.symmetricPowerSectionsIso E.obj W.2 1).hom
        ⟨SymmetricAlgebra.ι Γ(S, W.1) Γ(E.obj, W.1) t,
          TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ t⟩ =
      Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj)
        W.1 t := by
    rw [Scheme.Modules.symmetricPowerSectionsIso_hom_apply]
    apply_fun (Scheme.Modules.Hom.app
      ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj) W.1)
    · simp only [Scheme.Modules.Hom.app_apply, SheafOfModules.symmetricPowerOneIso_hom_app,
        SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
      have hiso : ∀ {M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)}
          (e : M ≅ N) (y : Γ(N, W.1)),
          e.hom.val.app (Opposite.op W.1) (e.inv.val.app (Opposite.op W.1) y) = y := by
        intro M N e y
        have h := congrArg (fun φ : N ⟶ N => φ.val.app (Opposite.op W.1) y) e.inv_hom_id
        simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ConcreteCategory.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app,
          ConcreteCategory.id_apply] using h
      rw [hiso (SheafOfModules.symmetricPowerIso 1 E.obj) _]
      set_option backward.isDefEq.respectTransparency false in
      have hunit := congrArg
        (fun φ : (PresheafOfModulesOfCommRing.symmetricPower 1).obj E.obj.val ⟶ E.obj.val =>
          φ.app (Opposite.op W.1)
            ⟨SymmetricAlgebra.ι Γ(S, W.1) Γ(E.obj, W.1) t,
              TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(S, W.1) Γ(E.obj, W.1) t⟩)
        (TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
          (R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf) (M := E.obj)
          (P := (PresheafOfModulesOfCommRing.symmetricPower 1).obj E.obj.val)
          ((PresheafOfModulesOfCommRing.symmetricPowerOneIso S.sheaf.obj).hom.app E.obj.val))
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ConcreteCategory.comp_apply] at hunit
      erw [hunit]
      have hg : ((PresheafOfModulesOfCommRing.symmetricPowerOneIso S.sheaf.obj).hom.app
            E.obj.val).app (Opposite.op W.1)
          ⟨SymmetricAlgebra.ι Γ(S, W.1) Γ(E.obj, W.1) t,
            TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(S, W.1) Γ(E.obj, W.1) t⟩ = t := by
        rw [PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app]
        apply SymmetricAlgebra.ι_injective Γ(S, W.1) Γ(E.obj, W.1)
        erw [ModuleCat.symmetricPower.ι_iso₁_hom_apply]
      erw [hg]
      have hhom : ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj).val =
          (SheafOfModules.symmetricPowerIso 1 E.obj).hom.val ≫
          ((PresheafOfModules.sheafification
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj)).map
            ((PresheafOfModulesOfCommRing.symmetricPowerOneIso S.sheaf.obj).hom.app
              E.obj.val)).val ≫
          (TauCeti.SheafOfModules.sheafificationIso
            (TauCeti.SheafOfModules.ringCatSheaf S.sheaf) E.obj).hom.val := by
        have h := congrArg
          (fun φ : (SheafOfModules.symmetricPower S.sheaf 1).obj E.obj ⟶ E.obj => φ.val)
          (SheafOfModules.symmetricPowerOneIso_hom_app E.obj)
        simpa only [SheafOfModules.comp_val] using h
      have hι : (SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj ≫
          (SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj = 𝟙 E.obj := by
        have h := ((SheafOfModules.symmetricPowerOneIso S.sheaf).app E.obj).inv_hom_id
        simp only [Iso.app_inv, Iso.app_hom] at h
        exact h
      have htotal : ((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj).val ≫
          (SheafOfModules.symmetricPowerIso 1 E.obj).hom.val ≫
          ((PresheafOfModules.sheafification
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj)).map
            ((PresheafOfModulesOfCommRing.symmetricPowerOneIso S.sheaf.obj).hom.app
              E.obj.val)).val ≫
          (TauCeti.SheafOfModules.sheafificationIso
            (TauCeti.SheafOfModules.ringCatSheaf S.sheaf) E.obj).hom.val =
          𝟙 E.obj.val := by
        calc ((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj).val ≫
              (SheafOfModules.symmetricPowerIso 1 E.obj).hom.val ≫
              ((PresheafOfModules.sheafification
                  (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj)).map
                ((PresheafOfModulesOfCommRing.symmetricPowerOneIso S.sheaf.obj).hom.app
                  E.obj.val)).val ≫
              (TauCeti.SheafOfModules.sheafificationIso
                (TauCeti.SheafOfModules.ringCatSheaf S.sheaf) E.obj).hom.val =
            (((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj ≫
              (SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj)).val := by
              simp only [SheafOfModules.comp_val, hhom, Category.assoc]
             _ = 𝟙 E.obj.val := by
              simp only [hι, SheafOfModules.id_val]
      have hR := congrArg
        (fun φ : E.obj.val ⟶ E.obj.val => φ.app (Opposite.op W.1) t) htotal
      simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
        PresheafOfModules.id_app, ConcreteCategory.id_apply] at hR
      exact hR.symm
    · have hfun : ∀ s, Scheme.Modules.Hom.app
          ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj) W.1 s =
          ((Scheme.Modules.sectionsFunctor W.1).map
            ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj)) s := by
        intro s
        rw [Scheme.Modules.sectionsFunctor_map]
        exact Scheme.Modules.Hom.app_apply _ _ _
      have hbi := (ConcreteCategory.bijective_of_isIso
        ((Scheme.Modules.sectionsFunctor W.1).map
          ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj))).1
      have hfun' : ⇑(Scheme.Modules.Hom.app
            ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj) W.1) =
          ⇑((Scheme.Modules.sectionsFunctor W.1).map
            ((SheafOfModules.symmetricPowerOneIso S.sheaf).hom.app E.obj)) :=
        funext hfun
      rw [hfun']
      exact hbi
  have hmor : (((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm) ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1)) =
      (SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj := by
    simp [Category.assoc]
  have hstep : ((Scheme.Modules.sectionsFunctor W.1).map
        (eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1)))
      (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm) W.1 t) =
      Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj)
        W.1 t := by
    rw [Scheme.Modules.sectionsFunctor_map, Scheme.Modules.Hom.app_apply,
      Scheme.Modules.Hom.app_apply]
    show (eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1)).val.app (Opposite.op W.1)
        ((eqToHom (gradedSymmetricAlgebra_obj_obj_X E 1).symm).val.app (Opposite.op W.1)
          (((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj).val.app
            (Opposite.op W.1) t)) =
      (((SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E.obj).val.app
        (Opposite.op W.1)) t
    have h2 := congrArg
      (fun φ : E.obj ⟶ (SheafOfModules.symmetricPower S.sheaf 1).obj E.obj =>
        φ.val.app (Opposite.op W.1) t) hmor
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ConcreteCategory.comp_apply] at h2
    exact h2
  erw [hstep, ← hS]
  exact congrArg Subtype.val (Iso.hom_inv_id_apply
    (Scheme.Modules.symmetricPowerSectionsIso E.obj W.2 1)
    ⟨SymmetricAlgebra.ι Γ(S, W.1) Γ(E.obj, W.1) t,
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ t⟩)

end HodgeAtoms.Stack
