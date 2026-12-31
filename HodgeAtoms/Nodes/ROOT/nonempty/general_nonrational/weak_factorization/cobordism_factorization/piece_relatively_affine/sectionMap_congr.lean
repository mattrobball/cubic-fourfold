module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedAdmissibleConnecting

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- Transport of `sectionMap` along an equality of degrees: the comparison of tensor
powers carries `sectionMap s` to `sectionMap t` whenever `s` and `t` have the same
underlying element. -/
theorem sectionMap_congr
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (W : Y.affineOpens) {m n : ℕ} (h : m = n)
    (s : A.obj.gradedSectionsGrading W.1 m) (t : A.obj.gradedSectionsGrading W.1 n)
    (hst : s.1 = t.1) :
    (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) h)).hom.app (p.left ⁻¹ᵁ W.1)
        (sectionMap W m s) =
      sectionMap W n t := by
  apply_fun (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) h)).inv.app
    (p.left ⁻¹ᵁ W.1) using (ConcreteCategory.bijective_of_isIso _).injective
  simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id,
    Hom.id_app, ConcreteCategory.id_apply]
  refine eq_of_heq ?_
  have hsub : HEq s t :=
    (Subtype.heq_iff_coe_eq (fun x => by rw [h])).mpr hst
  have hx : HEq (sectionMap W m s) (sectionMap W n t) := by
    congr <;> first | exact heq_of_eq h | exact hsub | rfl | rw [h]
  refine hx.trans ?_
  simp only [Scheme.Modules.Hom.app_apply, eqToIso.inv]
  exact (Stacks.SheafOfModules.DifferentialGradedModule.eqToHom_app_heq _ _ _).symm

/-- The tensor-power map of a morphism is compatible with the block decomposition of
tensor powers. -/
theorem tensorPowMap_addIso_hom {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (f : X ⟶ Y) :
    ∀ (m n : ℕ), (TauCeti.tensorPowAddIso X m n).hom ≫ TauCeti.tensorPowMap f (n + m) =
      (TauCeti.tensorPowMap f m ⊗ₘ TauCeti.tensorPowMap f n) ≫
        (TauCeti.tensorPowAddIso Y m n).hom := by
  intro m n
  induction m generalizing n with
  | zero => simp [TauCeti.tensorPowAddIso_zero, TauCeti.tensorPowMap_zero]
  | succ m ih =>
    have htm : TauCeti.tensorPowMap f (n + (m + 1)) =
        eqToHom (congrArg (TauCeti.tensorPow X) (show n + (m + 1) = (n + m) + 1 by ring)) ≫
          TauCeti.tensorPowMap f ((n + m) + 1) ≫
          eqToHom (congrArg (TauCeti.tensorPow Y) (show (n + m) + 1 = n + (m + 1) by ring)) := by
      simp only [TauCeti.tensorPowMap_eqToHom, eqToHom_trans, Category.assoc,
        eqToHom_refl, Category.comp_id, Category.id_comp]
      congr 1
    rw [htm, TauCeti.tensorPowMap_succ, TauCeti.tensorPowMap_succ,
      TauCeti.tensorPowAddIso_succ_hom, TauCeti.tensorPowAddIso_succ_hom]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ih, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    rw [← Iso.eq_inv_comp]
    simp [TauCeti.tensorPowMap_eqToHom, eqToHom_trans, ih,
      -MonoidalCategory.associator_inv_naturality]
    have e1 : X ◁ (TauCeti.tensorPowAddIso X m n).hom ≫
          (f ⊗ₘ TauCeti.tensorPowMap f (n + m)) =
        f ⊗ₘ ((TauCeti.tensorPowAddIso X m n).hom ≫ TauCeti.tensorPowMap f (n + m)) :=
      MonoidalCategory.whiskerLeft_comp_tensorHom f _ _
    rw [e1, ih, ← MonoidalCategory.tensorHom_comp_whiskerLeft]
end HodgeAtoms
