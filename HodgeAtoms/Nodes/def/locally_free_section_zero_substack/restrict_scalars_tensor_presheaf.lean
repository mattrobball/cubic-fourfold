module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u₁ u₂ v

variable {C : Type u₁} [Category.{u₂} C]

/-- Transporting scalars along a pointwise isomorphism of presheaves of rings between two
commutative-ring-valued presheaves commutes with the sectionwise tensor product of presheaves
of modules. -/
@[blueprint "restrictScalars_pointwise_iso_tensor_presheaf"]
theorem restrictScalars_pointwiseIso_tensorPresheaf
    {RC SC : Cᵒᵖ ⥤ CommRingCat.{v}}
    (γ : (SC ⋙ forget₂ CommRingCat RingCat.{v}) ⟶ (RC ⋙ forget₂ CommRingCat RingCat.{v}))
    (hγ : ∀ V : Cᵒᵖ, IsIso (γ.app V))
    (P Q : PresheafOfModules.{v} (RC ⋙ forget₂ CommRingCat RingCat.{v})) :
    Nonempty ((PresheafOfModules.restrictScalars γ).obj (P ⊗ Q) ≅
      MonoidalCategory.tensorObj ((PresheafOfModules.restrictScalars γ).obj P)
        ((PresheafOfModules.restrictScalars γ).obj Q)) := by
  classical
  let fZ : ∀ Z : Cᵒᵖ, ↥(SC.obj Z) →+* ↥(RC.obj Z) := fun Z => (γ.app Z).hom
  have surj : ∀ Z : Cᵒᵖ, Function.Surjective (fZ Z) := by
    intro Z b
    letI := hγ Z
    refine ⟨(asIso (γ.app Z)).inv.hom b, ?_⟩
    have hcomp : ((asIso (γ.app Z)).inv ≫ (asIso (γ.app Z)).hom).hom = RingHom.id _ := by
      rw [Iso.inv_hom_id, RingCat.hom_id]
    exact congrArg (fun (h : _ →+* _) => h b) hcomp
  have fullRS : ∀ Z : Cᵒᵖ, (ModuleCat.restrictScalars (fZ Z)).Full := by
    intro Z
    refine ⟨fun {M N} (φ : (ModuleCat.restrictScalars (fZ Z)).obj M ⟶
        (ModuleCat.restrictScalars (fZ Z)).obj N) => ?_⟩
    refine ⟨ModuleCat.ofHom { toFun := ⇑φ.hom, map_add' := map_add φ.hom, map_smul' := ?_ }, ?_⟩
    · intro b m
      obtain ⟨a, rfl⟩ := surj Z b
      exact φ.hom.map_smul a m
    · ext m; rfl
  have isIsoμ : ∀ Z : Cᵒᵖ, IsIso (Functor.LaxMonoidal.μ
      (ModuleCat.restrictScalars (fZ Z)) (P.obj Z) (Q.obj Z)) := by
    intro Z
    letI := fullRS Z
    exact @ModuleCat.isIso_laxMonoidal_μ_restrictScalars _ _ _ _ _ _ _ _
  let key : ∀ X : Cᵒᵖ,
      ((PresheafOfModules.restrictScalars γ).obj (P ⊗ Q)).obj X ≅
        (MonoidalCategory.tensorObj ((PresheafOfModules.restrictScalars γ).obj P)
          ((PresheafOfModules.restrictScalars γ).obj Q)).obj X := fun X => by
    letI := hγ X
    letI := isIsoμ X
    exact (asIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ X)) (P.obj X)
      (Q.obj X))).symm
  refine ⟨PresheafOfModules.isoMk key ?_⟩
  intro X Y g
  ext m
  induction m using TensorProduct.inductionOn with
  | tmul x y =>
      have hμX : ModuleCat.Hom.hom
            (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ X)) (P.obj X) (Q.obj X))
            (x ⊗ₜ[↥(SC.obj X)] y) = x ⊗ₜ[↑(RC.obj X)] y :=
        ModuleCat.restrictScalars_μ_tmul (fZ X) (P.obj X) (Q.obj X) x y
      have hμY : ModuleCat.Hom.hom
            (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Y)) (P.obj Y) (Q.obj Y))
            (P.map g x ⊗ₜ[↥(SC.obj Y)] Q.map g y) =
          P.map g x ⊗ₜ[↑(RC.obj Y)] Q.map g y :=
        ModuleCat.restrictScalars_μ_tmul (fZ Y) (P.obj Y) (Q.obj Y) (P.map g x) (Q.map g y)
      have hstep (g' : X ⟶ Y) (p' : ↑(P.obj X)) (q' : ↑(Q.obj X)) :
          ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars γ).obj (P ⊗ Q)).map g')
              (p' ⊗ₜ[↑(RC.obj X)] q')
            = P.map g' p' ⊗ₜ[↑(RC.obj Y)] Q.map g' q' := rfl
      have atomP (g' : X ⟶ Y) (p' : ↑(P.obj X)) :
          ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars γ).obj P).map g') p' =
            P.map g' p' := rfl
      have atomQ (g' : X ⟶ Y) (q' : ↑(Q.obj X)) :
          ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars γ).obj Q).map g') q' =
            Q.map g' q' := rfl
      have atomR {R : Type v} {S : Type v} [Ring R] [Ring S] (h : R →+* S)
          {M M' : ModuleCat.{v} S} (g' : M ⟶ M') (v : ↑((ModuleCat.restrictScalars h).obj M)) :
          ModuleCat.Hom.hom ((ModuleCat.restrictScalars h).map g') v =
            ModuleCat.Hom.hom g' v := rfl
      have hstepRS (g' : X ⟶ Y) (p' : ↑(P.obj X)) (q' : ↑(Q.obj X)) :
          ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars γ).obj P
                ⊗ (PresheafOfModules.restrictScalars γ).obj Q).map g')
              (p' ⊗ₜ[↥(SC.obj X)] q') =
            ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars γ).obj P).map g') p'
              ⊗ₜ[↥(SC.obj Y)]
                ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars γ).obj Q).map g') q' :=
        rfl
      have hkey2 (Z : Cᵒᵖ)
          (u : ↑((ModuleCat.restrictScalars (fZ Z)).obj (P.obj Z)) ⊗[↥(SC.obj Z)]
            ↑((ModuleCat.restrictScalars (fZ Z)).obj (Q.obj Z))) :
          ModuleCat.Hom.hom ((asIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Z))
              (P.obj Z) (Q.obj Z))).symm.hom)
            (ModuleCat.Hom.hom (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Z))
              (P.obj Z) (Q.obj Z)) u) = u := by
        have e : ModuleCat.Hom.hom
              ((Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Z)) (P.obj Z) (Q.obj Z)) ≫
                (asIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Z))
                  (P.obj Z) (Q.obj Z))).symm.hom) u =
            ModuleCat.Hom.hom ((asIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Z))
              (P.obj Z) (Q.obj Z))).symm.hom)
              (ModuleCat.Hom.hom (Functor.LaxMonoidal.μ
                (ModuleCat.restrictScalars (fZ Z)) (P.obj Z) (Q.obj Z)) u) := by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [← e]
        rw [Iso.symm_hom, asIso_inv, IsIso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
      have hstep2Y : ModuleCat.Hom.hom ((ModuleCat.restrictScalars
          (RingCat.Hom.hom ((SC ⋙ forget₂ CommRingCat RingCat).map g))).map (key Y).hom)
            (P.map g x ⊗ₜ[↑(RC.obj Y)] Q.map g y) =
          ModuleCat.Hom.hom (key Y).hom (P.map g x ⊗ₜ[↑(RC.obj Y)] Q.map g y) := rfl
      have hkeyY (w : ↑((ModuleCat.restrictScalars (fZ Y)).obj (P.obj Y)) ⊗[↥(SC.obj Y)]
          ↑((ModuleCat.restrictScalars (fZ Y)).obj (Q.obj Y))) :
          ModuleCat.Hom.hom (key Y).hom (ModuleCat.Hom.hom
            (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Y)) (P.obj Y) (Q.obj Y)) w) =
          ModuleCat.Hom.hom ((asIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Y))
            (P.obj Y) (Q.obj Y))).symm.hom) (ModuleCat.Hom.hom
            (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ Y)) (P.obj Y) (Q.obj Y)) w) :=
        rfl
      have hkeyX (w : ↑((ModuleCat.restrictScalars (fZ X)).obj (P.obj X)) ⊗[↥(SC.obj X)]
          ↑((ModuleCat.restrictScalars (fZ X)).obj (Q.obj X))) :
          ModuleCat.Hom.hom (key X).hom (ModuleCat.Hom.hom
            (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ X)) (P.obj X) (Q.obj X)) w) =
          ModuleCat.Hom.hom ((asIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ X))
            (P.obj X) (Q.obj X))).symm.hom) (ModuleCat.Hom.hom
            (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (fZ X)) (P.obj X) (Q.obj X)) w) :=
        rfl
      simp only [ModuleCat.hom_comp]
      erw [LinearMap.comp_apply, LinearMap.comp_apply, hstep g x y,
        hstep2Y, ← hμY, hkeyY, hkey2 Y, ← hμX, LinearMap.comp_apply, hkeyX, hkey2 X,
        hstepRS g x y, atomP g x, atomQ g y]
      rfl
  | add x y hx hy =>
      erw [map_add, map_add]
      rw [hx, hy]

end HodgeAtoms
