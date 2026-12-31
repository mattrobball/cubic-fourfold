module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- A plain morphism out of the lifted ordinary differentials that agrees with
an isomorphism on the universal derivation equals that isomorphism's map. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_plain_ext"]
theorem ordinarySchemeEtaleDegreeZeroComparisonPlainExt {R : CommRingCat.{u}} {X : Scheme.{u}}
    [X.Over (Spec R)] {E : PresheafOfModules.{u + 1} X.ringCatSheaf.obj}
    (f₁ : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj
      (X.relativeDifferentials R).val) ⟶ E)
    (b₂ : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj
      (X.relativeDifferentials R).val) ≅ E)
    (hbase : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      f₁.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
        b₂.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) :
    f₁ = b₂.hom := by
  let D := X.relativeDifferentials R
  let t := f₁ ≫ b₂.inv
  let g₀ : D.val ⟶ D.val := {
    app := fun U => by
      let eU : D.val.obj U ≃ₗ[↑(X.ringCatSheaf.obj.obj U)]
          (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val).obj U := ULift.moduleEquiv.symm
      exact ModuleCat.ofHom (eU.symm.toLinearMap.comp ((t.app U).hom.comp eU.toLinearMap))
    naturality := by
      intro U V f
      ext x
      change (t.app V (ULift.up ((D.val.map f) x))).down =
        (D.val.map f) ((t.app U (ULift.up x)).down)
      have ht := PresheafOfModules.naturality_apply t f (ULift.up x)
      change (t.app V) (ULift.up ((D.val.map f) x)) =
        ULift.up ((D.val.map f) ((t.app U) (ULift.up x)).down) at ht
      exact congrArg ULift.down ht
  }
  have hg₀_apply (U : X.Opensᵒᵖ) (x : D.val.obj U) :
      (g₀.app U) x = (t.app U (ULift.up x)).down := rfl
  let g : D ⟶ D := (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage g₀
  have hg₀ : (Scheme.Modules.toPresheafOfModules X).map g = g₀ := by
    exact Functor.FullyFaithful.map_preimage _ _
  have htd (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) :
      t.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
        ULift.up ((X.universalDerivation R).d x) := by
    change b₂.inv.app (op U)
      (f₁.app (op U) (ULift.up ((X.universalDerivation R).d x))) = _
    rw [hbase U x]
    have hcancel := congrArg (fun f => f.app (op U)) b₂.hom_inv_id
    change b₂.hom.app (op U) ≫ b₂.inv.app (op U) = 𝟙 _ at hcancel
    have hcancelMap := congrArg (fun f => f.hom) hcancel
    have hcancel' := congrArg
      (fun f => f (ULift.up ((X.universalDerivation R).d x))) hcancelMap
    change b₂.inv.app (op U)
      (b₂.hom.app (op U) (ULift.up ((X.universalDerivation R).d x))) = _ at hcancel'
    exact hcancel'
  have hg : g = 𝟙 D := by
    apply Scheme.relativeDifferentials_hom_ext R X
    intro U x
    change ((Scheme.Modules.toPresheafOfModules X).map g).app U
      ((X.universalDerivation R).d x) = _
    rw [hg₀]
    change (g₀.app U) ((X.universalDerivation R).d x) = _
    change ((t.app U (ULift.up ((X.universalDerivation R).d x))).down) = _
    exact congrArg ULift.down (htd U.unop x)
  have hg₀_id : g₀ = 𝟙 D.val := by
    have hmap : (Scheme.Modules.toPresheafOfModules X).map g =
        (Scheme.Modules.toPresheafOfModules X).map (𝟙 D) := by
      exact congrArg (fun f => (Scheme.Modules.toPresheafOfModules X).map f) hg
    have hmap_id : (Scheme.Modules.toPresheafOfModules X).map (𝟙 D) = 𝟙 D.val := by
      change 𝟙 D.val = 𝟙 D.val
      rfl
    exact hg₀.symm.trans (hmap.trans hmap_id)
  have ht_id : t = 𝟙 _ := by
    apply PresheafOfModules.hom_ext
    intro U
    ext x
    have h := congrArg (fun f : D.val ⟶ D.val => f.app U x.down) hg₀_id
    have h₀ : (g₀.app U) x.down = x.down := by
      rw [PresheafOfModules.id_app] at h
      exact h.trans (ModuleCat.id_apply _ _)
    have h' : (t.app U (ULift.up x.down)).down = x.down := by
      exact (hg₀_apply U x.down).symm.trans h₀
    have hx : ULift.up x.down = x := by cases x; rfl
    rw [← hx]
    exact ULift.ext h'
  have hcomp : f₁ ≫ b₂.inv = 𝟙 _ := ht_id
  calc f₁ = f₁ ≫ 𝟙 _ := by rw [Category.comp_id]
    _ = f₁ ≫ (b₂.inv ≫ b₂.hom) := by rw [Iso.inv_hom_id]
    _ = (f₁ ≫ b₂.inv) ≫ b₂.hom := by rw [Category.assoc]
    _ = b₂.hom := by rw [hcomp]; simp

end HodgeAtoms.Stack
