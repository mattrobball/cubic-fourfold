module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v

/-- Restricting scalars along `e.inv` and then along `e.hom`, for an isomorphism
`e : R ≅ R'` of sheaves of rings, returns to the original sheaf of modules by an
isomorphism whose forward map is the identity on the underlying abelian group of
sections at each object. -/
@[blueprint "restrict_scalars_cancel_iso"]
theorem sheafOfModules_restrictScalars_cancel_iso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R R' : Sheaf J RingCat.{u}} (e : R ≅ R')
    (M : SheafOfModules.{u} R) :
    ∃ φ :
      (SheafOfModules.restrictScalars e.hom).obj
        ((SheafOfModules.restrictScalars e.inv).obj M) ≅ M,
      ∀ (X : Cᵒᵖ),
        ((PresheafOfModules.toPresheaf R.obj).map φ.hom.val).app X =
          𝟙 (M.val.presheaf.obj X) := by
  let A := (SheafOfModules.restrictScalars e.hom).obj
    ((SheafOfModules.restrictScalars e.inv).obj M)
  let hobj : ∀ X, A.val.obj X =
      ((ModuleCat.restrictScalars ((e.hom.hom.app X).hom)).obj
        ((ModuleCat.restrictScalars ((e.inv.hom.app X).hom)).obj (M.val.obj X))) := by
    intro X
    simp only [A, SheafOfModules.restrictScalars_obj_val,
      PresheafOfModules.restrictScalars_obj, PresheafOfModules.restrictScalarsObj_obj]
  let hcar : ∀ X, (A.val.obj X : Type u) = (M.val.obj X : Type u) := fun X => by
    calc
      (A.val.obj X : Type u) =
          (((ModuleCat.restrictScalars ((e.hom.hom.app X).hom)).obj
            ((ModuleCat.restrictScalars ((e.inv.hom.app X).hom)).obj (M.val.obj X))) : Type u) :=
        congrArg (fun N : ModuleCat (R.obj.obj X) => (N : Type u)) (hobj X)
      _ = (M.val.obj X : Type u) := rfl
  let raw : ∀ X,
      ((ModuleCat.restrictScalars ((e.hom.hom.app X).hom)).obj
        ((ModuleCat.restrictScalars ((e.inv.hom.app X).hom)).obj (M.val.obj X))) ≅
          M.val.obj X := fun X => by
      let f : R.obj.obj X →+* R'.obj.obj X := (e.hom.hom.app X).hom
      let g : R'.obj.obj X →+* R.obj.obj X := (e.inv.hom.app X).hom
      have hgf : RingHom.id (R.obj.obj X) = g.comp f := by
        ext r
        have hr : g (f r) = r := by
          have h := congrArg (fun f : R ⟶ R => (f.hom.app X).hom r) e.hom_inv_id
          exact h
        exact hr.symm
      exact (ModuleCat.restrictScalarsComp'App f g (RingHom.id _) hgf (M.val.obj X)).symm ≪≫
        ModuleCat.restrictScalarsId'App (RingHom.id _) rfl (M.val.obj X)
  let θ : ∀ X, A.val.obj X ≅ M.val.obj X := fun X => (hobj X).symm ▸ raw X
  let hnat : ∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y),
      A.val.map f ≫ (ModuleCat.restrictScalars (R.obj.map f).hom).map (θ Y).hom =
        (θ X).hom ≫ M.val.map f := by
    intro X Y f
    ext m
    rfl
  let ψ : A.val ≅ M.val := PresheafOfModules.isoMk θ hnat
  let φ : A ≅ M := {
    hom := ⟨ψ.hom⟩
    inv := ⟨ψ.inv⟩
    hom_inv_id := by
      apply SheafOfModules.hom_ext
      exact ψ.hom_inv_id
    inv_hom_id := by
      apply SheafOfModules.hom_ext
      exact ψ.inv_hom_id }
  refine ⟨φ, ?_⟩
  intro X
  change ((PresheafOfModules.toPresheaf R.obj).map ψ.hom).app X =
    𝟙 (M.val.presheaf.obj X)
  ext m
  let mA : A.val.obj X :=
    (PresheafOfModules.toPresheaf_obj_coe (R := R.obj) (M := A.val) X).symm ▸ m
  have htr {P Q T : ModuleCat (R.obj.obj X)} (h : P = Q) (i : Q ≅ T) (x : P) :
      (h.symm ▸ i).hom x = i.hom (h ▸ x) := by
    cases h
    rfl
  have hcast {P Q : ModuleCat (R.obj.obj X)} (h : P = Q) (x : P) :
      (h ▸ x) =
        (congrArg (fun N : ModuleCat (R.obj.obj X) => (N : Type u)) h ▸ x) := by
    cases h
    rfl
  have hθ : (ConcreteCategory.hom (ψ.hom.app X)) mA = (hcar X) ▸ mA := by
    rw [PresheafOfModules.isoMk_hom_app θ hnat X]
    change ((hobj X).symm ▸ raw X).hom mA = (hcar X) ▸ mA
    rw [htr (hobj X) (raw X) mA]
    exact hcast (hobj X) mA
  have hm : (PresheafOfModules.presheaf_obj_coe (M := M.val) X).symm ▸
        ((hcar X) ▸ mA) = m := by
    dsimp [mA, hcar]
  apply (PresheafOfModules.toPresheaf_map_app_apply ψ.hom X mA).trans
  exact hθ.trans hm

end HodgeAtoms.Stack
