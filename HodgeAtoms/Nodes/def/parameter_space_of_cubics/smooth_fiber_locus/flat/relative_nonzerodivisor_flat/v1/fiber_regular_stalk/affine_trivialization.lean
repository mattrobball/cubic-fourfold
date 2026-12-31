module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.affine_trivialization.lift_global_sections_iso
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Trivializing a quasicoherent module on an affine open with prescribed section map.
The multiplication identity is expressed on every open and every local function.
It holds for every section on the affine open, hence in particular for the restriction
of any global section of the original module. Germs are taken on the open subscheme.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.affine_trivialization"]
theorem affine_module_trivialization
    (X : Scheme.{u}) (L : X.Modules) [L.IsQuasicoherent]
    (U : X.Opens) [IsAffine U.toScheme]
    (e : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    let M := L.restrict U.ι
    let O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
    let c : Γ(M, ⊤) ≅ Γ(L, U) :=
      L.restrictAppIso U.ι ⊤ ≪≫ L.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
    let a := fun s : Γ(M, ⊤) => U.topIso.inv (e (c.hom s))
    ∃ E : M ≅ O,
      (∀ s : Γ(M, ⊤), E.hom.app ⊤ s = a s) ∧
      ∀ s : Γ(M, ⊤),
        (∀ (V : U.toScheme.Opens) (b : Γ(U.toScheme, V)),
          E.hom.app V (b • M.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s) =
            b * U.toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (a s)) ∧
        ∀ x : U.toScheme,
          (TopCat.Presheaf.stalkFunctor Ab x).map E.hom.mapPresheaf
              (M.presheaf.germ ⊤ x (by trivial) s) =
            O.presheaf.germ ⊤ x (by trivial) (a s) := by
  classical
  dsimp only
  let M := L.restrict U.ι
  let O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  let eU : L.val.obj (.op (U.ι ''ᵁ ⊤)) ≅
      (SheafOfModules.unit X.ringCatSheaf).val.obj (.op (U.ι ''ᵁ ⊤)) :=
    U.ι_image_top.symm ▸ e.toModuleIso
  let eS := (ModuleCat.restrictScalars (U.ι.appIso ⊤).inv.hom).mapIso eU
  let eY : Γ(M, ⊤) ≃ₗ[Γ(U.toScheme, ⊤)] Γ(O, ⊤) :=
    (eS ≪≫ (SheafOfModules.evaluation _ (.op ⊤)).mapIso
      (restrictUnitIso U.ι)).toLinearEquiv
  let OS : (Spec Γ(U.toScheme, ⊤)).Modules :=
    SheafOfModules.unit (Spec Γ(U.toScheme, ⊤)).ringCatSheaf
  have : OS.IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ OS).mpr inferInstance
  have : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
      (restrictUnitIso U.toScheme.isoSpec.hom)
      (inferInstanceAs (OS.restrict U.toScheme.isoSpec.hom).IsQuasicoherent)
  obtain ⟨φ, hφ, hΓ⟩ := affine_lift_global_sections_iso U.toScheme M O eY
  let := hφ
  have transport (W : X.Opens) (h : W = U) (s : Γ(L, W)) :
      (show L.val.obj (.op W) ≅ (SheafOfModules.unit X.ringCatSheaf).val.obj (.op W)
        from h.symm ▸ e.toModuleIso).hom.hom s =
      X.presheaf.map (eqToHom h).op
        (e (L.presheaf.map (eqToHom h.symm).op s)) := by
    subst W
    simp
    rfl
  have hs (s : Γ(M, ⊤)) : φ.app ⊤ s = U.topIso.inv
      (e ((L.restrictAppIso U.ι ⊤ ≪≫
        L.presheaf.mapIso (eqToIso U.ι_image_top.symm).op).hom s)) := by
    rw [hΓ]
    change (U.ι.appIso ⊤).hom (eU.hom.hom s) = _
    rw [Scheme.Opens.ι_appIso]
    change eU.hom.hom s = X.presheaf.map (eqToHom U.ι_image_top).op
      (e (L.presheaf.map (eqToHom U.ι_image_top.symm).op s))
    exact transport (U.ι ''ᵁ ⊤) U.ι_image_top s
  refine ⟨asIso φ, hs, ?_⟩
  intro s
  constructor
  · intro V b
    rw [Hom.app_smul]
    have hn := congrArg (fun f : Γ(M, ⊤) ⟶ Γ(O, V) => f s)
      (φ.mapPresheaf.naturality (homOfLE le_top : V ⟶ ⊤).op)
    change φ.app V (M.presheaf.map _ s) = O.presheaf.map _ (φ.app ⊤ s) at hn
    exact (congrArg (fun t : Γ(O, V) => b • t) hn).trans
      (congrArg (fun t : Γ(O, ⊤) => b • O.presheaf.map
        (homOfLE le_top : V ⟶ ⊤).op t) (hs s))
  · intro x
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (C := Ab) ⊤ x (by trivial)
      φ.mapPresheaf s).trans (congrArg
        (fun t : Γ(O, ⊤) => O.presheaf.germ ⊤ x (by trivial) t) (hs s))
