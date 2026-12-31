module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Lifting a prescribed global-section isomorphism on an affine scheme. -/

public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.affine_trivialization.lift_global_sections_iso"]
theorem affine_lift_global_sections_iso
    (Y : Scheme.{u}) [IsAffine Y] (M N : Y.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : Γ(M, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(N, ⊤)) :
    ∃ E : M ⟶ N, IsIso E ∧ ∀ s : Γ(M, ⊤), E.app ⊤ s = e s := by
  classical
  have transport (φ : M ⟶ N) (U : Y.Opens) (h : U = ⊤)
      (he : φ.val.app (.op U) =
        (show M.val.obj (.op U) ≅ N.val.obj (.op U) from h.symm ▸ e.toModuleIso).hom) :
      ∀ s : Γ(M, ⊤), φ.app ⊤ s = e s := by
    subst U
    intro s
    exact congrArg (fun k : M.val.obj (.op ⊤) ⟶ N.val.obj (.op ⊤) => k.hom s) he
  let f := Y.isoSpec.inv
  let g := Y.isoSpec.hom
  let F := restrictFunctor f
  let G := restrictFunctor g
  let η : F ⋙ G ≅ 𝟭 Y.Modules :=
    (restrictFunctorComp g f).symm ≪≫
      restrictFunctorCongr Y.isoSpec.hom_inv_id ≪≫ restrictFunctorId
  let ε : G ⋙ F ≅ 𝟭 (Spec Γ(Y, ⊤)).Modules :=
    (restrictFunctorComp f g).symm ≪≫
      restrictFunctorCongr Y.isoSpec.inv_hom_id ≪≫ restrictFunctorId
  let rEquiv := CategoryTheory.Equivalence.mk F G η.symm ε
  have htop : f ''ᵁ (⊤ : (Spec Γ(Y, ⊤)).Opens) = ⊤ := by
    simp [f]
  let eU : M.val.obj (.op (f ''ᵁ ⊤)) ≅ N.val.obj (.op (f ''ᵁ ⊤)) :=
    htop.symm ▸ e.toModuleIso
  let eS := (ModuleCat.restrictScalars (f.appIso ⊤).inv.hom).mapIso eU
  let eR := (ModuleCat.restrictScalars (Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom).mapIso eS
  let P : (SheafOfModules.isQuasicoherent (Spec Γ(Y, ⊤)).ringCatSheaf).FullSubcategory :=
    ⟨F.obj M, inferInstance⟩
  let Q : (SheafOfModules.isQuasicoherent (Spec Γ(Y, ⊤)).ringCatSheaf).FullSubcategory :=
    ⟨F.obj N, inferInstance⟩
  let E₀ : P ≅ Q :=
    (tildeEquiv (R := Γ(Y, ⊤))).fullyFaithfulInverse.preimageIso (X := P) (Y := Q) eR
  let E₁ : F.obj M ≅ F.obj N := (ObjectProperty.ι _).mapIso E₀
  let E : CategoryTheory.Iso M N := rEquiv.fullyFaithfulFunctor.preimageIso E₁
  have h₁ : F.map E.hom = E₁.hom :=
    rEquiv.fullyFaithfulFunctor.map_preimage (X := M) (Y := N) E₁.hom
  have h₂ : moduleSpecΓFunctor.map E₁.hom = eR.hom :=
    (tildeEquiv (R := Γ(Y, ⊤))).fullyFaithfulInverse.map_preimage (X := P) (Y := Q) eR.hom
  clear_value E E₁
  have hU : E.hom.val.app (.op (f ''ᵁ ⊤)) = eU.hom := by
    ext x
    exact congrArg (fun k : moduleSpecΓFunctor.obj (F.obj M) ⟶
        moduleSpecΓFunctor.obj (F.obj N) => k.hom x)
      ((congrArg (fun k => moduleSpecΓFunctor.map k) h₁).trans h₂)
  exact ⟨E.hom, inferInstance, transport E.hom _ htop hU⟩
