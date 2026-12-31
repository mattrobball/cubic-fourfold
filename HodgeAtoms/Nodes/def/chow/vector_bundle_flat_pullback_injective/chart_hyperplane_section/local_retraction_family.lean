module

public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Convert a retraction `ρ_W : W^* P ⟶ 𝟙_ W` on an open neighborhood `W` of `p ∈ U` of the
restricted global section `s_U` into a compatible family of `O_U(V)`-linear maps on opens `V ≤ W`
sending `s_U |_W` to `1`. -/
theorem local_retraction_family_of_pullback {U : Scheme.{u}} {P : U.Modules}
    {p : U} (W : TopologicalSpace.OpenNhds p)
    (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : U.Opens))).obj P ⟶
      𝟙_ (Scheme.Opens.toScheme (W.val : U.Opens)).Modules)
    (s_U : Γ(P, ⊤))
    (hρ : ρ_W.app ⊤ ((Scheme.Opens.ι (W.val : U.Opens)).pullbackSectionsLE P W.val ⊤ (by simp)
      (P.presheaf.map (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op s_U)) =
      (1 : (Scheme.Opens.toScheme (W.val : U.Opens)).ringCatSheaf.obj.obj (op ⊤))) :
    ∃ (ρ : ∀ (V : U.Opens), V ≤ W.val →
        P.val.obj (op V) →ₗ[U.ringCatSheaf.obj.obj (op V)] U.ringCatSheaf.obj.obj (op V)),
      (∀ {V₁ V₂ : U.Opens} (h₁ : V₁ ≤ W.val) (h₂ : V₂ ≤ W.val) (ι : V₁ ⟶ V₂)
        (m : P.val.obj (op V₂)),
        ρ V₁ h₁ (P.val.map ι.op m) = U.ringCatSheaf.obj.map ι.op (ρ V₂ h₂ m)) ∧
      ρ W.val le_rfl (P.val.map (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op s_U) = 1 := by
  let Wo : U.Opens := W.val
  let ιW : Wo.toScheme ⟶ U := Wo.ι
  let ρ_res : (Scheme.Modules.restrictFunctor ιW).obj P ⟶ 𝟙_ Wo.toScheme.Modules :=
    (Scheme.Modules.restrictFunctorIsoPullback ιW).hom.app P ≫ ρ_W
  have himg_eq : ∀ {V : U.Opens} (hV : V ≤ Wo), ιW ''ᵁ (ιW ⁻¹ᵁ V) = V := by
    intro V hV
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hV hx⟩, hx, rfl⟩
  let ringHom_inv : ∀ {V : U.Opens} (hV : V ≤ Wo),
      Γ(Wo.toScheme, ιW ⁻¹ᵁ V) ⟶ Γ(U, V) :=
    fun {V} hV =>
      (ιW.appIso (ιW ⁻¹ᵁ V)).inv ≫
        U.presheaf.map (eqToHom (himg_eq hV).symm).op
  let ringHom_hom : ∀ {V : U.Opens} (hV : V ≤ Wo),
      Γ(U, V) ⟶ Γ(Wo.toScheme, ιW ⁻¹ᵁ V) :=
    fun {V} hV =>
      U.presheaf.map (eqToHom (himg_eq hV)).op ≫
        (ιW.appIso (ιW ⁻¹ᵁ V)).hom
  have hring_hom_inv : ∀ {V : U.Opens} (hV : V ≤ Wo) (r : Γ(U, V)),
      ringHom_inv hV (ringHom_hom hV r) = r := by
    intro V hV r
    dsimp only [ringHom_inv, ringHom_hom]
    have hcomp :
        U.presheaf.map (eqToHom (himg_eq hV)).op ≫
          (ιW.appIso (ιW ⁻¹ᵁ V)).hom ≫
          (ιW.appIso (ιW ⁻¹ᵁ V)).inv ≫
          U.presheaf.map (eqToHom (himg_eq hV).symm).op = 𝟙 _ := by
      simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id]
      exact U.presheaf.map_id (op V)
    exact congrArg (fun φ => φ r) hcomp
  let modMap : ∀ {V : U.Opens} (hV : V ≤ Wo),
      P.val.obj (op V) →
        ((Scheme.Modules.restrictFunctor ιW).obj P).val.obj (op (ιW ⁻¹ᵁ V)) :=
    fun {V} hV m =>
      (P.restrictAppIso ιW (ιW ⁻¹ᵁ V)).inv
        (P.presheaf.map (eqToHom (himg_eq hV)).op m)
  let ρ : ∀ (V : U.Opens), V ≤ Wo →
      P.val.obj (op V) →ₗ[U.ringCatSheaf.obj.obj (op V)] U.ringCatSheaf.obj.obj (op V) :=
    fun V hV =>
      { toFun := fun m => ringHom_inv hV (ρ_res.app (ιW ⁻¹ᵁ V) (modMap hV m))
        map_add' := fun m₁ m₂ => by
          let f : P.val.obj (op V) →+ Γ(U, V) :=
            (ringHom_inv hV).hom.toAddMonoidHom.comp
              ((ρ_res.val.app (op (ιW ⁻¹ᵁ V))).hom.toAddMonoidHom.comp
                (((P.restrictAppIso ιW (ιW ⁻¹ᵁ V)).inv).hom.comp
                  ((P.presheaf.map (eqToHom (himg_eq hV)).op).hom)))
          exact f.map_add m₁ m₂
        map_smul' := fun r m => by
          dsimp only [RingHom.id_apply]
          have hmod_smul : modMap hV (r • m) =
              ringHom_hom hV r • modMap hV m := by
            dsimp only [modMap, ringHom_hom]
            have h1 : P.presheaf.map (eqToHom (himg_eq hV)).op (r • m) =
                U.presheaf.map (eqToHom (himg_eq hV)).op r •
                  P.presheaf.map (eqToHom (himg_eq hV)).op m :=
              (P.val.map (eqToHom (himg_eq hV)).op).hom.map_smul _ _
            change (P.restrictAppIso ιW (ιW ⁻¹ᵁ V)).inv
                (P.presheaf.map (eqToHom (himg_eq hV)).op (r • m)) = _
            rw [h1]
            exact Scheme.Modules.smul_restrictAppIso_inv_apply ιW P (ιW ⁻¹ᵁ V) _ _
          rw [hmod_smul]
          have hρ_smul :
              ρ_res.app (ιW ⁻¹ᵁ V) (ringHom_hom hV r • modMap hV m) =
                ringHom_hom hV r • ρ_res.app (ιW ⁻¹ᵁ V) (modMap hV m) :=
            (ρ_res.val.app (op (ιW ⁻¹ᵁ V))).hom.map_smul _ _
          rw [hρ_smul]
          let r' : Γ(U, V) := r
          let val : Γ(Wo.toScheme, ιW ⁻¹ᵁ V) := ρ_res.app (ιW ⁻¹ᵁ V) (modMap hV m)
          change ringHom_inv hV (ringHom_hom hV r' * val) = r' * ringHom_inv hV val
          rw [map_mul, hring_hom_inv hV] }
  refine ⟨ρ, ?_, ?_⟩
  · intro V₁ V₂ h₁ h₂ ι m
    have hpre_le : ιW ⁻¹ᵁ V₁ ≤ ιW ⁻¹ᵁ V₂ := fun x hx => leOfHom ι hx
    have hnat := congrArg (fun φ => φ (modMap h₂ m))
      (ρ_res.val.naturality (homOfLE hpre_le).op)
    dsimp only [ρ]
    change ringHom_inv h₁ (ρ_res.app (ιW ⁻¹ᵁ V₁) (modMap h₁ (P.presheaf.map ι.op m))) =
      U.presheaf.map ι.op (ringHom_inv h₂ (ρ_res.app (ιW ⁻¹ᵁ V₂) (modMap h₂ m)))
    have hmod_nat : modMap h₁ (P.presheaf.map ι.op m) =
        ((Scheme.Modules.restrictFunctor ιW).obj P).presheaf.map (homOfLE hpre_le).op
          (modMap h₂ m) := by
      dsimp only [modMap]
      have hres := Scheme.Modules.restrictAppIso_inv_map_apply ιW P
        (homOfLE hpre_le).op (P.presheaf.map (eqToHom (himg_eq h₂)).op m)
      rw [hres]
      congr 1
      change (P.presheaf.map ι.op ≫ P.presheaf.map (eqToHom (himg_eq h₁)).op) m =
        (P.presheaf.map (eqToHom (himg_eq h₂)).op ≫
          P.presheaf.map (homOfLE (Scheme.Hom.image_mono ιW hpre_le)).op) m
      rw [← P.presheaf.map_comp, ← P.presheaf.map_comp]
      rfl
    rw [hmod_nat]
    have hnat' :
        ρ_res.app (ιW ⁻¹ᵁ V₁)
          (((Scheme.Modules.restrictFunctor ιW).obj P).presheaf.map (homOfLE hpre_le).op
            (modMap h₂ m)) =
        Wo.toScheme.presheaf.map (homOfLE hpre_le).op
          (ρ_res.app (ιW ⁻¹ᵁ V₂) (modMap h₂ m)) := hnat
    rw [hnat']
    dsimp only [ringHom_inv]
    have hring_nat :
        Wo.toScheme.presheaf.map (homOfLE hpre_le).op ≫
          (ιW.appIso (ιW ⁻¹ᵁ V₁)).inv ≫
          U.presheaf.map (eqToHom (himg_eq h₁).symm).op =
        (ιW.appIso (ιW ⁻¹ᵁ V₂)).inv ≫
          U.presheaf.map (eqToHom (himg_eq h₂).symm).op ≫
          U.presheaf.map ι.op := by
      rw [← Category.assoc]
      have hinv_nat := ιW.appIso_inv_naturality (homOfLE hpre_le).op
      rw [hinv_nat]
      simp only [Category.assoc, ← Functor.map_comp]
      rfl
    exact congrArg (fun φ => φ (ρ_res.app (ιW ⁻¹ᵁ V₂) (modMap h₂ m))) hring_nat
  · dsimp only [ρ]
    have htop : ιW ⁻¹ᵁ Wo = ⊤ := by ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
    have hmap_top :
        ρ_res.app (ιW ⁻¹ᵁ Wo) (modMap le_rfl (P.presheaf.map (homOfLE le_top).op s_U)) =
        (1 : Wo.toScheme.ringCatSheaf.obj.obj (op (ιW ⁻¹ᵁ Wo))) := by
      have himg_top_le : ιW ''ᵁ ⊤ ≤ Wo := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have heq_res : ρ_res.app ⊤ ((P.restrictAppIso ιW ⊤).inv
            (P.presheaf.map (homOfLE himg_top_le).op
              (P.presheaf.map (homOfLE le_top).op s_U))) =
          (1 : Γ(Wo.toScheme, ⊤)) := by
        dsimp only [ρ_res]
        have hstep := congrArg (ρ_W.app ⊤)
          (Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv P ιW ⊤
            (P.presheaf.map (homOfLE himg_top_le).op
              (P.presheaf.map (homOfLE le_top).op s_U)))
        refine hstep.trans ?_
        rw [← hρ]
        congr 1
        exact Scheme.Hom.pullbackSectionsLE_map ιW P Wo ⊤
          (fun x _ => x.2) (homOfLE himg_top_le) (fun x _ => ⟨x, trivial, rfl⟩)
          (P.presheaf.map (homOfLE le_top).op s_U)
      have hnat :
          ρ_res.app (ιW ⁻¹ᵁ Wo)
            (((Scheme.Modules.restrictFunctor ιW).obj P).presheaf.map (eqToHom htop).op
              ((P.restrictAppIso ιW ⊤).inv
                (P.presheaf.map (homOfLE himg_top_le).op
                  (P.presheaf.map (homOfLE le_top).op s_U)))) =
          Wo.toScheme.presheaf.map (eqToHom htop).op
            (ρ_res.app ⊤ ((P.restrictAppIso ιW ⊤).inv
              (P.presheaf.map (homOfLE himg_top_le).op
                (P.presheaf.map (homOfLE le_top).op s_U)))) :=
        congrArg (fun φ => φ ((P.restrictAppIso ιW ⊤).inv
            (P.presheaf.map (homOfLE himg_top_le).op
              (P.presheaf.map (homOfLE le_top).op s_U))))
          (ρ_res.val.naturality (eqToHom htop).op)
      have hleft :
          ((Scheme.Modules.restrictFunctor ιW).obj P).presheaf.map (eqToHom htop).op
            ((P.restrictAppIso ιW ⊤).inv
              (P.presheaf.map (homOfLE himg_top_le).op
                (P.presheaf.map (homOfLE le_top).op s_U))) =
          modMap le_rfl (P.presheaf.map (homOfLE le_top).op s_U) := by
        dsimp only [modMap]
        rw [Scheme.Modules.restrictAppIso_inv_map_apply]
        congr 1
        rw [← P.presheaf.map_comp_apply]
        rfl
      rw [hleft, heq_res, map_one] at hnat
      exact hnat
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact (congrArg (ringHom_inv le_rfl) hmap_top).trans (map_one _)

end HodgeAtoms.Stack
