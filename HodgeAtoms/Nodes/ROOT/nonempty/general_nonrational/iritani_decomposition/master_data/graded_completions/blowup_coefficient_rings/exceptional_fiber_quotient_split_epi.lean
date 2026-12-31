module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Modules.SpecFieldModules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory

namespace HodgeAtoms.BlowupCoefficientRings

/-- On the spectrum of a field, a quasicoherent module with a nonzero global section,
together with the trivial summand, maps by a split epimorphism onto the dual of the
free module of rank two. -/
@[blueprint "exceptional_fiber_quotient_split_epi"]
theorem exceptionalFiberQuotientSplitEpi
    {K : Type} [Field K]
    (M : SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))
    [SheafOfModules.IsQuasicoherent M]
    (hM : ∃ s : moduleSpecΓFunctor.obj M, s ≠ 0) :
    ∃ φ : biprod M (𝟙_ (SheafOfModules
            (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) ⟶
        (ihom (SheafOfModules.free
          (R := TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)
          (Fin 2))).obj
          (𝟙_ (SheafOfModules
            (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))),
      Nonempty (SplitEpi φ) := by
  obtain ⟨s, hs⟩ := hM
  let V := moduleSpecΓFunctor.obj M
  let Kmod := ModuleCat.of ↥(CommRingCat.of K) ↥(CommRingCat.of K)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hs
  set fM : V ⟶ Kmod := ModuleCat.ofHom (X := V) (Y := Kmod) f with hfM
  set gM : Kmod ⟶ V :=
    ModuleCat.ofHom (X := Kmod) (Y := V)
      { toFun := fun t => t • s
        map_add' := fun t₁ t₂ => add_smul t₁ t₂ s
        map_smul' := fun t₁ t₂ => mul_smul t₁ t₂ s } with hgMdef
  have hgM : gM ≫ fM = 𝟙 Kmod := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    show f (t • s) = t
    simp [map_smul, hf]
  let E := Stacks.AlgebraicGeometry.SpecField.modulesEquiv (R := CommRingCat.of K) (Field.toIsField K)
  let V' : SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf) :=
    E.functor.obj V
  let K' : SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf) :=
    E.functor.obj Kmod
  have θ : @Iso (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)) _
      K'
      (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) :=
    AlgebraicGeometry.tildeSelf.trans
      (eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (Spec (CommRingCat.of K)).sheaf)).symm
  have β : biprod (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)))
        (𝟙_ (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) ≅
      SheafOfModules.free
        (R := TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf) (Fin 2) := by
    let γ := TauCeti.SheafOfModules.biproductIsoFree
      (R := (Spec (CommRingCat.of K)).sheaf) (Fin 2)
    let fam : Fin 2 → SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf) :=
      fun _ => 𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))
    refine ⟨biprod.desc (biproduct.ι fam (0 : Fin 2) ≫ γ.hom)
        (biproduct.ι fam (1 : Fin 2) ≫ γ.hom),
      γ.inv ≫ biproduct.desc (fun i => if i = 0 then biprod.inl else biprod.inr), ?_, ?_⟩
    · apply biprod.hom_ext' <;> simp [Category.assoc]
    · apply (cancel_epi γ.hom).mp
      apply biproduct.hom_ext'
      intro i
      fin_cases i <;> simp [Category.assoc] <;> rfl
  have counitIsoM : @Iso (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)) _
      V' M := E.counitIso.app M
  set mapfM : @Quiver.Hom (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)) _
      V' K' := E.functor.map fM with hmapfM
  set mapgM : @Quiver.Hom (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)) _
      K' V' := E.functor.map gM with hmapgM
  let fS : M ⟶ 𝟙_ (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)) :=
    counitIsoM.inv ≫ mapfM ≫ θ.hom
  let gS : 𝟙_ (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)) ⟶ M :=
    θ.inv ≫ mapgM ≫ counitIsoM.hom
  have hmap : mapgM ≫ mapfM = 𝟙 K' := by
    show E.functor.map gM ≫ E.functor.map fM = 𝟙 _
    rw [← E.functor.map_comp, hgM, E.functor.map_id]
  have hgS : gS ≫ fS = 𝟙 (𝟙_ (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) := by
    show (θ.inv ≫ mapgM ≫ counitIsoM.hom) ≫
      (counitIsoM.inv ≫ mapfM ≫ θ.hom) = _
    calc (θ.inv ≫ mapgM ≫ counitIsoM.hom) ≫
          (counitIsoM.inv ≫ mapfM ≫ θ.hom)
        = θ.inv ≫ (mapgM ≫ (counitIsoM.hom ≫ counitIsoM.inv) ≫ mapfM) ≫ θ.hom := by
          simp only [Category.assoc]
      _ = θ.inv ≫ (mapgM ≫ mapfM) ≫ θ.hom := by
          rw [Iso.hom_inv_id]
          simp only [Category.assoc, Category.id_comp]
      _ = 𝟙 _ := by rw [hmap, Category.id_comp, Iso.inv_hom_id]
  let Φ : biprod M (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) ⟶
      biprod (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)))
        (𝟙_ (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) :=
    biprod.desc (fS ≫ biprod.inl) biprod.inr
  let Ψ : biprod (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)))
        (𝟙_ (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) ⟶
      biprod M (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf))) :=
    biprod.desc (gS ≫ biprod.inl) biprod.inr
  have hΨΦ2 : Ψ ≫ Φ = 𝟙 (biprod (𝟙_ (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)))
        (𝟙_ (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf (Spec (CommRingCat.of K)).sheaf)))) := by
    show (biprod.desc (gS ≫ biprod.inl) biprod.inr) ≫
      (biprod.desc (fS ≫ biprod.inl) biprod.inr) = _
    apply biprod.hom_ext'
    · calc biprod.inl ≫ (biprod.desc (gS ≫ biprod.inl) biprod.inr) ≫
          (biprod.desc (fS ≫ biprod.inl) biprod.inr)
          = (gS ≫ fS) ≫ biprod.inl := by simp [Category.assoc]
        _ = biprod.inl ≫ 𝟙 _ := by rw [hgS, Category.id_comp, Category.comp_id]
    · simp
  refine ⟨Φ ≫ β.hom ≫ (TauCeti.SheafOfModules.dualFreeIso (Fin 2)).inv,
    ⟨(TauCeti.SheafOfModules.dualFreeIso (Fin 2)).hom ≫ β.inv ≫ Ψ, ?_⟩⟩
  calc ((TauCeti.SheafOfModules.dualFreeIso (Fin 2)).hom ≫ β.inv ≫ Ψ) ≫
        (Φ ≫ β.hom ≫ (TauCeti.SheafOfModules.dualFreeIso (Fin 2)).inv)
      = (TauCeti.SheafOfModules.dualFreeIso (Fin 2)).hom ≫
          (β.inv ≫ (Ψ ≫ Φ)) ≫ β.hom ≫ (TauCeti.SheafOfModules.dualFreeIso (Fin 2)).inv := by
          simp only [Category.assoc]
    _ = (TauCeti.SheafOfModules.dualFreeIso (Fin 2)).hom ≫
          (β.inv ≫ β.hom) ≫ (TauCeti.SheafOfModules.dualFreeIso (Fin 2)).inv := by
          rw [hΨΦ2]; simp only [Category.assoc, Category.comp_id]
    _ = 𝟙 _ := by rw [Iso.inv_hom_id, Category.id_comp, Iso.hom_inv_id]

end HodgeAtoms.BlowupCoefficientRings
