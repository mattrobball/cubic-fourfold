module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite AddMonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- For a finite index type `I` and a scheme `T` over `X`, the coordinate vector of a section
`s : 𝒪_T ⟶ q^* 𝒪_X^I` given by `pullbackFreeSectionsEquiv` agrees with the coordinate vector
given by `unitHomFreeEquiv` after applying `SheafOfModules.pullbackObjFreeIso`. -/
@[blueprint "eg_pair_pullback_free_coords"]
theorem pullbackFreeSectionsEquiv_eq_unitHomFreeEquiv
    {X : Scheme.{u}} {I : Type u} [Fintype I] [DecidableEq I]
    (T : Over X)
    (s : 𝟙_ T.left.Modules ⟶
      (Scheme.Modules.pullback T.hom).obj (FiniteLocallyFreeSheaf.free X I).obj) :
    pullbackFreeSectionsEquiv I T s =
      FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left I
        (s ≫ (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).hom) := by
  let L := pullbackFreeSectionsEquiv I T
  -- Step 1: `L` is additive via `totalSpaceHomAddEquiv` and `totalSpaceFreeHomEquiv_add`.
  have hL_eq : ∀ s' : 𝟙_ T.left.Modules ⟶
      (Scheme.Modules.pullback T.hom).obj (FiniteLocallyFreeSheaf.free X I).obj,
      L s' = totalSpaceFreeHomEquiv I T
        ((totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free X I) T).symm s') := by
    intro s'
    have htr := congrFun
      (congrArg DFunLike.coe (totalSpaceHomEquiv_trans_pullbackFreeSectionsEquiv I T))
      ((totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free X I) T).symm s')
    simpa only [L, Equiv.trans_apply, Equiv.apply_symm_apply] using htr
  have hL_add : ∀ s₁ s₂, L (s₁ + s₂) = L s₁ + L s₂ := by
    intro s₁ s₂
    rw [hL_eq, hL_eq, hL_eq]
    have hadd : (totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free X I) T).symm (s₁ + s₂) =
        (totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free X I) T).symm s₁ +
        (totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free X I) T).symm s₂ :=
      (totalSpaceHomAddEquiv_symm_apply (FiniteLocallyFreeSheaf.free X I) T (s₁ + s₂)).symm.trans <|
        (map_add (totalSpaceHomAddEquiv (FiniteLocallyFreeSheaf.free X I) T).symm s₁ s₂).trans <|
          congrArg₂ (· + ·)
            (totalSpaceHomAddEquiv_symm_apply (FiniteLocallyFreeSheaf.free X I) T s₁)
            (totalSpaceHomAddEquiv_symm_apply (FiniteLocallyFreeSheaf.free X I) T s₂)
    rw [hadd, totalSpaceFreeHomEquiv_add]
  have hL_zero : L 0 = 0 := by
    have h := hL_add 0 0
    rw [_root_.add_zero] at h
    exact add_left_cancel (h.symm.trans (_root_.add_zero (L 0)).symm)
  have hL_sum : ∀ (S : Finset I)
      (f : I → (𝟙_ T.left.Modules ⟶
        (Scheme.Modules.pullback T.hom).obj (FiniteLocallyFreeSheaf.free X I).obj)),
      L (∑ a ∈ S, f a) = ∑ a ∈ S, L (f a) := by
    intro S f
    classical
    induction S using Finset.induction with
    | empty => simp [hL_zero]
    | @insert a S ha ih => simp [Finset.sum_insert ha, hL_add, ih]
  -- Step 2: `L` commutes with `globalSectionsSmul`.
  have hL_smul : ∀ (r : Γ(T.left, ⊤))
      (s' : 𝟙_ T.left.Modules ⟶
        (Scheme.Modules.pullback T.hom).obj (FiniteLocallyFreeSheaf.free X I).obj),
      L (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r ≫ s') = r • L s' := by
    intro r s'
    have hnat : Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r ≫ s' =
        s' ≫ Scheme.Modules.globalSectionsSmul _ r :=
      Scheme.Modules.globalSectionsSmul_naturality s' r
    have hdual : (Scheme.Modules.dualHomUnitEquiv _).symm
        (s' ≫ Scheme.Modules.globalSectionsSmul _ r) =
        (Scheme.Modules.dualHomUnitEquiv _).symm s' ≫
          Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r := by
      rw [Equiv.symm_apply_eq, Scheme.Modules.dualHomUnitEquiv_comp_globalSectionsSmul,
        Equiv.apply_symm_apply]
    have hL_app : L (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r ≫ s') =
        T.hom.freeHomPushforwardEquiv I
          ((eqToHom (FiniteLocallyFreeSheaf.free_obj X I).symm ≫
            (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
              ((Scheme.Modules.pullback T.hom).map
                  (FiniteLocallyFreeSheaf.freeIsoDual X I).hom.hom ≫
                (((Scheme.Modules.pullback T.hom).ihomComparison
                      (FiniteLocallyFreeSheaf.free X I).obj).app (𝟙_ X.Modules) ≫
                  (ihom ((Scheme.Modules.pullback T.hom).obj
                      (FiniteLocallyFreeSheaf.free X I).obj)).map
                    (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
                (Scheme.Modules.dualHomUnitEquiv _).symm s')) ≫
            (Scheme.Modules.pushforward T.hom).map
              (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r)) := by
      dsimp only [L]
      rw [hnat, pullbackFreeSectionsEquiv_apply, hdual]
      congr 1
    rw [hL_app]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, L, pullbackFreeSectionsEquiv_apply,
      Scheme.Hom.freeHomPushforwardEquiv_apply]
    set ψ : SheafOfModules.free (R := X.ringCatSheaf) I ⟶
        (Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules) :=
      eqToHom (FiniteLocallyFreeSheaf.free_obj X I).symm ≫
        (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ _
    have hsec : (SheafOfModules.freeHomEquiv _
        (ψ ≫ (Scheme.Modules.pushforward T.hom).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r)) j).val (op ⊤) =
        ((Scheme.Modules.pushforward T.hom).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r)).val.app (op ⊤)
          ((SheafOfModules.freeHomEquiv _ ψ j).val (op ⊤)) := rfl
    rw [hsec]
    let x0 : Γ(T.hom.pushforwardStructureAlgebra.X, ⊤) :=
      (SheafOfModules.freeHomEquiv _ ψ j).val (op ⊤)
    let x1 : Γ(T.hom.pushforwardStructureAlgebra.X, ⊤) :=
      ((Scheme.Modules.pushforward T.hom).map
        (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r)).val.app (op ⊤) x0
    change T.hom.pushforwardStructureAlgebraΓRingEquiv.symm x1 =
      r * T.hom.pushforwardStructureAlgebraΓRingEquiv.symm x0
    rw [Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
      Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
    let x0' : T.left.presheaf.obj (op (T.hom ⁻¹ᵁ ⊤)) := x0
    change T.left.presheaf.map (homOfLE (by simp : ⊤ ≤ T.hom ⁻¹ᵁ ⊤)).op
        ((Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) r).app (T.hom ⁻¹ᵁ ⊤) x0') =
      r * T.left.presheaf.map (homOfLE (by simp : ⊤ ≤ T.hom ⁻¹ᵁ ⊤)).op x0'
    rw [Scheme.Modules.globalSectionsSmul_app]
    change T.left.presheaf.map (homOfLE (by simp : ⊤ ≤ T.hom ⁻¹ᵁ ⊤)).op
        (T.left.presheaf.map (T.hom ⁻¹ᵁ ⊤).leTop.op r * x0') = _
    rw [map_mul, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
    have hid : (T.hom ⁻¹ᵁ ⊤).leTop.op ≫ (homOfLE (by simp : ⊤ ≤ T.hom ⁻¹ᵁ ⊤)).op = 𝟙 (op ⊤) :=
      Subsingleton.elim _ _
    rw [hid, T.left.presheaf.map_id]
    rfl
  -- Step 3: `L` sends each pulled-back basis section `ιFree i ≫ pullbackObjFreeIso.inv`
  -- to `Pi.single i 1`.
  have hL_basis : ∀ i : I,
      L ((FiniteLocallyFreeSheaf.freeBicone T.left I).ι i ≫
        (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).inv) =
      Pi.single i 1 := by
    intro i
    let s_i : 𝟙_ T.left.Modules ⟶
        (Scheme.Modules.pullback T.hom).obj (FiniteLocallyFreeSheaf.free X I).obj :=
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv ≫
        (Scheme.Modules.pullback T.hom).map (SheafOfModules.ιFree i)
    have hsi : (FiniteLocallyFreeSheaf.freeBicone T.left I).ι i ≫
        (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).inv = s_i :=
      Scheme.Modules.ιFree_pullbackObjFreeIso_inv T.hom i
    refine (congrArg (pullbackFreeSectionsEquiv I T) hsi).trans ?_
    rw [pullbackFreeSectionsEquiv_apply]
    dsimp only [s_i]
    have hev : (((Scheme.Modules.pullback T.hom).ihomComparison
            (FiniteLocallyFreeSheaf.free X I).obj).app (𝟙_ X.Modules) ≫
          (ihom ((Scheme.Modules.pullback T.hom).obj
              (FiniteLocallyFreeSheaf.free X I).obj)).map
            (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
          (Scheme.Modules.dualHomUnitEquiv _).symm
            ((Scheme.Modules.pullbackObjUnitIso T.hom).inv ≫
              (Scheme.Modules.pullback T.hom).map (SheafOfModules.ιFree i)) =
        (Scheme.Modules.pullback T.hom).map
            ((Scheme.Modules.dualHomUnitEquiv (FiniteLocallyFreeSheaf.free X I).obj).symm
              (SheafOfModules.ιFree i)) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).hom := by
      simp only [Scheme.Modules.dualHomUnitEquiv_symm_apply, Category.assoc]
      have h := (Scheme.Hom.pullback_map_evaluation_comp_pullbackObjUnitIso_hom T.hom
        (FiniteLocallyFreeSheaf.free X I).obj (SheafOfModules.ιFree i)).symm
      simpa only [Scheme.Modules.dualHomUnitEquiv_symm_apply, Category.assoc] using h
    rw [hev, ← Functor.map_comp_assoc, Adjunction.homEquiv_naturality_left]
    have hunit : (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
        (Scheme.Modules.pullbackObjUnitIso T.hom).hom =
        SheafOfModules.unitToPushforwardObjUnit T.hom.toRingCatSheafHom := by
      rw [Scheme.Modules.pullbackObjUnitIso_hom]
      exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        T.hom.toRingCatSheafHom
    funext j
    rw [Scheme.Hom.freeHomPushforwardEquiv_apply]
    -- Compute `ιFree j ≫ eqToHom _ ≫ freeIsoDual.hom ≫ (dualHomUnitEquiv _).symm (ιFree i)`.
    let α : SheafOfModules.free (R := X.ringCatSheaf) I ⟶ 𝟙_ X.Modules :=
      eqToHom (FiniteLocallyFreeSheaf.free_obj X I).symm ≫
        (FiniteLocallyFreeSheaf.freeIsoDual X I).hom.hom ≫
        (Scheme.Modules.dualHomUnitEquiv (FiniteLocallyFreeSheaf.free X I).obj).symm
          (SheafOfModules.ιFree i)
    have hα : ∀ k : I, SheafOfModules.ιFree k ≫ α =
        if k = i then 𝟙 (𝟙_ X.Modules) else 0 := by
      intro k
      have h1 : SheafOfModules.ιFree k ≫ α =
          (λ_ (𝟙_ X.Modules)).inv ≫
            ((SheafOfModules.ιFree i ⊗ₘ TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) k) ≫
              (ihom.ev (SheafOfModules.free (R := X.ringCatSheaf) I)).app (𝟙_ X.Modules)) := by
        dsimp only [α]
        rw [FiniteLocallyFreeSheaf.freeIsoDual_hom_hom, Scheme.Modules.dualHomUnitEquiv_symm_apply]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [← Category.assoc (SheafOfModules.ιFree k)]
        have hdualι : SheafOfModules.ιFree k ≫ (TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf) I).inv =
            TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) k := by
          rw [← TauCeti.SheafOfModules.dualFreeι_comp_dualFreeIso_hom (R := X.sheaf) k,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [hdualι, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
        rfl
      rw [h1]
      split_ifs with hki
      · subst hki
        have h2 : (SheafOfModules.ιFree k ⊗ₘ TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) k) ≫
            (ihom.ev (SheafOfModules.free (R := X.ringCatSheaf) I)).app (𝟙_ X.Modules) =
            (ρ_ (𝟙_ X.Modules)).hom :=
          TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev (R := X.sheaf) k
        rw [h2, ← unitors_equal, Iso.inv_hom_id]
      · have h2 : (SheafOfModules.ιFree i ⊗ₘ TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) k) ≫
            (ihom.ev (SheafOfModules.free (R := X.ringCatSheaf) I)).app (𝟙_ X.Modules) = 0 :=
          TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev_of_ne (R := X.sheaf) (Ne.symm hki)
        rw [h2, Limits.comp_zero]
    have hcomp_j : SheafOfModules.ιFree j ≫
        (eqToHom (FiniteLocallyFreeSheaf.free_obj X I).symm ≫
          ((FiniteLocallyFreeSheaf.freeIsoDual X I).hom.hom ≫
            (Scheme.Modules.dualHomUnitEquiv (FiniteLocallyFreeSheaf.free X I).obj).symm
              (SheafOfModules.ιFree i)) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
            (Scheme.Modules.pullbackObjUnitIso T.hom).hom) =
        (SheafOfModules.ιFree j ≫ α) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
            (Scheme.Modules.pullbackObjUnitIso T.hom).hom := by
      dsimp only [α]
      simp only [Category.assoc]
    have hsec_j : (SheafOfModules.freeHomEquiv _
        (eqToHom (FiniteLocallyFreeSheaf.free_obj X I).symm ≫
          ((FiniteLocallyFreeSheaf.freeIsoDual X I).hom.hom ≫
            (Scheme.Modules.dualHomUnitEquiv (FiniteLocallyFreeSheaf.free X I).obj).symm
              (SheafOfModules.ιFree i)) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
            (Scheme.Modules.pullbackObjUnitIso T.hom).hom) j) =
        SheafOfModules.unitHomEquiv _
          ((SheafOfModules.ιFree j ≫ α) ≫
            (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
              (Scheme.Modules.pullbackObjUnitIso T.hom).hom) := by
      rw [← hcomp_j]
      exact SheafOfModules.freeHomEquiv_apply _ j
    rw [hsec_j, hα j]
    split_ifs with hji
    · subst hji
      have h1 : 𝟙 (𝟙_ X.Modules) ≫ (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
          (Scheme.Modules.pullbackObjUnitIso T.hom).hom =
          MonObj.one (X := T.hom.pushforwardStructureAlgebra.X) := by
        rw [Category.id_comp, Scheme.Hom.pushforwardStructureAlgebra_one]
        exact hunit
      rw [h1, Pi.single_eq_same, Scheme.Hom.pushforwardStructureAlgebra_one]
      rw [Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
        Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply]
      change T.left.presheaf.map (homOfLE (by simp : ⊤ ≤ T.hom ⁻¹ᵁ ⊤)).op
        ((SheafOfModules.unitToPushforwardObjUnit T.hom.toRingCatSheafHom).val.app (op ⊤)
          (1 : X.ringCatSheaf.obj.obj (op ⊤))) = 1
      rw [SheafOfModules.unitToPushforwardObjUnit_val_app_apply]
      exact (congrArg _ (map_one (T.hom.toRingCatSheafHom.hom.app (op ⊤)).hom)).trans
        (map_one (T.left.presheaf.map (homOfLE (by simp : ⊤ ≤ T.hom ⁻¹ᵁ ⊤)).op).hom)
    · rw [Limits.zero_comp, Pi.single_eq_of_ne hji]
      change T.hom.pushforwardStructureAlgebraΓRingEquiv.symm (0 : Γ(T.hom.pushforwardStructureAlgebra.X, ⊤)) = 0
      exact map_zero _
  -- Step 4: Expand `s` in the free basis and apply Steps 1–3.
  let v := FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left I
    (s ≫ (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).hom)
  let b_i (i : I) : 𝟙_ T.left.Modules ⟶
      (Scheme.Modules.pullback T.hom).obj (FiniteLocallyFreeSheaf.free X I).obj :=
    (FiniteLocallyFreeSheaf.freeBicone T.left I).ι i ≫
      (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).inv
  have hs_decomp : s =
      ∑ i : I, Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) (v i) ≫ b_i i := by
    have hv := (FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left I).symm_apply_apply
      (s ≫ (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).hom)
    change (FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left I).symm v = _ at hv
    rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply] at hv
    have h2 : (∑ i : I, Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) (v i) ≫
        (FiniteLocallyFreeSheaf.freeBicone T.left I).ι i) ≫
        (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).inv = s :=
      (congrArg (· ≫ (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).inv) hv).trans
        ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id s)))
    refine h2.symm.trans ?_
    exact (Preadditive.sum_comp (C := T.left.Modules) (R := (Scheme.Modules.pullback T.hom).obj
      (FiniteLocallyFreeSheaf.free X I).obj) _ _ _).trans
      (Finset.sum_congr rfl fun i _ => Category.assoc _ _ _)
  change L s = v
  rw [hs_decomp, hL_sum]
  funext j
  simp only [Finset.sum_apply, hL_smul, b_i, hL_basis, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end HodgeAtoms.Stack
