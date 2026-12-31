module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import TauCeti.CategoryTheory.Monoidal.Closed.Curry
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import StacksFrontier.CategoryTheory.Monoidal.Rigid

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry MonoidalCategory

/-- The dual of a biproduct with the unit is the biproduct of the duals:
`dual (N ⊞ O) ≅ dual N ⊞ O`, via the transpose maps and currying, and the
first projection of the isomorphism is the transpose of the first inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_global_dual_biprod"]
theorem HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_global_dual_biprod
    {Z : Scheme.{0}} (N : Z.Modules) :
    ∃ e : SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ≅
        SheafOfModules.dual N ⊞ (𝟙_ Z.Modules),
      e.hom ≫ biprod.fst =
        (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ (𝟙_ Z.Modules))).app
          (𝟙_ Z.Modules) := by
  let q : SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ⟶
      SheafOfModules.dual N :=
    (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ (𝟙_ Z.Modules))).app (𝟙_ Z.Modules)
  let s : SheafOfModules.dual N ⟶ SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) :=
    (MonoidalClosed.pre (biprod.fst : N ⊞ (𝟙_ Z.Modules) ⟶ N)).app (𝟙_ Z.Modules)
  let r0 : SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ⟶
      (ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules) :=
    (MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ (𝟙_ Z.Modules))).app
      (𝟙_ Z.Modules)
  let r : SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ⟶ (𝟙_ Z.Modules) :=
    r0 ≫ (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom
  let t : (𝟙_ Z.Modules) ⟶ SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) :=
    MonoidalClosed.curry' (biprod.snd : N ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules))
  have hsq0 : s ≫ q = 𝟙 (SheafOfModules.dual N) := by
    have h : MonoidalClosed.pre (biprod.fst : N ⊞ (𝟙_ Z.Modules) ⟶ N) ≫
        MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ (𝟙_ Z.Modules)) = 𝟙 (ihom N) := by
      rw [← MonoidalClosed.pre_map, biprod.inl_fst, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  have hs0 : s ≫ r0 = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
    have h : MonoidalClosed.pre (biprod.fst : N ⊞ (𝟙_ Z.Modules) ⟶ N) ≫
        MonoidalClosed.pre (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ (𝟙_ Z.Modules)) = 0 := by
      rw [← MonoidalClosed.pre_map]
      ext X
      simp only [biprod.inr_fst, MonoidalClosed.pre_app_zero]
      rfl
    have h2 := NatTrans.congr_app h (𝟙_ Z.Modules)
    exact h2
  have hcurry'0 : ∀ {A B : Z.Modules} [Closed A] [Closed B],
      MonoidalClosed.curry' (0 : A ⟶ B) = 0 := by
    intro A B _ _
    have hu0 : MonoidalClosed.uncurry
        (0 : (𝟙_ Z.Modules) ⟶ (ihom A).obj B) = 0 := by
      show ((ihom.adjunction A).homEquiv _ _).symm 0 = 0
      rw [CategoryTheory.Adjunction.homEquiv_symm_apply]
      simp only [Functor.map_zero, Limits.zero_comp]
    have hcurry0 : MonoidalClosed.curry (0 : A ⊗ (𝟙_ Z.Modules) ⟶ B) = 0 := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, hu0]
    show MonoidalClosed.curry ((ρ_ A).hom ≫ 0) = 0
    rw [comp_zero]
    exact hcurry0
  have htq : t ≫ q = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
    show MonoidalClosed.curry' (biprod.snd : N ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules)) ≫
      (MonoidalClosed.pre biprod.inl).app (𝟙_ Z.Modules) =
        @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _)
    rw [MonoidalClosed.curry'_pre_app, biprod.inl_snd]
    exact hcurry'0
  have htr0 : t ≫ r0 = MonoidalClosed.curry' (𝟙 (𝟙_ Z.Modules)) := by
    show MonoidalClosed.curry' (biprod.snd : N ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules)) ≫
      (MonoidalClosed.pre biprod.inr).app (𝟙_ Z.Modules) = _
    rw [MonoidalClosed.curry'_pre_app, biprod.inr_snd]
  have htr : t ≫ r = 𝟙 (𝟙_ Z.Modules) := by
    have h1 : MonoidalClosed.curry' (𝟙 (𝟙_ Z.Modules)) =
        (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).inv := by
      rw [MonoidalClosed.unitIsoSelf_inv]
      simp only [MonoidalClosed.curry', Category.comp_id]
      congr 1
      monoidal_coherence
    calc t ≫ r = (t ≫ r0) ≫ (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom :=
          (Category.assoc t r0 _).symm
      _ = MonoidalClosed.curry' (𝟙 (𝟙_ Z.Modules)) ≫
            (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom := by
          rw [htr0]
      _ = 𝟙 (𝟙_ Z.Modules) := by rw [h1, Iso.inv_hom_id]
  have hsr : s ≫ r = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
    calc s ≫ r = (s ≫ r0) ≫ (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom :=
          (Category.assoc s r0 _).symm
      _ = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
          rw [hs0]
          exact Limits.zero_comp
  let Φ : (SheafOfModules.dual N) ⊞ (𝟙_ Z.Modules) ⟶
      SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) :=
    biprod.desc s t
  let Ψ : SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ⟶
      (SheafOfModules.dual N) ⊞ (𝟙_ Z.Modules) :=
    biprod.lift q r
  have hΦq : Φ ≫ q = biprod.fst := by
    apply biprod.hom_ext'
    · calc biprod.inl ≫ Φ ≫ q = (biprod.inl ≫ Φ) ≫ q :=
            (Category.assoc biprod.inl Φ q).symm
        _ = s ≫ q := by rw [show biprod.inl ≫ Φ = s from biprod.inl_desc s t]
        _ = 𝟙 _ := hsq0
        _ = biprod.inl ≫ biprod.fst :=
            (biprod.inl_fst (X := SheafOfModules.dual N) (Y := (𝟙_ Z.Modules))).symm
    · exact (Category.assoc biprod.inr Φ q).symm.trans
        (by
          letI : HasBinaryBiproduct (SheafOfModules.dual N) (𝟙_ Z.Modules) := inferInstance
          rw [show biprod.inr ≫ Φ = t from biprod.inr_desc s t]
          exact htq.trans (biprod.inr_fst (X := SheafOfModules.dual N)
            (Y := (𝟙_ Z.Modules))).symm)
  have hΦr : Φ ≫ r = biprod.snd := by
    apply biprod.hom_ext'
    · calc biprod.inl ≫ Φ ≫ r = (biprod.inl ≫ Φ) ≫ r :=
            (Category.assoc biprod.inl Φ r).symm
        _ = s ≫ r := by rw [show biprod.inl ≫ Φ = s from biprod.inl_desc s t]
        _ = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := hsr
        _ = biprod.inl ≫ biprod.snd :=
            (biprod.inl_snd (X := SheafOfModules.dual N) (Y := (𝟙_ Z.Modules))).symm
    · exact (Category.assoc biprod.inr Φ r).symm.trans
        (by
          letI : HasBinaryBiproduct (SheafOfModules.dual N) (𝟙_ Z.Modules) := inferInstance
          rw [show biprod.inr ≫ Φ = t from biprod.inr_desc s t]
          exact htr.trans (biprod.inr_snd (X := SheafOfModules.dual N)
            (Y := (𝟙_ Z.Modules))).symm)
  have hΦΨ : Φ ≫ Ψ = 𝟙 ((SheafOfModules.dual N) ⊞ (𝟙_ Z.Modules)) := by
    apply biprod.hom_ext
    · calc (Φ ≫ Ψ) ≫ biprod.fst = Φ ≫ (Ψ ≫ biprod.fst) :=
            Category.assoc Φ Ψ biprod.fst
        _ = Φ ≫ q := by
            rw [show Ψ ≫ biprod.fst = q from biprod.lift_fst q r]
        _ = biprod.fst := hΦq
        _ = (𝟙 ((SheafOfModules.dual N) ⊞ (𝟙_ Z.Modules))) ≫ biprod.fst :=
            (Category.id_comp biprod.fst).symm
    · calc (Φ ≫ Ψ) ≫ biprod.snd = Φ ≫ (Ψ ≫ biprod.snd) :=
            Category.assoc Φ Ψ biprod.snd
        _ = Φ ≫ r := by
            rw [show Ψ ≫ biprod.snd = r from biprod.lift_snd q r]
        _ = biprod.snd := hΦr
        _ = (𝟙 ((SheafOfModules.dual N) ⊞ (𝟙_ Z.Modules))) ≫ biprod.snd :=
            (Category.id_comp biprod.snd).symm
  have hΨΦ : Ψ ≫ Φ = 𝟙 (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) := by
    letI : (MonoidalCategory.tensorRight
        (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))).IsLeftAdjoint :=
      ⟨_, ⟨Stacks.CategoryTheory.tensorRightIhomAdjunction _⟩⟩
    refine MonoidalClosed.uncurry_injective (A := N ⊞ (𝟙_ Z.Modules : Z.Modules))
      (X := (𝟙_ Z.Modules)) (Y := SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) ?_
    have hc := @CategoryTheory.Limits.isColimitOfPreserves _ _ _ _ _ _ _
      (MonoidalCategory.tensorRight
        (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))))
      _ (BinaryBiproduct.isColimit N (𝟙_ Z.Modules))
      (CategoryTheory.Limits.PreservesColimitsOfShape.preservesColimit
        (K := CategoryTheory.Limits.pair N (𝟙_ Z.Modules))
        (F := MonoidalCategory.tensorRight
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))))
    apply hc.hom_ext
    rintro ⟨b⟩
    cases b
    · have e1 := (@MonoidalClosed.uncurry_pre_app Z.Modules _ inferInstance
          (N ⊞ (𝟙_ Z.Modules : Z.Modules)) N (𝟙_ Z.Modules)
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) _ _
          (Ψ ≫ Φ) biprod.inl).symm
      have e2 := @MonoidalClosed.uncurry_pre_app Z.Modules _ inferInstance
          (N ⊞ (𝟙_ Z.Modules : Z.Modules)) N (𝟙_ Z.Modules)
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) _ _
          (𝟙 (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))) biprod.inl
      have key : (biprod.inl : N ⟶ N ⊞ (𝟙_ Z.Modules)) ▷
          SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ≫
          MonoidalClosed.uncurry (Ψ ≫ Φ) =
        (biprod.inl : N ⟶ N ⊞ (𝟙_ Z.Modules)) ▷
          SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ≫
          MonoidalClosed.uncurry (𝟙 (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))) := by
        rw [e1, ← e2]
        congr 1
        have hq : (Ψ ≫ Φ) ≫ q =
            (𝟙 (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))) ≫ q := by
          rw [Category.assoc, hΦq, Category.id_comp]
          exact biprod.lift_fst q r
        exact hq
      exact key
    · have key2 : (Ψ ≫ Φ) ≫ r0 = r0 := by
        apply (cancel_mono (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom).mp
        calc ((Ψ ≫ Φ) ≫ r0) ≫ (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom =
              (Ψ ≫ Φ) ≫ (r0 ≫ (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom) :=
              Category.assoc _ _ _
          _ = (Ψ ≫ Φ) ≫ r := rfl
          _ = Ψ ≫ (Φ ≫ r) := Category.assoc _ _ _
          _ = Ψ ≫ biprod.snd := by rw [hΦr]
          _ = r := biprod.lift_snd q r
          _ = r0 ≫ (MonoidalClosed.unitIsoSelf (𝟙_ Z.Modules)).hom := rfl
      have e1 := (@MonoidalClosed.uncurry_pre_app Z.Modules _ inferInstance
          (N ⊞ (𝟙_ Z.Modules : Z.Modules)) (𝟙_ Z.Modules) (𝟙_ Z.Modules)
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) _ _
          (Ψ ≫ Φ) biprod.inr).symm
      have e2 := @MonoidalClosed.uncurry_pre_app Z.Modules _ inferInstance
          (N ⊞ (𝟙_ Z.Modules : Z.Modules)) (𝟙_ Z.Modules) (𝟙_ Z.Modules)
          (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) _ _
          (𝟙 (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))) biprod.inr
      have key : (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ (𝟙_ Z.Modules)) ▷
          SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ≫
          MonoidalClosed.uncurry (Ψ ≫ Φ) =
        (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ (𝟙_ Z.Modules)) ▷
          SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)) ≫
          MonoidalClosed.uncurry (𝟙 (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules)))) := by
        rw [e1, ← e2]
        congr 1
      exact key
  refine ⟨⟨Ψ, Φ, hΨΦ, hΦΨ⟩, ?_⟩
  exact biprod.lift_fst q r
