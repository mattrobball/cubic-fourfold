module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Endomorphisms of the unit module act by multiplication

On a sheaf of modules `M`, tensoring an endomorphism `τ` of the structure sheaf with `M` is
multiplication by the function `τ 1`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false

variable {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] {S : Sheaf K CommRingCat.{w}}

/-- The map from the sectionwise tensor product to the tensor product of sheaves of modules. -/
private noncomputable def pureTensorMap (M N : SheafOfModules.{w} (ringCatSheaf S)) :
    M.val ⊗ N.val ⟶ (SheafOfModules.forget (ringCatSheaf S) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).obj (M ⊗ N) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app (M.val ⊗ N.val) ≫
    (SheafOfModules.forget (ringCatSheaf S) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).map (M.tensorUnderlyingIso N).inv

private theorem pureTensorMap_naturality {M M' N N' : SheafOfModules.{w} (ringCatSheaf S)}
    (f : M ⟶ M') (g : N ⟶ N') :
    pureTensorMap M N ≫ (SheafOfModules.forget (ringCatSheaf S) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).map (f ⊗ₘ g) =
      (f.val ⊗ₘ g.val) ≫ pureTensorMap M' N' := by
  have h : (M.tensorUnderlyingIso N).inv ≫ (f ⊗ₘ g) =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj)).map (f.val ⊗ₘ g.val) ≫
        (M'.tensorUnderlyingIso N').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact SheafOfModules.tensorUnderlyingIso_naturality f g
  unfold pureTensorMap
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp]
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf S).obj)).unit_naturality_assoc (f.val ⊗ₘ g.val) _)

private theorem pureTensorMap_leftUnitor (M : SheafOfModules.{w} (ringCatSheaf S)) :
    pureTensorMap (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M ≫
      (SheafOfModules.forget (ringCatSheaf S) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf S).obj)).map (λ_ M).hom =
      (λ_ M.val).hom := by
  have iso_inv_S :
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S)
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).inv =
        (TauCeti.SheafOfModules.sheafificationUnitIso S).inv := by
    simpa [TauCeti.SheafOfModules.tensorUnit_eq S, TauCeti.SheafOfModules.sheafification_ε] using
      TauCeti.SheafOfModules.sheafificationIso_unit_inv S
  have tensor_prefix_S :
      ((𝟙_ (SheafOfModules.{w} (ringCatSheaf S))).tensorUnderlyingIso M).hom =
        ((TauCeti.SheafOfModules.sheafificationUnitIso S).inv ⊗ₘ
            (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S) M).inv) ≫
          Functor.LaxMonoidal.μ
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj))
            (𝟙_ (PresheafOfModules.{w} (ringCatSheaf S).obj)) M.val := by
    simp only [SheafOfModules.tensorUnderlyingIso_hom, iso_inv_S]
    rfl
  have h_inv_comp :
      ((𝟙_ (SheafOfModules.{w} (ringCatSheaf S))).tensorUnderlyingIso M).inv ≫ (λ_ M).hom =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).homEquiv _ _).symm
          (λ_ M.val).hom := by
    rw [SheafOfModules.leftUnitor_hom_eq]
    slice_lhs 2 3 => rw [← tensor_prefix_S]
    rw [Category.assoc, Iso.inv_hom_id_assoc, TauCeti.SheafOfModules.sheafificationIso_hom,
      ← Adjunction.homEquiv_counit
        (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj))]
  unfold pureTensorMap
  rw [Category.assoc, ← Functor.map_comp, h_inv_comp]
  exact ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).homEquiv _
    _).apply_symm_apply (λ_ M.val).hom

/-- Values of the sectionwise left unitor on pure tensors. -/
private theorem leftUnitor_val_tmul (M : SheafOfModules.{w} (ringCatSheaf S)) (U : Dᵒᵖ)
    (s : (ringCatSheaf S).obj.obj U) (y : M.val.obj U) :
    ((λ_ M.val).hom.app U).hom (s ⊗ₜ[↑(S.obj.obj U)] y) = s • y := by
  have happ' : (λ_ M.val).hom.app U = PresheafOfModules.Hom.app' (λ_ M.val).hom U := rfl
  rw [happ', PresheafOfModulesOfCommRing.leftUnitor_hom_app]
  change ((λ_ (PresheafOfModulesOfCommRing.obj M.val U)).hom : _ → _)
    (s ⊗ₜ[↑(S.obj.obj U)] y) = s • y
  erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]

/-- Let `S` be a sheaf of commutative rings, `τ` an endomorphism of `S` as a module over itself
and `M` a sheaf of `S`-modules. The endomorphism of `M` obtained by tensoring `τ` with `M` is
multiplication by the value of `τ` at `1` on sections over every object. -/
@[blueprint "unit_endomorphism_acts_by_multiplication"]
theorem unitEndomorphism_tensor_app (M : SheafOfModules.{w} (ringCatSheaf S))
    (τ : 𝟙_ (SheafOfModules.{w} (ringCatSheaf S)) ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
    (U : Dᵒᵖ) (y : M.val.obj U) :
    ((λ_ M).inv ≫ (τ ▷ M) ≫ (λ_ M).hom).val.app U y =
      (show (ringCatSheaf S).obj.obj U from
        τ.val.app U (show (ringCatSheaf S).obj.obj U from 1)) • y := by
  let one : (ringCatSheaf S).obj.obj U := 1
  let t : (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)) ⊗ M).val.obj U :=
    ((pureTensorMap (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) M).app U).hom
      (one ⊗ₜ[↑(S.obj.obj U)] y)
  have hA : (λ_ M).hom.val.app U t = y := by
    have h := congrArg (fun f => (f.app U).hom (one ⊗ₜ[↑(S.obj.obj U)] y))
      (pureTensorMap_leftUnitor M)
    exact h.trans ((leftUnitor_val_tmul M U one y).trans (one_smul _ y))
  have hinv : (λ_ M).inv.val.app U y = t := by
    have h := congrArg (fun f => (f.val.app U).hom t) (λ_ M).hom_inv_id
    refine (congrArg ((λ_ M).inv.val.app U) hA.symm).trans ?_
    exact h
  have hB : (λ_ M).hom.val.app U ((τ ▷ M).val.app U t) =
      (show (ringCatSheaf S).obj.obj U from τ.val.app U one) • y := by
    rw [← tensorHom_id]
    have h1 := congrArg (fun f => (f.app U).hom (one ⊗ₜ[↑(S.obj.obj U)] y))
      (pureTensorMap_naturality τ (𝟙 M))
    refine (congrArg ((λ_ M).hom.val.app U) h1).trans ?_
    have h2 := congrArg (fun f => (f.app U).hom ((τ.val.app U one) ⊗ₜ[↑(S.obj.obj U)] y))
      (pureTensorMap_leftUnitor M)
    refine Eq.trans ?_ (h2.trans (leftUnitor_val_tmul M U _ y))
    rfl
  refine Eq.trans ?_ hB
  exact congrArg (fun z => (λ_ M).hom.val.app U ((τ ▷ M).val.app U z)) hinv

end HodgeAtoms
