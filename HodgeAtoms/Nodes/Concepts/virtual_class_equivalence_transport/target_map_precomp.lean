module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- If `F` is the target map of the family `Φ` and `Φ'` is isomorphic to the pullback of `Φ` along
`τ`, then `F` after the induced map of universal curves is the target map of `Φ'`. -/
theorem isMixedStableMapTargetMap_precomp {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {M M' : SchPseudofunctor.{0}}
    {Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    {Φ' : M' ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    (τ : M' ⟶ M) (e : τ ≫ Φ ≅ Φ')
    {p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    (hF : IsMixedStableMapTargetMap Y n Φ p₀ mp F) :
    let q := sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    IsMixedStableMapTargetMap Y n Φ' p₀ mp
      (twoFiberProductCubeMap (Φ ≫ sliceExtensionMap p₀) q (Φ' ≫ sliceExtensionMap p₀) q τ
        (𝟙 _) (𝟙 _)
        ((α_ τ Φ (sliceExtensionMap p₀)).symm ≪≫ whiskerRightIso e (sliceExtensionMap p₀) ≪≫
          (ρ_ (Φ' ≫ sliceExtensionMap p₀)).symm)
        ((λ_ q) ≪≫ (ρ_ q).symm) ≫ F) := by
  apply IsMixedStableMapTargetMap.intro
  intro T g ξ m' e' c α i σ
  -- push the composite strong transformation inside `.app`
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj]
  -- evaluate the cube map on the point `⟨m', (inclFibre T g).obj c, i⟩`
  rw [twoFiberProductCubeMap_obj]
  dsimp only []
  -- the identity 1-cell on the base stack acts trivially
  have h2 : ((𝟙 (sliceExtension (prestableCurveStack n B)) :
        sliceExtension (prestableCurveStack n B) ⟶
          sliceExtension (prestableCurveStack n B)).app ⟨op T⟩).toFunctor.mapIso i = i := rfl
  rw [h2]
  -- the cell coming from `sliceExtensionMap p₀`
  have hc₁ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        ((α_ τ Φ (sliceExtensionMap p₀)).symm ≪≫ whiskerRightIso e (sliceExtensionMap p₀) ≪≫
          (ρ_ (Φ' ≫ sliceExtensionMap p₀)).symm) ⟨op T⟩)).app m' =
      ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app m') := by
    apply Iso.ext
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Bicategory.whiskerRightIso, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
      Cat.associator_inv_toNatTrans, Cat.rightUnitor_inv_toNatTrans,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.rightUnitor_inv_app, Cat.whiskerRight_app,
      Category.comp_id]
    exact Category.id_comp _
  -- the cell coming from the identity on the curve stack is the identity
  have hc₂ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        ((λ_ (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ≪≫
        (ρ_ (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).symm) ⟨op T⟩)).app ((inclFibre T g).obj c) = Iso.refl _ := by
    apply Iso.ext
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans,
      Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
      Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
      Category.comp_id, Iso.refl_hom]
    rfl
  rw [hc₁, hc₂]
  simp only [Iso.refl_symm]
  -- the unit `(𝟙 curve ≫ q)` acts as `q`, so the trailing unit iso is redundant
  have hi2 : (i ≪≫ Iso.refl
        (((𝟙 (sliceExtension ((universalPrestableCurve.{0} n).over B)) ≫
          sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)).app ⟨op T⟩).toFunctor.obj
          ((inclFibre T g).obj c))) = i := CategoryTheory.Iso.trans_refl i
  rw [hi2]
  -- now the structural iso is `mapIso` of the e-cell after `e'`; match it with `hF`
  have hij : ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app m') ≪≫ i =
      ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app m') ≪≫ e') ≪≫
        eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
        (inclFibre T g).mapIso α ≪≫
        eqToIso (Functor.congr_obj
          (sliceMap_inclFibre_eq ((universalPrestableCurve.{0} n).projectionOver B) T g) c).symm := by
    have hi : i = ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e' ≪≫
        eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
        (inclFibre T g).mapIso α ≪≫
        eqToIso (Functor.congr_obj
          (sliceMap_inclFibre_eq ((universalPrestableCurve.{0} n).projectionOver B) T g) c).symm :=
      rfl
    rw [hi, Functor.mapIso_trans]
    simp only [Iso.trans_assoc]
  rw [hij]
  exact hF.apply T g ξ ((τ.app ⟨op T⟩).toFunctor.obj m')
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app m' ≪≫ e') c α

end HodgeAtoms.Stack





