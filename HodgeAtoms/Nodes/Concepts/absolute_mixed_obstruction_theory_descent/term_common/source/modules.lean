module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.overlap
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.descend
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Lm" => dmModulePullback
local notation "Free" Z:max => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

/-- Two maps to a vector bundle agree when their pullbacks to the cover do. -/
theorem dmPullback_injective {W Z : StackInGroupoids.{0}} (π : StackInGroupoids.Hom W Z)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    {A : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack A) W)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp π))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp π))
    {M N : DifferentialStackModules Z} (hN : (Free Z) N) {x y : M ⟶ N}
    (h : (Lm π hZ hW).map x = (Lm π hZ hW).map y) : x = y :=
  (dmPullback_existsUnique π hW hZ hπ l he hs hN ((Lm π hZ hW).map y)
    ((dmModuleSquareOfCell π _ π _ (twoFibreProductComm π π) hZ hW hW
      (dmStackFibreProduct_isDeligneMumford π π hW hZ hW)).hom.naturality y)).unique h rfl

/-- Two marked vector bundles are isomorphic on the common space, and on the
common cover the isomorphism is the comparison through the linearized module. -/
theorem commonModuleIso {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} {act : DmStackGroupAction (G := G) X.X X.toBase}
    {Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X.X) (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hZ : IsDeligneMumford Z) (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂)
    (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂) (hW : IsDeligneMumford W)
    {g₁ : StackInGroupoids.Hom Z Z₁} {g₂ : StackInGroupoids.Hom Z Z₂}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X.X} {p₂ : StackInGroupoids.Hom P₂ X.X}
    {π : StackInGroupoids.Hom W Z} {u₁ : StackInGroupoids.Hom W P₁} {u₂ : StackInGroupoids.Hom W P₂}
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    {A : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack A) W)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp π))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp π))
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X.X) ≅ u₁ ≫ p₁)
    (O₁ : DmTorsorActionOverlap q₁ p₁ act) (O₂ : DmTorsorActionOverlap q₂ p₂ act)
    (hO : TransitionsAgree σ₁ σ₂ κ O₁ O₂)
    {M₁ : DifferentialStackModules Z₁} {M₂ : DifferentialStackModules Z₂}
    (hM₁ : (Free Z₁) M₁) (hM₂ : (Free Z₂) M₂) {E : DifferentialStackModules X.X}
    (m : (Lm (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj E ≅
      (Lm act.smul hX hGX).obj E)
    (n₁ : (Lm q₁ hZ₁ hP₁).obj M₁ ⟶ (Lm p₁ hX hP₁).obj E) [IsIso n₁]
    (n₂ : (Lm q₂ hZ₂ hP₂).obj M₂ ⟶ (Lm p₂ hX hP₂).obj E) [IsIso n₂]
    (hn₁ : DmTorsorModuleMarking q₁ p₁ act O₁ hX hP₁ hZ₁ hGX n₁ m)
    (hn₂ : DmTorsorModuleMarking q₂ p₂ act O₂ hX hP₂ hZ₂ hGX n₂ m) :
    ∃ ψ : (Lm g₂ hZ₂ hZ).obj M₂ ≅ (Lm g₁ hZ₁ hZ).obj M₁,
      (Lm π hZ hW).map ψ.hom ≫ (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app M₁ ≫
          (Lm u₁ hP₁ hW).map n₁ =
        (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app M₂ ≫
          (Lm u₂ hP₂ hW).map n₂ ≫
          (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app E := by
  let R := twoFibreProductStack π π
  let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford π π hW hZ hW
  let a : StackInGroupoids.Hom R W := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π
  let b : StackInGroupoids.Hom R W := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π
  let θ := dmModuleSquareOfCell π a π b (twoFibreProductComm π π) hZ hW hW hR
  let x := (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).app M₁ ≪≫
    (Lm u₁ hP₁ hW).mapIso (asIso n₁)
  let y := (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).app M₂ ≪≫
    (Lm u₂ hP₂ hW).mapIso (asIso n₂) ≪≫
    (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).app E
  let φ := y ≪≫ x.symm
  have hφ : φ.hom ≫ x.hom = y.hom := by simp [φ]
  have h : (Lm a hW hR).map φ.hom ≫ θ.hom.app _ = θ.hom.app _ ≫ (Lm b hW hR).map φ.hom :=
    commonModuleMap_compatible hX hGX hZ hZ₁ hZ₂ hP₁ hP₂ hW σ₁ σ₂ κ O₁ O₂ hO m n₁ n₂ hn₁ hn₂
      φ.hom hφ
  have h' : (Lm a hW hR).map φ.inv ≫ θ.hom.app _ = θ.hom.app _ ≫ (Lm b hW hR).map φ.inv := by
    apply (cancel_epi ((Lm a hW hR).map φ.hom)).mp
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, reassoc_of% h, ← Functor.map_comp,
      Iso.hom_inv_id]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have f₁ := dmModulePullback_preserves_isFiniteLocallyFree g₁ hZ₁ hZ M₁ hM₁
  have f₂ := dmModulePullback_preserves_isFiniteLocallyFree g₂ hZ₂ hZ M₂ hM₂
  obtain ⟨ψ, hψ, _⟩ := dmPullback_existsUnique π hW hZ hπ l he hs f₁ φ.hom h
  obtain ⟨ψ', hψ', _⟩ := dmPullback_existsUnique π hW hZ hπ l he hs f₂ φ.inv h'
  refine ⟨⟨ψ, ψ', ?_, ?_⟩, ?_⟩
  · apply dmPullback_injective π hW hZ hπ l he hs f₂
    rw [Functor.map_comp, hψ, hψ', Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · apply dmPullback_injective π hW hZ hπ l he hs f₁
    rw [Functor.map_comp, hψ, hψ', Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  · change (Lm π hZ hW).map ψ ≫ x.hom = y.hom
    rw [hψ, hφ]

end HodgeAtoms
