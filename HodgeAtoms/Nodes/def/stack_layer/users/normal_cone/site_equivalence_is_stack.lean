module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import StacksFrontier.CategoryTheory.Sites.Descent.RestrictedBaseDescentData

public noncomputable section

open CategoryTheory Opposite Bicategory Pseudofunctor LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

universe u v u' v' a b

section Helpers

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

theorem pullback_mapComp_eq (G : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (h : Z ⟶ X) (w : g ≫ f = h) :
    (G.op.toPseudofunctor.comp P).mapComp' f.op.toLoc g.op.toLoc h.op.toLoc
        (by subst w; rfl) =
      P.mapComp' (G.map f).op.toLoc (G.map g).op.toLoc (G.map h).op.toLoc
        (by subst w; simp [← Quiver.Hom.comp_toLoc, ← op_comp]) := by
  subst w
  apply Iso.ext
  change P.map₂ _ ≫ P.map₂ _ ≫ (P.mapComp _ _).hom = P.map₂ _ ≫ (P.mapComp _ _).hom
  rw [← P.map₂_comp_assoc]
  congr 2
  exact Subsingleton.elim _ _

theorem pullback_pullHom (G : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    {X₁ X₂ : C} {M₁ : P.obj (.mk (op (G.obj X₁)))} {M₂ : P.obj (.mk (op (G.obj X₂)))}
    {Y : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (P.map (G.map f₁).op.toLoc).toFunctor.obj M₁ ⟶
      (P.map (G.map f₂).op.toLoc).toFunctor.obj M₂)
    {Y' : C} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (F := G.op.toPseudofunctor.comp P) (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂)
        (f₁ := f₁) (f₂ := f₂) φ g gf₁ gf₂ hgf₁ hgf₂ =
      pullHom (F := P) (X₁ := G.obj X₁) (X₂ := G.obj X₂) (M₁ := M₁) (M₂ := M₂)
        (f₁ := G.map f₁) (f₂ := G.map f₂) φ (G.map g) (G.map gf₁) (G.map gf₂)
        (by rw [← G.map_comp, hgf₁]) (by rw [← G.map_comp, hgf₂]) := by
  subst hgf₁ hgf₂
  have h₁ := pullback_mapComp_eq G P f₁ g (g ≫ f₁) rfl
  have h₂ := pullback_mapComp_eq G P f₂ g (g ≫ f₂) rfl
  simp only [pullHom]
  rw [h₁, h₂]
  rfl

theorem pullHom_congr {E : Type*} [Category E]
    {P : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{a, b}}
    {X₁ X₂ : E} {M₁ : P.obj (.mk (op X₁))} {M₂ : P.obj (.mk (op X₂))}
    {Y : E} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (P.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (P.map f₂.op.toLoc).toFunctor.obj M₂)
    {Y' : E} {g g' : Y' ⟶ Y} (hg : g = g') (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (h₁' : g' ≫ f₁ = gf₁) (h₂' : g' ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ h₁ h₂ = pullHom φ g' gf₁ gf₂ h₁' h₂' := by
  subst hg
  rfl

theorem pullHom_comp_pullHom {E : Type*} [Category E]
    {P : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{a, b}}
    {X₁ X₂ X₃ : E} {M₁ : P.obj (.mk (op X₁))} {M₂ : P.obj (.mk (op X₂))}
    {M₃ : P.obj (.mk (op X₃))} {Y : E} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
    (φ : (P.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (P.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (P.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (P.map f₃.op.toLoc).toFunctor.obj M₃)
    {Y' : E} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (h₃ : g ≫ f₃ = gf₃) :
    pullHom φ g gf₁ gf₂ h₁ h₂ ≫ pullHom ψ g gf₂ gf₃ h₂ h₃ =
      pullHom (φ ≫ ψ) g gf₁ gf₃ h₁ h₃ := by
  simp [pullHom, ← reassoc_of% Cat.Hom₂.comp_app]

theorem pullHom_map_eq {E : Type*} [Category E]
    {P : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{a, b}}
    {X : E} {M N : P.obj (.mk (op X))} (φ : M ⟶ N) {Y : E} (f : Y ⟶ X)
    {Y' : E} (g : Y' ⟶ Y) (gf : Y' ⟶ X) (h : g ≫ f = gf) :
    pullHom ((P.map f.op.toLoc).toFunctor.map φ) g gf gf h h =
      (P.map gf.op.toLoc).toFunctor.map φ := by
  simp [pullHom, mapComp'_inv_naturality]

/-- Gluing map of the extension of a descent datum from `C` to `D`. -/
def descentExtendHom (e : C ≌ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (A : (e.functor.op.toPseudofunctor.comp P).DescentData f)
    {Y : D} (q : Y ⟶ e.functor.obj S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ e.functor.obj (X i₁)) (f₂ : Y ⟶ e.functor.obj (X i₂))
    (h₁ : f₁ ≫ e.functor.map (f i₁) = q) (h₂ : f₂ ≫ e.functor.map (f i₂) = q) :
    (P.map f₁.op.toLoc).toFunctor.obj (A.obj i₁) ⟶
      (P.map f₂.op.toLoc).toFunctor.obj (A.obj i₂) :=
  pullHom (F := P) (X₁ := e.functor.obj (X i₁)) (X₂ := e.functor.obj (X i₂))
    (M₁ := A.obj i₁) (M₂ := A.obj i₂)
    (f₁ := e.functor.map (e.functor.preimage (e.counit.app Y ≫ f₁)))
    (f₂ := e.functor.map (e.functor.preimage (e.counit.app Y ≫ f₂)))
    (A.hom (e.functor.preimage (e.counit.app Y ≫ q))
      (e.functor.preimage (e.counit.app Y ≫ f₁)) (e.functor.preimage (e.counit.app Y ≫ f₂))
      (e.functor.map_injective (by simp [h₁])) (e.functor.map_injective (by simp [h₂])))
    (e.counitInv.app Y) f₁ f₂ (by simp) (by simp)

theorem descentExtendHom_eq (e : C ≌ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (A : (e.functor.op.toPseudofunctor.comp P).DescentData f)
    {Y : D} (q : Y ⟶ e.functor.obj S) {i₁ i₂ : ι}
    (f₁ : Y ⟶ e.functor.obj (X i₁)) (f₂ : Y ⟶ e.functor.obj (X i₂))
    (h₁ : f₁ ≫ e.functor.map (f i₁) = q) (h₂ : f₂ ≫ e.functor.map (f i₂) = q)
    {Y₀ : C} (u : Y ⟶ e.functor.obj Y₀) (q₀ : Y₀ ⟶ S)
    (g₁ : Y₀ ⟶ X i₁) (g₂ : Y₀ ⟶ X i₂) (hg₁ : g₁ ≫ f i₁ = q₀) (hg₂ : g₂ ≫ f i₂ = q₀)
    (hu₁ : u ≫ e.functor.map g₁ = f₁) (hu₂ : u ≫ e.functor.map g₂ = f₂) :
    pullHom (F := P) (X₁ := e.functor.obj (X i₁)) (X₂ := e.functor.obj (X i₂))
        (M₁ := A.obj i₁) (M₂ := A.obj i₂)
        (f₁ := e.functor.map g₁) (f₂ := e.functor.map g₂)
        (A.hom q₀ g₁ g₂ hg₁ hg₂) u f₁ f₂ hu₁ hu₂ =
      descentExtendHom e P A q f₁ f₂ h₁ h₂ := by
  subst hg₁
  let t : e.inverse.obj Y ⟶ Y₀ := e.functor.preimage (e.counit.app Y ≫ u)
  have ht : e.functor.map t = e.counit.app Y ≫ u := by simp [t]
  have ht₁ : t ≫ g₁ = e.functor.preimage (e.counit.app Y ≫ f₁) :=
    e.functor.map_injective (by simp [ht, hu₁])
  have ht₂ : t ≫ g₂ = e.functor.preimage (e.counit.app Y ≫ f₂) :=
    e.functor.map_injective (by simp [ht, hu₂])
  have htq : t ≫ g₁ ≫ f i₁ = e.functor.preimage (e.counit.app Y ≫ q) :=
    e.functor.map_injective (by simp [ht, reassoc_of% hu₁, h₁])
  have key := A.pullHom_hom t (g₁ ≫ f i₁) _ htq g₁ g₂ rfl hg₂ _ _ ht₁ ht₂
  have key' := (pullHom_toPseudofunctor_comp P e.functor (M₁ := A.obj i₁) (M₂ := A.obj i₂)
    (A.hom (g₁ ≫ f i₁) g₁ g₂ rfl hg₂) t _ _ ht₁ ht₂).symm.trans key
  have hcomp : e.counitInv.app Y ≫ e.functor.map t = u := by simp [ht]
  unfold descentExtendHom
  rw [← key']
  refine Eq.trans ?_ (Eq.symm (pullHom_pullHom _ _ _ _ _ _ _ _ _ _ _))
  exact pullHom_congr _ hcomp.symm _ _ _ _ _ _

theorem pullHom_self_id {E : Type*} [Category E]
    {P : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{a, b}}
    {X : E} {M : P.obj (.mk (op X))} {Y : E} (f : Y ⟶ X)
    {Y' : E} (g : Y' ⟶ Y) (gf : Y' ⟶ X) (h : g ≫ f = gf) :
    pullHom (𝟙 ((P.map f.op.toLoc).toFunctor.obj M)) g gf gf h h = 𝟙 _ := by
  simp [pullHom, ← Cat.Hom₂.comp_app]

theorem pullHom_comm_of_comm {E : Type*} [Category E]
    {P : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat.{a, b}}
    {X₁ X₂ : E} {M₁ N₁ : P.obj (.mk (op X₁))} {M₂ N₂ : P.obj (.mk (op X₂))}
    (φ₁ : M₁ ⟶ N₁) (φ₂ : M₂ ⟶ N₂) {Y : E} {g₁ : Y ⟶ X₁} {g₂ : Y ⟶ X₂}
    (x : (P.map g₁.op.toLoc).toFunctor.obj M₁ ⟶ (P.map g₂.op.toLoc).toFunctor.obj M₂)
    (y : (P.map g₁.op.toLoc).toFunctor.obj N₁ ⟶ (P.map g₂.op.toLoc).toFunctor.obj N₂)
    (hc : (P.map g₁.op.toLoc).toFunctor.map φ₁ ≫ y =
      x ≫ (P.map g₂.op.toLoc).toFunctor.map φ₂)
    {Y' : E} (u : Y' ⟶ Y) (f₁ : Y' ⟶ X₁) (f₂ : Y' ⟶ X₂)
    (h₁ : u ≫ g₁ = f₁) (h₂ : u ≫ g₂ = f₂) :
    (P.map f₁.op.toLoc).toFunctor.map φ₁ ≫ pullHom y u f₁ f₂ h₁ h₂ =
      pullHom x u f₁ f₂ h₁ h₂ ≫ (P.map f₂.op.toLoc).toFunctor.map φ₂ := by
  rw [← pullHom_map_eq φ₁ g₁ u f₁ h₁, ← pullHom_map_eq φ₂ g₂ u f₂ h₂,
    pullHom_comp_pullHom, pullHom_comp_pullHom, hc]

/-- Extension of a descent datum on `C` to `D` along an equivalence. -/
def descentExtend (e : C ≌ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (A : (e.functor.op.toPseudofunctor.comp P).DescentData f) :
    P.DescentData (fun i => e.functor.map (f i)) where
  obj := A.obj
  hom := fun Y q i₁ i₂ f₁ f₂ h₁ h₂ => descentExtendHom e P A q f₁ f₂ h₁ h₂
  pullHom_hom := by
    intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
    have hf₁' : f₁ ≫ e.functor.map (f i₁) = q := hf₁
    have hf₂' : f₂ ≫ e.functor.map (f i₂) = q := hf₂
    rw [← descentExtendHom_eq e P A q' gf₁ gf₂
        (by rw [← hgf₁, Category.assoc, hf₁', hq]) (by rw [← hgf₂, Category.assoc, hf₂', hq])
        (g ≫ e.counitInv.app Y) (e.functor.preimage (e.counit.app Y ≫ q))
        (e.functor.preimage (e.counit.app Y ≫ f₁)) (e.functor.preimage (e.counit.app Y ≫ f₂))
        (e.functor.map_injective (by simp [hf₁'])) (e.functor.map_injective (by simp [hf₂']))
        (by simp [hgf₁]) (by simp [hgf₂])]
    unfold descentExtendHom
    exact pullHom_pullHom _ _ _ _ _ _ _ _ _ _ _
  hom_self := by
    intro Y q i g hg
    have hg' : g ≫ e.functor.map (f i) = q := hg
    have hself := A.hom_self (e.functor.preimage (e.counit.app Y ≫ q))
      (e.functor.preimage (e.counit.app Y ≫ g)) (e.functor.map_injective (by simp [hg']))
    unfold descentExtendHom
    rw [hself]
    exact pullHom_id' _ _ _
  hom_comp := by
    intro Y q i₁ i₂ i₃ f₁ f₂ f₃ h₁ h₂ h₃
    have h₁' : f₁ ≫ e.functor.map (f i₁) = q := h₁
    have h₂' : f₂ ≫ e.functor.map (f i₂) = q := h₂
    have h₃' : f₃ ≫ e.functor.map (f i₃) = q := h₃
    have hc := A.hom_comp (e.functor.preimage (e.counit.app Y ≫ q))
      (e.functor.preimage (e.counit.app Y ≫ f₁)) (e.functor.preimage (e.counit.app Y ≫ f₂))
      (e.functor.preimage (e.counit.app Y ≫ f₃))
      (e.functor.map_injective (by simp [h₁'])) (e.functor.map_injective (by simp [h₂']))
      (e.functor.map_injective (by simp [h₃']))
    unfold descentExtendHom
    refine (pullHom_comp_pullHom _ _ _ _ _ _ _ _ _).trans ?_
    exact congrArg (fun x => pullHom (F := P) (X₁ := e.functor.obj (X i₁))
      (X₂ := e.functor.obj (X i₃)) (M₁ := A.obj i₁) (M₂ := A.obj i₃)
      (f₁ := e.functor.map (e.functor.preimage (e.counit.app Y ≫ f₁)))
      (f₂ := e.functor.map (e.functor.preimage (e.counit.app Y ≫ f₃)))
      x (e.counitInv.app Y) f₁ f₃ (by simp) (by simp)) hc

theorem descentRestrict_isEquivalence (e : C ≌ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor f).IsEquivalence := by
  have hfaith : ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor f).Faithful := ⟨by
    intro A B φ ψ h
    ext i
    exact congrArg (fun (x : ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor f).obj A ⟶
      ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor f).obj B) => x.hom i) h⟩
  have hfull : ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor f).Full := ⟨by
    intro A B φ
    refine ⟨{ hom := φ.hom, comm := ?_ }, rfl⟩
    intro Y q i₁ i₂ f₁ f₂ h₁ h₂
    have h₁' : f₁ ≫ e.functor.map (f i₁) = q := h₁
    have h₂' : f₂ ≫ e.functor.map (f i₂) = q := h₂
    let q₀ := e.functor.preimage (e.counit.app Y ≫ q)
    let g₁ := e.functor.preimage (e.counit.app Y ≫ f₁)
    let g₂ := e.functor.preimage (e.counit.app Y ≫ f₂)
    have hg₁ : g₁ ≫ f i₁ = q₀ := e.functor.map_injective (by simp [g₁, q₀, h₁'])
    have hg₂ : g₂ ≫ f i₂ = q₀ := e.functor.map_injective (by simp [g₂, q₀, h₂'])
    have hmg₁ : e.functor.map g₁ ≫ e.functor.map (f i₁) = e.functor.map q₀ := by
      rw [← e.functor.map_comp, hg₁]
    have hmg₂ : e.functor.map g₂ ≫ e.functor.map (f i₂) = e.functor.map q₀ := by
      rw [← e.functor.map_comp, hg₂]
    have hu₁ : e.counitInv.app Y ≫ e.functor.map g₁ = f₁ := by simp [g₁]
    have hu₂ : e.counitInv.app Y ≫ e.functor.map g₂ = f₂ := by simp [g₂]
    have huq : e.counitInv.app Y ≫ e.functor.map q₀ = q := by simp [q₀]
    have hc : (P.map (e.functor.map g₁).op.toLoc).toFunctor.map (φ.hom i₁) ≫
          B.hom (e.functor.map q₀) (e.functor.map g₁) (e.functor.map g₂) hmg₁ hmg₂ =
        A.hom (e.functor.map q₀) (e.functor.map g₁) (e.functor.map g₂) hmg₁ hmg₂ ≫
          (P.map (e.functor.map g₂).op.toLoc).toFunctor.map (φ.hom i₂) :=
      φ.comm q₀ g₁ g₂ hg₁ hg₂
    have hA := A.pullHom_hom (e.counitInv.app Y) (e.functor.map q₀) q huq
      (e.functor.map g₁) (e.functor.map g₂) hmg₁ hmg₂ f₁ f₂ hu₁ hu₂
    have hB := B.pullHom_hom (e.counitInv.app Y) (e.functor.map q₀) q huq
      (e.functor.map g₁) (e.functor.map g₂) hmg₁ hmg₂ f₁ f₂ hu₁ hu₂
    have hfin := pullHom_comm_of_comm (P := P) (φ.hom i₁) (φ.hom i₂) _ _ hc
      (e.counitInv.app Y) f₁ f₂ hu₁ hu₂
    exact (congrArg (fun z => (P.map f₁.op.toLoc).toFunctor.map (φ.hom i₁) ≫ z) hB.symm).trans
      (hfin.trans (congrArg (fun z => z ≫ (P.map f₂.op.toLoc).toFunctor.map (φ.hom i₂)) hA))⟩
  have hess : ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor f).EssSurj := ⟨by
    intro A
    refine ⟨descentExtend e P A, ⟨DescentData.isoMk (fun i => Iso.refl _) ?_⟩⟩
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    have h := descentExtendHom_eq e P A (e.functor.map q) (e.functor.map f₁) (e.functor.map f₂)
      (by rw [← e.functor.map_comp, hf₁]) (by rw [← e.functor.map_comp, hf₂])
      (𝟙 _) q f₁ f₂ hf₁ hf₂ (by simp) (by simp)
    have h' := (pullHom_id (F := P) (M₁ := A.obj i₁) (M₂ := A.obj i₂)
      (f₁ := e.functor.map f₁) (f₂ := e.functor.map f₂) (A.hom q f₁ f₂ hf₁ hf₂)).symm.trans h
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact h'⟩
  exact { }

end Helpers

/-- The pullback of a stack along an equivalence of sites is a stack. -/
@[blueprint "site_equivalence_is_stack"]
theorem isStack_of_siteEquivalence
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (hJ : e.functor.inducedTopology K = J)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b}) [P.IsStack K] :
    (e.functor.op.toPseudofunctor.comp P).IsStack J := by
  subst hJ
  refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
  have hK : Sieve.functorPushforward e.functor R ∈ K (e.functor.obj S) :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense e.functor K R).1 hR
  have hgen : Sieve.ofArrows (fun f : R.arrows.category => e.functor.obj f.obj.left)
      (fun f => e.functor.map f.obj.hom) ∈ K (e.functor.obj S) := by
    rw [← Sieve.functorPushforward_ofArrows, Sieve.ofArrows_category', Sieve.generate_sieve]
    exact hK
  have hP : (P.toDescentData (fun i : R.arrows.category => e.functor.map i.obj.hom)).IsEquivalence :=
    P.isEquivalence_toDescentData _ hgen
  have hres : ((Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor
      (fun f : R.arrows.category => f.obj.hom)).IsEquivalence :=
    descentRestrict_isEquivalence e P _
  have hcomp : ((P.toDescentData (fun i : R.arrows.category => e.functor.map i.obj.hom)) ⋙
      (Stacks.CategoryTheory.Pseudofunctor.restrictDescentData P) e.functor (fun f : R.arrows.category => f.obj.hom)).IsEquivalence :=
    inferInstance
  refine ⟨?_⟩
  exact (CategoryTheory.Functor.isEquivalence_iff_of_iso
    ((Stacks.CategoryTheory.Pseudofunctor.toDescentDataCompRestrictDescentDataIso P) e.functor (fun f : R.arrows.category => f.obj.hom))).1 hcomp

end HodgeAtoms.Stack
