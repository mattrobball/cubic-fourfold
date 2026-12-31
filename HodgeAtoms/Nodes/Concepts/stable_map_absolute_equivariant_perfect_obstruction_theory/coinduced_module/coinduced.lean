module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.translation
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Coinduced modules and their translation

`p, a : U ⟶ X` are the projection and the action, `q, b, m : T ⟶ U` the faces of the triple product
and `r : Q ⟶ T`, `c : Q ⟶ U` the last two faces of the quadruple product.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "ι(" X ")" => (Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false

variable {X U T Q : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
  (hT : IsDeligneMumford T) (hQ : IsDeligneMumford Q)
  {p a : StackInGroupoids.Hom U X} {q b m : StackInGroupoids.Hom T U}
  {r : StackInGroupoids.Hom Q T} {c : StackInGroupoids.Hom Q U}
  {d₀ d₁ d₂ : StackInGroupoids.Hom T X} {f₀ f₂ f₃ : StackInGroupoids.Hom Q X}
  (hqp : q ≫ₛ p = d₀) (hqa : q ≫ₛ a = d₁) (hbp : b ≫ₛ p = d₁) (hba : b ≫ₛ a = d₂)
  (h₀ : r ≫ₛ d₀ = f₀) (h₂ : r ≫ₛ d₂ = f₂) (hcp : c ≫ₛ p = f₂) (hca : c ≫ₛ a = f₃)

/-- The map `ev : p^* J ⟶ a^* N` presents `J` as the module coinduced from `N`: maps to `J`, maps to
`a^* J` and maps to the pullback of `J` on the triple product are determined by their composites with
the pull-backs of `ev`. -/
structure IsCoinducedModuleEvaluation {J N : Mod(X)}
    (ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N) : Prop where
  /-- Maps `M ⟶ J` are maps `p^* M ⟶ a^* N`. -/
  transpose : ∀ M : Mod(X), Function.Bijective fun h : M ⟶ J =>
    (dmModulePullback p hX hU).map h ≫ ev
  /-- Maps `p^* M ⟶ a^* J` are maps of the pullbacks on the triple product. -/
  face : ∀ M : Mod(X), Function.Bijective
    fun z : (dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj J =>
      dmModulePullbackHomTo hT hU hX q hqp hqa z ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev
  /-- Maps to the pullback of `J` on the triple product are detected on the quadruple product. -/
  quad : ∀ M : Mod(X), Function.Injective
    fun z : (dmModulePullback d₀ hX hT).obj M ⟶ (dmModulePullback d₂ hX hT).obj J =>
      dmModulePullbackHomTo hQ hT hX r h₀ h₂ z ≫ dmModulePullbackHomTo hQ hU hX c hcp hca ev

variable {hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca}

/-- A module isomorphic to a coinduced module is coinduced. -/
theorem IsCoinducedModuleEvaluation.of_iso {J J' N : Mod(X)}
    {ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N}
    (h : IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca ev) (i : J' ≅ J) :
    IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca
      ((dmModulePullback p hX hU).map i.hom ≫ ev) := by
  have key : ∀ {M : Mod(X)} {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
      (t s : StackInGroupoids.Hom W X),
      Function.Bijective fun z : (dmModulePullback t hX hW).obj M ⟶
        (dmModulePullback s hX hW).obj J' => z ≫ (dmModulePullback s hX hW).map i.hom := by
    intro M W hW t s
    exact ⟨fun z z' hz => (cancel_mono _).mp hz, fun w =>
      ⟨w ≫ (dmModulePullback s hX hW).map i.inv, by
        dsimp only
        rw [Category.assoc, ← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]⟩⟩
  refine ⟨fun M => ?_, fun M => ?_, fun M => ?_⟩
  · have e : (fun h : M ⟶ J' => (dmModulePullback p hX hU).map h ≫
        (dmModulePullback p hX hU).map i.hom ≫ ev) =
        (fun h : M ⟶ J => (dmModulePullback p hX hU).map h ≫ ev) ∘ fun h => h ≫ i.hom := by
      funext h
      rw [Function.comp_apply, Functor.map_comp, Category.assoc]
    rw [e]
    exact (h.transpose M).comp ⟨fun z z' hz => (cancel_mono _).mp hz, fun w =>
      ⟨w ≫ i.inv, by dsimp only; rw [Category.assoc, i.inv_hom_id, Category.comp_id]⟩⟩
  · have e : (fun z : (dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj J' =>
        dmModulePullbackHomTo hT hU hX q hqp hqa z ≫
          dmModulePullbackHomTo hT hU hX b hbp hba ((dmModulePullback p hX hU).map i.hom ≫ ev)) =
        (fun z : (dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj J =>
          dmModulePullbackHomTo hT hU hX q hqp hqa z ≫
            dmModulePullbackHomTo hT hU hX b hbp hba ev) ∘
          fun z => z ≫ (dmModulePullback a hX hU).map i.hom := by
      funext z
      rw [Function.comp_apply, dmModulePullbackHomTo_comp hT hU hX q hqp hqa hqa,
        dmModulePullbackHomTo_comp hT hU hX b hbp hbp hba, dmModulePullbackHomTo_map,
        dmModulePullbackHomTo_map, Category.assoc]
    rw [e]
    exact (h.face M).comp (key hU p a)
  · have e : (fun z : (dmModulePullback d₀ hX hT).obj M ⟶ (dmModulePullback d₂ hX hT).obj J' =>
        dmModulePullbackHomTo hQ hT hX r h₀ h₂ z ≫
          dmModulePullbackHomTo hQ hU hX c hcp hca ((dmModulePullback p hX hU).map i.hom ≫ ev)) =
        (fun z : (dmModulePullback d₀ hX hT).obj M ⟶ (dmModulePullback d₂ hX hT).obj J =>
          dmModulePullbackHomTo hQ hT hX r h₀ h₂ z ≫
            dmModulePullbackHomTo hQ hU hX c hcp hca ev) ∘
          fun z => z ≫ (dmModulePullback d₂ hX hT).map i.hom := by
      funext z
      rw [Function.comp_apply, dmModulePullbackHomTo_comp hQ hT hX r h₀ h₂ h₂,
        dmModulePullbackHomTo_comp hQ hU hX c hcp hcp hca, dmModulePullbackHomTo_map,
        dmModulePullbackHomTo_map, Category.assoc]
    rw [e]
    exact (h.quad M).comp (key hT d₀ d₂).1

/-- A module coinduced from `N` is coinduced from every module isomorphic to `N`. -/
theorem IsCoinducedModuleEvaluation.comp_iso {J N N' : Mod(X)}
    {ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N}
    (h : IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca ev) (j : N ≅ N') :
    IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca
      (ev ≫ (dmModulePullback a hX hU).map j.hom) := by
  have key : ∀ {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (s : StackInGroupoids.Hom W X)
      (E : Mod(W)), Function.Bijective fun z : E ⟶ (dmModulePullback s hX hW).obj N =>
        z ≫ (dmModulePullback s hX hW).map j.hom := by
    intro W hW s E
    exact ⟨fun z z' hz => (cancel_mono _).mp hz, fun w =>
      ⟨w ≫ (dmModulePullback s hX hW).map j.inv, by
        dsimp only
        rw [Category.assoc, ← Functor.map_comp, j.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]⟩⟩
  refine ⟨fun M => ?_, fun M => ?_, fun M => ?_⟩
  · have e : (fun h : M ⟶ J => (dmModulePullback p hX hU).map h ≫ ev ≫
        (dmModulePullback a hX hU).map j.hom) =
        (fun z => z ≫ (dmModulePullback a hX hU).map j.hom) ∘
          fun h : M ⟶ J => (dmModulePullback p hX hU).map h ≫ ev := by
      funext h
      rw [Function.comp_apply, Category.assoc]
    rw [e]
    exact (key hU a _).comp (h.transpose M)
  · have e : (fun z : (dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj J =>
        dmModulePullbackHomTo hT hU hX q hqp hqa z ≫
          dmModulePullbackHomTo hT hU hX b hbp hba (ev ≫ (dmModulePullback a hX hU).map j.hom)) =
        (fun z => z ≫ (dmModulePullback d₂ hX hT).map j.hom) ∘
          fun z : (dmModulePullback p hX hU).obj M ⟶ (dmModulePullback a hX hU).obj J =>
            dmModulePullbackHomTo hT hU hX q hqp hqa z ≫
              dmModulePullbackHomTo hT hU hX b hbp hba ev := by
      funext z
      rw [Function.comp_apply, dmModulePullbackHomTo_comp hT hU hX b hbp hba hba,
        dmModulePullbackHomTo_map, Category.assoc]
    rw [e]
    exact (key hT d₂ _).comp (h.face M)
  · have e : (fun z : (dmModulePullback d₀ hX hT).obj M ⟶ (dmModulePullback d₂ hX hT).obj J =>
        dmModulePullbackHomTo hQ hT hX r h₀ h₂ z ≫
          dmModulePullbackHomTo hQ hU hX c hcp hca (ev ≫ (dmModulePullback a hX hU).map j.hom)) =
        (fun z => z ≫ (dmModulePullback f₃ hX hQ).map j.hom) ∘
          fun z : (dmModulePullback d₀ hX hT).obj M ⟶ (dmModulePullback d₂ hX hT).obj J =>
            dmModulePullbackHomTo hQ hT hX r h₀ h₂ z ≫
              dmModulePullbackHomTo hQ hU hX c hcp hca ev := by
      funext z
      rw [Function.comp_apply, dmModulePullbackHomTo_comp hQ hU hX c hcp hca hca,
        dmModulePullbackHomTo_map, Category.assoc]
    rw [e]
    exact (key hQ f₃ _).1.comp (h.quad M)

/-- A coinduced module carries a translation satisfying the unit and cocycle identities, and the
evaluation is equivariant for it. -/
theorem IsCoinducedModuleEvaluation.exists_translation {J N : Mod(X)}
    {ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N}
    (h : IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca ev)
    (hmp : m ≫ₛ p = d₀) (hma : m ≫ₛ a = d₂)
    (m' b' n : StackInGroupoids.Hom Q T) (hrb : r ≫ₛ b = b' ≫ₛ q) (hrm : r ≫ₛ m = m' ≫ₛ q)
    (hmb : m' ≫ₛ b = b' ≫ₛ b) (hbm : b' ≫ₛ m = n ≫ₛ b) (hnq : n ≫ₛ q = r ≫ₛ q)
    (hnm : n ≫ₛ m = m' ≫ₛ m) (hc : m' ≫ₛ b = c)
    (e : StackInGroupoids.Hom X U) (hep : e ≫ₛ p = ι(X)) (hea : e ≫ₛ a = ι(X))
    (s₀ s₁ s₂ : StackInGroupoids.Hom U T) (i : StackInGroupoids.Hom U U)
    (h₀q : s₀ ≫ₛ q = p ≫ₛ e) (h₀b : s₀ ≫ₛ b = ι(U)) (h₀m : s₀ ≫ₛ m = ι(U))
    (h₁q : s₁ ≫ₛ q = ι(U)) (h₁b : s₁ ≫ₛ b = i) (h₁m : s₁ ≫ₛ m = p ≫ₛ e)
    (h₂q : s₂ ≫ₛ q = i) (h₂b : s₂ ≫ₛ b = ι(U)) (h₂m : s₂ ≫ₛ m = a ≫ₛ e)
    (hip : i ≫ₛ p = a) (hia : i ≫ₛ a = p) :
    ∃ x : (dmModulePullback p hX hU).obj J ≅ (dmModulePullback a hX hU).obj J,
      dmModulePullbackHomTo hT hU hX q hqp hqa x.hom ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
        dmModulePullbackHomTo hT hU hX m hmp hma ev ∧
      dmModulePullbackHomTo hX hU hX e hep hea x.hom = 𝟙 _ ∧
      dmModulePullbackHomTo hT hU hX m hma hmp x.inv =
        dmModulePullbackHomTo hT hU hX b hba hbp x.inv ≫
          dmModulePullbackHomTo hT hU hX q hqa hqp x.inv := by
  obtain ⟨x, hx⟩ := (h.face J).2 (dmModulePullbackHomTo hT hU hX m hmp hma ev)
  have hu := translation_unit hX hU hT hqp hmp hqa hbp hba hma ev x hx
    (fun d d' hd => (h.transpose J).1 hd) e hep hea s₀ h₀q h₀b h₀m
  have hcoc := translation_cocycle hX hU hT hQ hqp hmp hqa hbp hba hma ev x hx r m' b' n hrb hrm hmb
    hbm hnq hnm hc h₀ h₂ hcp hca (fun z z' hz => h.quad J hz)
  have hi := translation_isIso hX hU hT hqp hmp hqa hbp hba hma x hcoc e hep hea hu s₁ s₂ i h₁q h₁b
    h₁m h₂q h₂b h₂m hip hia
  refine ⟨asIso x, hx, hu, ?_⟩
  -- invert the cocycle identity
  have inv_to : ∀ (t : StackInGroupoids.Hom T U) {k l : StackInGroupoids.Hom T X}
      (hk : t ≫ₛ p = k) (hl : t ≫ₛ a = l),
      dmModulePullbackHomTo hT hU hX t hk hl x ≫ dmModulePullbackHomTo hT hU hX t hl hk (inv x) =
        𝟙 _ ∧
      dmModulePullbackHomTo hT hU hX t hl hk (inv x) ≫ dmModulePullbackHomTo hT hU hX t hk hl x =
        𝟙 _ := by
    intro t k l hk hl
    constructor
    · rw [← dmModulePullbackHomTo_comp hT hU hX t hk hl hk, IsIso.hom_inv_id,
        dmModulePullbackHomTo_id]
    · rw [← dmModulePullbackHomTo_comp hT hU hX t hl hk hl, IsIso.inv_hom_id,
        dmModulePullbackHomTo_id]
  rw [asIso_inv]
  calc dmModulePullbackHomTo hT hU hX m hma hmp (inv x)
      = dmModulePullbackHomTo hT hU hX b hba hbp (inv x) ≫
          dmModulePullbackHomTo hT hU hX q hqa hqp (inv x) ≫
          (dmModulePullbackHomTo hT hU hX q hqp hqa x ≫
            dmModulePullbackHomTo hT hU hX b hbp hba x) ≫
          dmModulePullbackHomTo hT hU hX m hma hmp (inv x) := by
        rw [Category.assoc, reassoc_of% (inv_to q hqp hqa).2, reassoc_of% (inv_to b hbp hba).2]
    _ = _ := by rw [hcoc, (inv_to m hmp hma).1, Category.comp_id]

/-- Translation is natural for maps of coinduced modules which come from maps of the modules being
coinduced. -/
theorem IsCoinducedModuleEvaluation.translation_naturality {J J' N N' : Mod(X)}
    {ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N}
    {ev' : (dmModulePullback p hX hU).obj J' ⟶ (dmModulePullback a hX hU).obj N'}
    (h : IsCoinducedModuleEvaluation hX hU hT hQ hqp hqa hbp hba h₀ h₂ hcp hca ev')
    (hmp : m ≫ₛ p = d₀) (hma : m ≫ₛ a = d₂)
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (x' : (dmModulePullback p hX hU).obj J' ⟶ (dmModulePullback a hX hU).obj J')
    (hx : dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
      dmModulePullbackHomTo hT hU hX m hmp hma ev)
    (hx' : dmModulePullbackHomTo hT hU hX q hqp hqa x' ≫
      dmModulePullbackHomTo hT hU hX b hbp hba ev' = dmModulePullbackHomTo hT hU hX m hmp hma ev')
    (δ : J ⟶ J') (d : N ⟶ N')
    (hδ : (dmModulePullback p hX hU).map δ ≫ ev' = ev ≫ (dmModulePullback a hX hU).map d) :
    (dmModulePullback p hX hU).map δ ≫ x' = x ≫ (dmModulePullback a hX hU).map δ :=
  HodgeAtoms.translation_naturality hX hU hT hqp hmp hqa hbp hba hma ev ev' x x' hx hx'
    (fun _ _ hz => (h.face J).1 hz) δ d hδ

end HodgeAtoms
