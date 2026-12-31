module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Translation on a coinduced module

`U` is the action product with projection `p` and action `a`, `T` the triple product with faces
`q : (g, h, x) ↦ (h, x)`, `b : (g, h, x) ↦ (g, h x)` and `m : (g, h, x) ↦ (g h, x)`. A module `J` on
`X` with a map `ev : p^* J ⟶ a^* N` detecting maps carries a translation `x : p^* J ⟶ a^* J`
determined by `q^* x ≫ b^* ev = m^* ev`.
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
  {d₀ d₁ d₂ : StackInGroupoids.Hom T X}
  (hqp : q ≫ₛ p = d₀) (hmp : m ≫ₛ p = d₀) (hqa : q ≫ₛ a = d₁) (hbp : b ≫ₛ p = d₁)
  (hba : b ≫ₛ a = d₂) (hma : m ≫ₛ a = d₂)

/-- Two maps `T ⟶ T'` of stacks followed by a map to `X`, rebracketed. -/
private theorem va {A B C D : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B)
    (g : StackInGroupoids.Hom B C) (h : StackInGroupoids.Hom C D) :
    (f ≫ₛ g) ≫ₛ h = f ≫ₛ (g ≫ₛ h) := Category.assoc (obj := StackInGroupoids.{u}) f g h

private theorem v1 {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B) :
    ι(A) ≫ₛ f = f := Category.id_comp (obj := StackInGroupoids.{u}) f

/-- The pull-back to the unit section of a map satisfying the translation equation is the
identity. -/
theorem translation_unit {J N : Mod(X)}
    (ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N)
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (hx : dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
      dmModulePullbackHomTo hT hU hX m hmp hma ev)
    (hev : ∀ d d' : J ⟶ J, (dmModulePullback p hX hU).map d ≫ ev =
      (dmModulePullback p hX hU).map d' ≫ ev → d = d')
    (e : StackInGroupoids.Hom X U) (hep : e ≫ₛ p = ι(X)) (hea : e ≫ₛ a = ι(X))
    (s : StackInGroupoids.Hom U T) (hsq : s ≫ₛ q = p ≫ₛ e) (hsb : s ≫ₛ b = ι(U))
    (hsm : s ≫ₛ m = ι(U)) :
    dmModulePullbackHomTo hX hU hX e hep hea x = 𝟙 _ := by
  have hp1 : p ≫ₛ ι(X) = p := Category.comp_id (obj := StackInGroupoids.{u}) p
  have e₀ : s ≫ₛ d₀ = p := by rw [← hmp, ← va, hsm, v1]
  have e₁ : s ≫ₛ d₁ = p := by rw [← hbp, ← va, hsb, v1]
  have e₂ : s ≫ₛ d₂ = a := by rw [← hba, ← va, hsb, v1]
  have k₁ : (p ≫ₛ e) ≫ₛ p = p := by rw [va, hep, hp1]
  have k₂ : (p ≫ₛ e) ≫ₛ a = p := by rw [va, hea, hp1]
  -- pull the translation equation back along `(g, x) ↦ (g, 1, x)`
  have h := congrArg (dmModulePullbackHomTo hU hT hX s e₀ e₂) hx
  rw [dmModulePullbackHomTo_comp hU hT hX s e₀ e₁ e₂,
    dmModulePullbackHomTo_to hU hT hU hX s q hsq hqp hqa e₀ e₁ k₁ k₂,
    dmModulePullbackHomTo_to hU hT hU hX s b hsb hbp hba e₁ e₂ (v1 _) (v1 _),
    dmModulePullbackHomTo_to hU hT hU hX s m hsm hmp hma e₀ e₂ (v1 _) (v1 _),
    dmModulePullbackHomTo_along_id hU hX,
    ← dmModulePullbackHomTo_to hU hX hU hX p e rfl hep hea hp1 hp1 k₁ k₂] at h
  have hF : (dmModulePullback ι(X) hX hX).Full := Functor.Full.of_iso (dmModulePullbackId hX).symm
  obtain ⟨d, hd⟩ := hF.map_surjective (dmModulePullbackHomTo hX hU hX e hep hea x)
  rw [← hd] at h ⊢
  rw [dmModulePullbackHomTo_map] at h
  have hd1 : d = 𝟙 J := hev d (𝟙 J) (by rw [h, CategoryTheory.Functor.map_id, Category.id_comp])
  rw [hd1, CategoryTheory.Functor.map_id]

/-- The cocycle identity for a map satisfying the translation equation, checked on the quadruple
product `Q` with faces `r`, `m'`, `b'`, `n`. -/
theorem translation_cocycle {J N : Mod(X)}
    (ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N)
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (hx : dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
      dmModulePullbackHomTo hT hU hX m hmp hma ev)
    (r m' b' n : StackInGroupoids.Hom Q T) (hrb : r ≫ₛ b = b' ≫ₛ q) (hrm : r ≫ₛ m = m' ≫ₛ q)
    (hmb : m' ≫ₛ b = b' ≫ₛ b) (hbm : b' ≫ₛ m = n ≫ₛ b) (hnq : n ≫ₛ q = r ≫ₛ q)
    (hnm : n ≫ₛ m = m' ≫ₛ m) {c : StackInGroupoids.Hom Q U} (hc : m' ≫ₛ b = c)
    {f₀ f₂ f₃ : StackInGroupoids.Hom Q X} (h₀ : r ≫ₛ d₀ = f₀) (h₂ : r ≫ₛ d₂ = f₂)
    (hcp : c ≫ₛ p = f₂) (hca : c ≫ₛ a = f₃)
    (hinj : ∀ z z' : (dmModulePullback d₀ hX hT).obj J ⟶ (dmModulePullback d₂ hX hT).obj J,
      dmModulePullbackHomTo hQ hT hX r h₀ h₂ z ≫ dmModulePullbackHomTo hQ hU hX c hcp hca ev =
        dmModulePullbackHomTo hQ hT hX r h₀ h₂ z' ≫ dmModulePullbackHomTo hQ hU hX c hcp hca ev →
          z = z') :
    dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba x =
      dmModulePullbackHomTo hT hU hX m hmp hma x := by
  -- the four vertices of the quadruple product
  obtain ⟨f₁, h₁⟩ : ∃ f₁, r ≫ₛ d₁ = f₁ := ⟨_, rfl⟩
  have m₀ : m' ≫ₛ d₀ = f₀ := by rw [← hqp, ← va, ← hrm, va, hmp, h₀]
  have m₁ : m' ≫ₛ d₁ = f₂ := by rw [← hqa, ← va, ← hrm, va, hma, h₂]
  have m₂ : m' ≫ₛ d₂ = f₃ := by rw [← hba, ← va, hc, hca]
  have b₀ : b' ≫ₛ d₀ = f₁ := by rw [← hqp, ← va, ← hrb, va, hbp, h₁]
  have b₁ : b' ≫ₛ d₁ = f₂ := by rw [← hqa, ← va, ← hrb, va, hba, h₂]
  have b₂ : b' ≫ₛ d₂ = f₃ := by rw [← hba, ← va, ← hmb, hc, hca]
  have n₀ : n ≫ₛ d₀ = f₀ := by rw [← hqp, ← va, hnq, va, hqp, h₀]
  have n₁ : n ≫ₛ d₁ = f₁ := by rw [← hqa, ← va, hnq, va, hqa, h₁]
  have n₂ : n ≫ₛ d₂ = f₃ := by rw [← hma, ← va, hnm, va, hma, m₂]
  have hb : b' ≫ₛ b = c := hmb.symm.trans hc
  -- the translation equation on the three faces used
  have km := congrArg (dmModulePullbackHomTo hQ hT hX m' m₀ m₂) hx
  have kb := congrArg (dmModulePullbackHomTo hQ hT hX b' b₀ b₂) hx
  have kn := congrArg (dmModulePullbackHomTo hQ hT hX n n₀ n₂) hx
  rw [dmModulePullbackHomTo_comp hQ hT hX m' m₀ m₁ m₂,
    dmModulePullbackHomTo_to hQ hT hU hX m' b hc hbp hba m₁ m₂ hcp hca] at km
  rw [dmModulePullbackHomTo_comp hQ hT hX b' b₀ b₁ b₂,
    dmModulePullbackHomTo_to hQ hT hU hX b' b hb hbp hba b₁ b₂ hcp hca] at kb
  rw [dmModulePullbackHomTo_comp hQ hT hX n n₀ n₁ n₂] at kn
  -- the same composite of faces read in two ways
  have w₁ : dmModulePullbackHomTo hQ hT hX r h₀ h₂ (dmModulePullbackHomTo hT hU hX m hmp hma x) =
      dmModulePullbackHomTo hQ hT hX m' m₀ m₁ (dmModulePullbackHomTo hT hU hX q hqp hqa x) :=
    (dmModulePullbackHomTo_to hQ hT hU hX r m hrm hmp hma h₀ h₂
      (by rw [va, hqp, m₀]) (by rw [va, hqa, m₁]) x).trans
    (dmModulePullbackHomTo_to hQ hT hU hX m' q rfl hqp hqa m₀ m₁ _ _ x).symm
  have w₂ : dmModulePullbackHomTo hQ hT hX r h₁ h₂ (dmModulePullbackHomTo hT hU hX b hbp hba x) =
      dmModulePullbackHomTo hQ hT hX b' b₀ b₁ (dmModulePullbackHomTo hT hU hX q hqp hqa x) :=
    (dmModulePullbackHomTo_to hQ hT hU hX r b hrb hbp hba h₁ h₂
      (by rw [va, hqp, b₀]) (by rw [va, hqa, b₁]) x).trans
    (dmModulePullbackHomTo_to hQ hT hU hX b' q rfl hqp hqa b₀ b₁ _ _ x).symm
  have w₃ : dmModulePullbackHomTo hQ hT hX r h₀ h₁ (dmModulePullbackHomTo hT hU hX q hqp hqa x) =
      dmModulePullbackHomTo hQ hT hX n n₀ n₁ (dmModulePullbackHomTo hT hU hX q hqp hqa x) :=
    (dmModulePullbackHomTo_to hQ hT hU hX r q hnq.symm hqp hqa h₀ h₁
      (by rw [va, hqp, n₀]) (by rw [va, hqa, n₁]) x).trans
    (dmModulePullbackHomTo_to hQ hT hU hX n q rfl hqp hqa n₀ n₁ _ _ x).symm
  have w₄ : dmModulePullbackHomTo hQ hT hX b' b₀ b₂ (dmModulePullbackHomTo hT hU hX m hmp hma ev) =
      dmModulePullbackHomTo hQ hT hX n n₁ n₂ (dmModulePullbackHomTo hT hU hX b hbp hba ev) :=
    (dmModulePullbackHomTo_to hQ hT hU hX b' m hbm hmp hma b₀ b₂
      (by rw [va, hbp, n₁]) (by rw [va, hba, n₂]) ev).trans
    (dmModulePullbackHomTo_to hQ hT hU hX n b rfl hbp hba n₁ n₂ _ _ ev).symm
  have w₅ : dmModulePullbackHomTo hQ hT hX n n₀ n₂ (dmModulePullbackHomTo hT hU hX m hmp hma ev) =
      dmModulePullbackHomTo hQ hT hX m' m₀ m₂ (dmModulePullbackHomTo hT hU hX m hmp hma ev) :=
    (dmModulePullbackHomTo_to hQ hT hU hX n m hnm hmp hma n₀ n₂
      (by rw [va, hmp, m₀]) (by rw [va, hma, m₂]) ev).trans
    (dmModulePullbackHomTo_to hQ hT hU hX m' m rfl hmp hma m₀ m₂ _ _ ev).symm
  apply hinj
  rw [dmModulePullbackHomTo_comp hQ hT hX r h₀ h₁ h₂, Category.assoc, w₁, w₂, w₃, kb, w₄, kn, w₅, km]

/-- A translation satisfying the unit and cocycle identities is invertible, with inverse its
pull-back along `(g, x) ↦ (g⁻¹, g x)`. -/
theorem translation_isIso {J : Mod(X)}
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (hx : dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba x =
      dmModulePullbackHomTo hT hU hX m hmp hma x)
    (e : StackInGroupoids.Hom X U) (hep : e ≫ₛ p = ι(X)) (hea : e ≫ₛ a = ι(X))
    (hu : dmModulePullbackHomTo hX hU hX e hep hea x = 𝟙 _)
    (s₁ s₂ : StackInGroupoids.Hom U T) (i : StackInGroupoids.Hom U U)
    (h₁q : s₁ ≫ₛ q = ι(U)) (h₁b : s₁ ≫ₛ b = i) (h₁m : s₁ ≫ₛ m = p ≫ₛ e)
    (h₂q : s₂ ≫ₛ q = i) (h₂b : s₂ ≫ₛ b = ι(U)) (h₂m : s₂ ≫ₛ m = a ≫ₛ e)
    (hip : i ≫ₛ p = a) (hia : i ≫ₛ a = p) : IsIso x := by
  have r1 : ∀ f : StackInGroupoids.Hom U X, f ≫ₛ ι(X) = f :=
    fun f => Category.comp_id (obj := StackInGroupoids.{u}) f
  -- the translation pulled back along `(g, x) ↦ (1, x)` is the identity
  have unit_at : ∀ (f : StackInGroupoids.Hom U X) (h₁ : (f ≫ₛ e) ≫ₛ p = f)
      (h₂ : (f ≫ₛ e) ≫ₛ a = f), dmModulePullbackHomTo hU hU hX (f ≫ₛ e) h₁ h₂ x = 𝟙 _ := by
    intro f h₁ h₂
    rw [← dmModulePullbackHomTo_to hU hX hU hX f e rfl hep hea (r1 f) (r1 f) h₁ h₂, hu,
      dmModulePullbackHomTo_id]
  have a₀ : s₁ ≫ₛ d₀ = p := by rw [← hqp, ← va, h₁q, v1]
  have a₁ : s₁ ≫ₛ d₁ = a := by rw [← hqa, ← va, h₁q, v1]
  have a₂ : s₁ ≫ₛ d₂ = p := by rw [← hba, ← va, h₁b, hia]
  have c₀ : s₂ ≫ₛ d₀ = a := by rw [← hqp, ← va, h₂q, hip]
  have c₁ : s₂ ≫ₛ d₁ = p := by rw [← hqa, ← va, h₂q, hia]
  have c₂ : s₂ ≫ₛ d₂ = a := by rw [← hba, ← va, h₂b, v1]
  have k₁ := congrArg (dmModulePullbackHomTo hU hT hX s₁ a₀ a₂) hx
  have k₂ := congrArg (dmModulePullbackHomTo hU hT hX s₂ c₀ c₂) hx
  rw [dmModulePullbackHomTo_comp hU hT hX s₁ a₀ a₁ a₂,
    dmModulePullbackHomTo_to hU hT hU hX s₁ q h₁q hqp hqa a₀ a₁ (v1 _) (v1 _),
    dmModulePullbackHomTo_to hU hT hU hX s₁ b h₁b hbp hba a₁ a₂ hip hia,
    dmModulePullbackHomTo_to hU hT hU hX s₁ m h₁m hmp hma a₀ a₂
      (by rw [va, hep, r1]) (by rw [va, hea, r1]),
    dmModulePullbackHomTo_along_id hU hX, unit_at] at k₁
  rw [dmModulePullbackHomTo_comp hU hT hX s₂ c₀ c₁ c₂,
    dmModulePullbackHomTo_to hU hT hU hX s₂ q h₂q hqp hqa c₀ c₁ hip hia,
    dmModulePullbackHomTo_to hU hT hU hX s₂ b h₂b hbp hba c₁ c₂ (v1 _) (v1 _),
    dmModulePullbackHomTo_to hU hT hU hX s₂ m h₂m hmp hma c₀ c₂
      (by rw [va, hep, r1]) (by rw [va, hea, r1]),
    dmModulePullbackHomTo_along_id hU hX, unit_at] at k₂
  exact ⟨_, k₁, k₂⟩

/-- Translations are natural in the module being coinduced. -/
theorem translation_naturality {J J' N N' : Mod(X)}
    (ev : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj N)
    (ev' : (dmModulePullback p hX hU).obj J' ⟶ (dmModulePullback a hX hU).obj N')
    (x : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J)
    (x' : (dmModulePullback p hX hU).obj J' ⟶ (dmModulePullback a hX hU).obj J')
    (hx : dmModulePullbackHomTo hT hU hX q hqp hqa x ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev =
      dmModulePullbackHomTo hT hU hX m hmp hma ev)
    (hx' : dmModulePullbackHomTo hT hU hX q hqp hqa x' ≫
      dmModulePullbackHomTo hT hU hX b hbp hba ev' = dmModulePullbackHomTo hT hU hX m hmp hma ev')
    (hinj : ∀ z z' : (dmModulePullback p hX hU).obj J ⟶ (dmModulePullback a hX hU).obj J',
      dmModulePullbackHomTo hT hU hX q hqp hqa z ≫ dmModulePullbackHomTo hT hU hX b hbp hba ev' =
        dmModulePullbackHomTo hT hU hX q hqp hqa z' ≫
          dmModulePullbackHomTo hT hU hX b hbp hba ev' → z = z')
    (δ : J ⟶ J') (d : N ⟶ N')
    (hδ : (dmModulePullback p hX hU).map δ ≫ ev' = ev ≫ (dmModulePullback a hX hU).map d) :
    (dmModulePullback p hX hU).map δ ≫ x' = x ≫ (dmModulePullback a hX hU).map δ := by
  apply hinj
  have km := congrArg (dmModulePullbackHomTo hT hU hX m hmp hma) hδ
  have kb := congrArg (dmModulePullbackHomTo hT hU hX b hbp hba) hδ
  rw [dmModulePullbackHomTo_comp hT hU hX m hmp hmp hma,
    dmModulePullbackHomTo_comp hT hU hX m hmp hma hma, dmModulePullbackHomTo_map,
    dmModulePullbackHomTo_map] at km
  rw [dmModulePullbackHomTo_comp hT hU hX b hbp hbp hba,
    dmModulePullbackHomTo_comp hT hU hX b hbp hba hba, dmModulePullbackHomTo_map,
    dmModulePullbackHomTo_map] at kb
  rw [dmModulePullbackHomTo_comp hT hU hX q hqp hqp hqa,
    dmModulePullbackHomTo_comp hT hU hX q hqp hqa hqa, dmModulePullbackHomTo_map,
    dmModulePullbackHomTo_map, Category.assoc, Category.assoc, hx', kb, km, ← hx, Category.assoc]

end HodgeAtoms
