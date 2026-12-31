module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.transport
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u


namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

set_option backward.isDefEq.respectTransparency false

/-- The unit law of a linearization, written for arbitrary maps: `w` is a section of the
maps `p` and `q`, and `lin` an isomorphism of the pull-backs along `p` and `q`. -/
private def UnitBody {D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (w : StackInGroupoids.Hom X D) (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M) : Prop :=
  (dmModulePullbackId hX).inv.app M ≫
      (dmModulePullbackCongr hX hX e₁).hom.app M ≫
      (dmModulePullbackComp w p hX hD hX).inv.app M ≫
      (dmModulePullback w hD hX).map lin.hom ≫
      (dmModulePullbackComp w q hX hD hX).hom.app M ≫
      (dmModulePullbackCongr hX hX e₂).hom.app M ≫
      (dmModulePullbackId hX).hom.app M
    = 𝟙 M

/-- Two composites of seven maps, the second and sixth of which are components of isomorphisms
of functors, in categories that agree, are equal to matching maps at the same time as soon as
their factors match one by one. The isomorphisms are compared before taking components. -/
private theorem comp_seven_eq_iff {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K}
    {iK' : Category.{u + 1} K'} {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
    (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
    {M : K} {M' : K'} {F₂ G₂ F₆ G₆ : K ⥤ C} {F₂' G₂' F₆' G₆' : K' ⥤ C'}
    {I₂ : F₂ ≅ G₂} {I₂' : F₂' ≅ G₂'} {I₆ : F₆ ≅ G₆} {I₆' : F₆' ≅ G₆'}
    {A₁ A₄ A₅ A₈ : C} {B₁ B₄ B₅ B₈ : C'}
    {f₁ : A₁ ⟶ F₂.obj M} {f₃ : G₂.obj M ⟶ A₄} {f₄ : A₄ ⟶ A₅} {f₅ : A₅ ⟶ F₆.obj M}
    {f₇ : G₆.obj M ⟶ A₈} {f : A₁ ⟶ A₈}
    {g₁ : B₁ ⟶ F₂'.obj M'} {g₃ : G₂'.obj M' ⟶ B₄} {g₄ : B₄ ⟶ B₅} {g₅ : B₅ ⟶ F₆'.obj M'}
    {g₇ : G₆'.obj M' ⟶ B₈} {g : B₁ ⟶ B₈}
    (hM : HEq M M') (hF₂ : HEq F₂ F₂') (hG₂ : HEq G₂ G₂') (hF₆ : HEq F₆ F₆') (hG₆ : HEq G₆ G₆')
    (h₁ : HEq A₁ B₁) (h₄ : HEq A₄ B₄) (h₅ : HEq A₅ B₅) (h₈ : HEq A₈ B₈)
    (k₁ : HEq f₁ g₁) (k₂ : HEq I₂ I₂') (k₃ : HEq f₃ g₃) (k₄ : HEq f₄ g₄) (k₅ : HEq f₅ g₅)
    (k₆ : HEq I₆ I₆') (k₇ : HEq f₇ g₇) (k : HEq f g) :
    f₁ ≫ I₂.hom.app M ≫ f₃ ≫ f₄ ≫ f₅ ≫ I₆.hom.app M ≫ f₇ = f ↔
      g₁ ≫ I₂'.hom.app M' ≫ g₃ ≫ g₄ ≫ g₅ ≫ I₆'.hom.app M' ≫ g₇ = g := by
  subst hK hC
  subst hiK hi
  subst hM hF₂ hG₂ hF₆ hG₆ h₁ h₄ h₅ h₈
  subst k₁ k₂ k₃ k₄ k₅ k₆ k₇ k
  exact Iff.rfl

/-- The unit law of a linearization is the unit law for the unit section, the projection and
the action. -/
private theorem twoTermUnitLaw_iff_unitBody {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    twoTermUnitLaw S G hX action hProd lin ↔
      UnitBody hX hProd action.unitMap (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        action.smul action.unitMap_snd.symm action.one_smul lin := by
  unfold twoTermUnitLaw UnitBody
  refine comp_seven_eq_iff ?hK ?hiK ?hC ?hi ?hM ?hF₂ ?hG₂ ?hF₆ ?hG₆ ?h₁ ?h₄ ?h₅ ?h₈ ?k₁ ?k₂ ?k₃ ?k₄ ?k₅ ?k₆ ?k₇ ?k
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF₂ => as_aux_lemma => exact HEq.rfl
  case hG₂ => as_aux_lemma => exact HEq.rfl
  case hF₆ => as_aux_lemma => exact HEq.rfl
  case hG₆ => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case h₈ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ => as_aux_lemma => exact HEq.rfl
  case k₅ => as_aux_lemma => exact HEq.rfl
  case k₆ => as_aux_lemma => exact HEq.rfl
  case k₇ => as_aux_lemma => exact HEq.rfl
  case k => as_aux_lemma => exact HEq.rfl

/-- The unit law passes along a map of the middle stacks, with every comparison of equal maps
given as a variable together with an equation. -/
private theorem unit_transport_of_eq {D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (k : StackInGroupoids.Hom D' D) (w : StackInGroupoids.Hom X D)
    (w' : StackInGroupoids.Hom X D') (p q : StackInGroupoids.Hom D X)
    (p' q' : StackInGroupoids.Hom D' X)
    (hu : w' ≫ₛ k = w) (hp : p' = k ≫ₛ p) (hq : q' = k ≫ₛ q)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (e₁' : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w' ≫ₛ p')
    (e₂' : w' ≫ₛ q' = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (I₁ : dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX ≅
      dmModulePullback (w ≫ₛ p) hX hX)
    (I₂ : dmModulePullback (w ≫ₛ q) hX hX ≅
      dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)
    (J₁ : dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX ≅
      dmModulePullback (w' ≫ₛ p') hX hX)
    (J₂ : dmModulePullback (w' ≫ₛ q') hX hX ≅
      dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)
    (hI₁ : dmModulePullbackCongr hX hX e₁ = I₁) (hI₂ : dmModulePullbackCongr hX hX e₂ = I₂)
    (hJ₁ : dmModulePullbackCongr hX hX e₁' = J₁) (hJ₂ : dmModulePullbackCongr hX hX e₂' = J₂)
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (lin' : (dmModulePullback p' hX hD').obj M ≅ (dmModulePullback q' hX hD').obj M)
    (hlin : HEq lin'.hom (dmModulePullbackHom k hD' hD hX lin.hom))
    (law : (dmModulePullbackId hX).inv.app M ≫ I₁.hom.app M ≫
        (dmModulePullbackComp w p hX hD hX).inv.app M ≫
        (dmModulePullback w hD hX).map lin.hom ≫
        (dmModulePullbackComp w q hX hD hX).hom.app M ≫ I₂.hom.app M ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M) :
    (dmModulePullbackId hX).inv.app M ≫ J₁.hom.app M ≫
        (dmModulePullbackComp w' p' hX hD' hX).inv.app M ≫
        (dmModulePullback w' hD' hX).map lin'.hom ≫
        (dmModulePullbackComp w' q' hX hD' hX).hom.app M ≫ J₂.hom.app M ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M := by
  subst hI₁ hI₂ hJ₁ hJ₂
  exact dmModulePullback_unitBody_transport hX hD hD' k w w' p q p' q' hu hp hq
    e₁ e₂ e₁' e₂' lin lin' hlin law

/-- The unit law for arbitrary maps, written out with the comparisons of the equal maps as
variables. -/
private theorem unitBody_iff_explicit {D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (w : StackInGroupoids.Hom X D) (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (I₁ : dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX ≅
      dmModulePullback (w ≫ₛ p) hX hX)
    (I₂ : dmModulePullback (w ≫ₛ q) hX hX ≅
      dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)
    (hI₁ : dmModulePullbackCongr hX hX e₁ = I₁) (hI₂ : dmModulePullbackCongr hX hX e₂ = I₂) :
    UnitBody hX hD w p q e₁ e₂ lin ↔
      (dmModulePullbackId hX).inv.app M ≫ I₁.hom.app M ≫
        (dmModulePullbackComp w p hX hD hX).inv.app M ≫
        (dmModulePullback w hD hX).map lin.hom ≫
        (dmModulePullbackComp w q hX hD hX).hom.app M ≫ I₂.hom.app M ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M := by
  unfold UnitBody
  refine comp_seven_eq_iff ?hK ?hiK ?hC ?hi ?hM ?hF₂ ?hG₂ ?hF₆ ?hG₆ ?h₁ ?h₄ ?h₅ ?h₈
    ?k₁ ?k₂ ?k₃ ?k₄ ?k₅ ?k₆ ?k₇ ?k
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF₂ => as_aux_lemma => exact HEq.rfl
  case hG₂ => as_aux_lemma => exact HEq.rfl
  case hF₆ => as_aux_lemma => exact HEq.rfl
  case hG₆ => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case h₈ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ => as_aux_lemma => exact HEq.rfl
  case k₅ => as_aux_lemma => exact HEq.rfl
  case k₇ => as_aux_lemma => exact HEq.rfl
  case k => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact heq_of_eq hI₁
  case k₆ => as_aux_lemma => exact heq_of_eq hI₂

/-- The unit law for arbitrary maps passes along a map of the middle stacks. -/
private theorem unitBody_transport {D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (k : StackInGroupoids.Hom D' D) (w : StackInGroupoids.Hom X D)
    (w' : StackInGroupoids.Hom X D') (p q : StackInGroupoids.Hom D X)
    (p' q' : StackInGroupoids.Hom D' X)
    (hu : w' ≫ₛ k = w) (hp : p' = k ≫ₛ p) (hq : q' = k ≫ₛ q)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (e₁' : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w' ≫ₛ p')
    (e₂' : w' ≫ₛ q' = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (lin' : (dmModulePullback p' hX hD').obj M ≅ (dmModulePullback q' hX hD').obj M)
    (hlin : HEq lin'.hom (dmModulePullbackHom k hD' hD hX lin.hom))
    (law : UnitBody hX hD w p q e₁ e₂ lin) : UnitBody hX hD' w' p' q' e₁' e₂' lin' := by
  obtain ⟨I₁, hI₁⟩ : ∃ I, dmModulePullbackCongr hX hX e₁ = I := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, dmModulePullbackCongr hX hX e₂ = I := ⟨_, rfl⟩
  obtain ⟨J₁, hJ₁⟩ : ∃ I, dmModulePullbackCongr hX hX e₁' = I := ⟨_, rfl⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ I, dmModulePullbackCongr hX hX e₂' = I := ⟨_, rfl⟩
  exact (unitBody_iff_explicit hX hD' w' p' q' e₁' e₂' lin' J₁ J₂ hJ₁ hJ₂).mpr
    (unit_transport_of_eq hX hD hD' k w w' p q p' q' hu hp hq e₁ e₂ e₁' e₂'
      I₁ I₂ J₁ J₂ hI₁ hI₂ hJ₁ hJ₂ lin lin' hlin
      ((unitBody_iff_explicit hX hD w p q e₁ e₂ lin I₁ I₂ hI₁ hI₂).mp law))

/-- The unit law passes to a restricted action: if `lin'` is `lin` pulled back along a map
`k` of action domains compatible with the actions, projections and unit sections. -/
theorem twoTermUnitLaw_of_pullbackHom {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G']
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (action' : DmStackGroupAction (G := G') X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hProd' : IsDeligneMumford (groupSchemeActionProduct G' ⟨X, toBase⟩).X)
    (k : StackInGroupoids.Hom (groupSchemeActionProduct G' ⟨X, toBase⟩).X
      (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hs : action'.smul = k ≫ₛ action.smul)
    (hpr : groupSchemeActionProjectionPseudofunctor G' ⟨X, toBase⟩ =
      k ≫ₛ groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (hu : action'.unitMap ≫ₛ k = action.unitMap)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (lin' : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G' ⟨X, toBase⟩)
        hX hProd').obj M ≅ (dmModulePullback action'.smul hX hProd').obj M)
    (hlin : HEq lin'.hom (dmModulePullbackHom k hProd' hProd hX lin.hom))
    (law : twoTermUnitLaw S G hX action hProd lin) :
    twoTermUnitLaw S G' hX action' hProd' lin' := by
  exact (twoTermUnitLaw_iff_unitBody hX action' hProd' lin').mpr
    (unitBody_transport hX hProd hProd' k action.unitMap action'.unitMap
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) action.smul
      (groupSchemeActionProjectionPseudofunctor G' ⟨X, toBase⟩) action'.smul hu hpr hs
      action.unitMap_snd.symm action.one_smul action'.unitMap_snd.symm action'.one_smul
      lin lin' hlin ((twoTermUnitLaw_iff_unitBody hX action hProd lin).mp law))

/-- The unit condition for functors: a morphism which is the identity up to the identification of
its two ends stays the identity after conjugation by a comparison with the identity functor. -/
private theorem unit_of_heq_id {𝒜 : Type (u + 2)} [Category.{u + 1} 𝒜] {F₀ F₁ F₂ : 𝒜 ⥤ 𝒜}
    (κ : F₀ ≅ 𝟭 𝒜) (I₁ : F₀ ≅ F₁) (I₂ : F₂ ≅ F₀) {M A B : 𝒜} (c₁ : F₁.obj M ⟶ A) (l : A ⟶ B)
    (c₂ : B ⟶ F₂.obj M) (φ : F₁.obj M ⟶ F₂.obj M) (hφ : φ = c₁ ≫ l ≫ c₂) (e₁ : F₀ = F₁)
    (e₂ : F₂ = F₀) (h₁ : I₁ = eqToIso e₁) (h₂ : I₂ = eqToIso e₂) (h : HEq φ (𝟙 (F₀.obj M))) :
    κ.inv.app M ≫ I₁.hom.app M ≫ c₁ ≫ l ≫ c₂ ≫ I₂.hom.app M ≫ κ.hom.app M = 𝟙 M := by
  subst e₁
  subst h₁ h₂ hφ
  cases e₂
  have h' : c₁ ≫ l ≫ c₂ = 𝟙 _ := eq_of_heq h
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  rw [reassoc_of% h']
  exact Iso.inv_hom_id_app κ M

/-- The unit law for arbitrary maps holds when the pull-back of the isomorphism along the unit
section is the identity, up to the identifications of its two ends. -/
private theorem unitBody_of_pullbackHom_heq_id {D X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (w : StackInGroupoids.Hom X D)
    (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (h : HEq (dmModulePullbackHom w hX hD hX lin.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj M))) :
    UnitBody hX hD w p q e₁ e₂ lin := by
  obtain ⟨I₁, hI₁⟩ : ∃ I, dmModulePullbackCongr hX hX e₁ = I := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, dmModulePullbackCongr hX hX e₂ = I := ⟨_, rfl⟩
  exact (unitBody_iff_explicit hX hD w p q e₁ e₂ lin I₁ I₂ hI₁ hI₂).mpr
    (unit_of_heq_id (dmModulePullbackId hX) I₁ I₂ _ _ _ _
      (dmModulePullbackHom_def w hX hD hX lin.hom) _ _
      (hI₁.symm.trans (dmModulePullbackCongr_def hX hX e₁))
      (hI₂.symm.trans (dmModulePullbackCongr_def hX hX e₂)) h)

/-- The unit law of a linearization holds when the pull-back of the linearization along the unit
section is the identity, up to the identifications of its two ends. -/
@[blueprint "dm_linearization_unit_law_of_pullback"]
theorem twoTermUnitLaw_of_pullbackHom_heq_id {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (h : HEq (dmModulePullbackHom action.unitMap hX hProd hX lin.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj M))) :
    twoTermUnitLaw S G hX action hProd lin :=
  (twoTermUnitLaw_iff_unitBody hX action hProd lin).mpr
    (unitBody_of_pullbackHom_heq_id hX hProd action.unitMap
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) action.smul
      action.unitMap_snd.symm action.one_smul lin h)

private theorem unit_heq_of_composite {𝒜 : Type (u + 2)} [Category.{u + 1} 𝒜] {F₀ F₁ F₂ : 𝒜 ⥤ 𝒜}
    (κ : F₀ ≅ 𝟭 𝒜) (I₁ : F₀ ≅ F₁) (I₂ : F₂ ≅ F₀) {M A B : 𝒜} (c₁ : F₁.obj M ⟶ A) (l : A ⟶ B)
    (c₂ : B ⟶ F₂.obj M) (φ : F₁.obj M ⟶ F₂.obj M) (hφ : φ = c₁ ≫ l ≫ c₂) (e₁ : F₀ = F₁)
    (e₂ : F₂ = F₀) (h₁ : I₁ = eqToIso e₁) (h₂ : I₂ = eqToIso e₂)
    (h : κ.inv.app M ≫ I₁.hom.app M ≫ c₁ ≫ l ≫ c₂ ≫ I₂.hom.app M ≫ κ.hom.app M = 𝟙 M) :
    HEq φ (𝟙 (F₀.obj M)) := by
  subst e₁
  subst h₁ h₂ hφ
  cases e₂
  apply heq_of_eq
  rw [← cancel_epi (κ.inv.app M), ← cancel_mono (κ.hom.app M)]
  simpa only [Category.assoc, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Iso.inv_hom_id_app, Functor.id_obj] using h

private theorem unitBody_pullbackHom {D X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (w : StackInGroupoids.Hom X D)
    (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (h : UnitBody hX hD w p q e₁ e₂ lin) :
    HEq (dmModulePullbackHom w hX hD hX lin.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj M)) := by
  obtain ⟨I₁, hI₁⟩ : ∃ I, dmModulePullbackCongr hX hX e₁ = I := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, dmModulePullbackCongr hX hX e₂ = I := ⟨_, rfl⟩
  exact unit_heq_of_composite (dmModulePullbackId hX) I₁ I₂ _ _ _ _
      (dmModulePullbackHom_def w hX hD hX lin.hom) _ _
      (hI₁.symm.trans (dmModulePullbackCongr_def hX hX e₁))
      (hI₂.symm.trans (dmModulePullbackCongr_def hX hX e₂))
    ((unitBody_iff_explicit hX hD w p q e₁ e₂ lin I₁ I₂ hI₁ hI₂).mp h)

/-- Express the unit law as a comparison of pulled-back morphisms. -/
theorem twoTermUnitLaw_pullbackHom {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (h : twoTermUnitLaw S G hX action hProd lin) :
    HEq (dmModulePullbackHom action.unitMap hX hProd hX lin.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj M)) :=
  unitBody_pullbackHom hX hProd action.unitMap
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) action.smul
    action.unitMap_snd.symm action.one_smul lin
    ((twoTermUnitLaw_iff_unitBody hX action hProd lin).mp h)

end HodgeAtoms
