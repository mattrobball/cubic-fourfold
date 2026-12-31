module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.body_bridge.unit
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.body_bridge.cocycle
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.body_bridge.unit
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.body_bridge.cocycle

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

set_option backward.isDefEq.respectTransparency false

/-- `twoTermUnitLaw` is equivalent to `LinearizationUnitBody` specialized to the action maps. -/
theorem twoTermUnitLaw_iff_body (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    twoTermUnitLaw S G hX action hProd lin ↔
      LinearizationUnitBody hX hProd action.unitMap
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        action.smul action.unitMap_snd.symm action.one_smul lin := by
  have comp_seven_eq_iff :
      ∀ {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K}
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
        (k₆ : HEq I₆ I₆') (k₇ : HEq f₇ g₇) (k : HEq f g),
        f₁ ≫ I₂.hom.app M ≫ f₃ ≫ f₄ ≫ f₅ ≫ I₆.hom.app M ≫ f₇ = f ↔
          g₁ ≫ I₂'.hom.app M' ≫ g₃ ≫ g₄ ≫ g₅ ≫ I₆'.hom.app M' ≫ g₇ = g := by
    intro K K' C C' iK iK' i i' hK hiK hC hi M M' F₂ G₂ F₆ G₆ F₂' G₂' F₆' G₆'
      I₂ I₂' I₆ I₆' A₁ A₄ A₅ A₈ B₁ B₄ B₅ B₈ f₁ f₃ f₄ f₅ f₇ f g₁ g₃ g₄ g₅ g₇ g
      hM hF₂ hG₂ hF₆ hG₆ h₁ h₄ h₅ h₈ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k
    subst hK hC hiK hi hM hF₂ hG₂ hF₆ hG₆ h₁ h₄ h₅ h₈ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k
    exact Iff.rfl
  unfold twoTermUnitLaw LinearizationUnitBody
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

/-- Heterogeneous equality identifying `twoTermCocycleLeft` with `LinearizationCocycleLeft`. -/
theorem twoTermCocycleLeft_heq_body (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    HEq (twoTermCocycleLeft S G hX action hProd hTriple lin)
      (LinearizationCocycleLeft hX hProd hTriple action.mulWhisker action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) lin) := by
  have comp_four_heq :
      ∀ {C C' : Type (u + 2)} {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
        (hC : C = C') (hi : HEq i i')
        {A₁ A₂ A₃ A₄ A₅ : C} {B₁ B₂ B₃ B₄ B₅ : C'}
        {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄} {f₄ : A₄ ⟶ A₅}
        {g₁ : B₁ ⟶ B₂} {g₂ : B₂ ⟶ B₃} {g₃ : B₃ ⟶ B₄} {g₄ : B₄ ⟶ B₅}
        (h₁ : HEq A₁ B₁) (h₂ : HEq A₂ B₂) (h₃ : HEq A₃ B₃) (h₄ : HEq A₄ B₄) (h₅ : HEq A₅ B₅)
        (k₁ : HEq f₁ g₁) (k₂ : HEq f₂ g₂) (k₃ : HEq f₃ g₃) (k₄ : HEq f₄ g₄),
        HEq (f₁ ≫ f₂ ≫ f₃ ≫ f₄) (g₁ ≫ g₂ ≫ g₃ ≫ g₄) := by
    intro C C' i i' hC hi A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄
      h₁ h₂ h₃ h₄ h₅ k₁ k₂ k₃ k₄
    subst hC hi h₁ h₂ h₃ h₄ h₅ k₁ k₂ k₃ k₄; exact HEq.rfl
  have iso_app_heq :
      ∀ {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K} {iK' : Category.{u + 1} K'}
        {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
        (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
        {F G : K ⥤ C} {F' G' : K' ⥤ C'} {I : F ≅ G} {I' : F' ≅ G'} {M : K} {M' : K'}
        (hF : HEq F F') (hG : HEq G G') (hI : HEq I I') (hM : HEq M M'),
        HEq (I.hom.app M) (I'.hom.app M') := by
    intro K K' C C' iK iK' i i' hK hiK hC hi F G F' G' I I' M M' hF hG hI hM
    subst hK hC hiK hi hF hG hM hI; exact HEq.rfl
  unfold twoTermCocycleLeft LinearizationCocycleLeft
  refine comp_four_heq ?hC ?hi ?h₁ ?h₂ ?h₃ ?h₄ ?h₅ ?k₁ ?k₂ ?k₃ ?k₄
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₂ => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ =>
    refine iso_app_heq ?hK ?hiK ?hC ?hi ?hF ?hG ?hI ?hM
    case hK => as_aux_lemma => exact rfl
    case hiK => as_aux_lemma => exact HEq.rfl
    case hC => as_aux_lemma => exact rfl
    case hi => as_aux_lemma => exact HEq.rfl
    case hF => as_aux_lemma => exact HEq.rfl
    case hG => as_aux_lemma => exact HEq.rfl
    case hI => as_aux_lemma => exact HEq.rfl
    case hM => as_aux_lemma => exact HEq.rfl

/-- Heterogeneous equality identifying `twoTermCocycleToBq` with `LinearizationCocycleToBq`. -/
theorem twoTermCocycleToBq_heq_body (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    HEq (twoTermCocycleToBq S G hX action hProd hTriple lin)
      (LinearizationCocycleToBq hX hProd hTriple action.mulWhisker
        (action.assoc ≫ₛ action.actWhisker) action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) action.mul_smul lin) := by
  have app_comp_four_heq :
      ∀ {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K} {iK' : Category.{u + 1} K'}
        {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
        (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
        {M : K} {M' : K'} {F G : K ⥤ C} {F' G' : K' ⥤ C'} {I : F ≅ G} {I' : F' ≅ G'}
        {A₃ A₄ A₅ : C} {B₃ B₄ B₅ : C'}
        {f₂ : G.obj M ⟶ A₃} {f₃ : A₃ ⟶ A₄} {f₄ : A₄ ⟶ A₅}
        {g₂ : G'.obj M' ⟶ B₃} {g₃ : B₃ ⟶ B₄} {g₄ : B₄ ⟶ B₅}
        (hM : HEq M M') (hF : HEq F F') (hG : HEq G G')
        (h₃ : HEq A₃ B₃) (h₄ : HEq A₄ B₄) (h₅ : HEq A₅ B₅)
        (k₁ : HEq I I') (k₂ : HEq f₂ g₂) (k₃ : HEq f₃ g₃) (k₄ : HEq f₄ g₄),
        HEq (I.hom.app M ≫ f₂ ≫ f₃ ≫ f₄) (I'.hom.app M' ≫ g₂ ≫ g₃ ≫ g₄) := by
    intro K K' C C' iK iK' i i' hK hiK hC hi M M' F G F' G' I I' A₃ A₄ A₅ B₃ B₄ B₅
      f₂ f₃ f₄ g₂ g₃ g₄ hM hF hG h₃ h₄ h₅ k₁ k₂ k₃ k₄
    subst hK hC hiK hi hM hF hG h₃ h₄ h₅ k₁ k₂ k₃ k₄; exact HEq.rfl
  unfold twoTermCocycleToBq LinearizationCocycleToBq
  refine app_comp_four_heq ?hK ?hiK ?hC ?hi ?hM ?hF ?hG ?h₃ ?h₄ ?h₅ ?k₁ ?k₂ ?k₃ ?k₄
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF => as_aux_lemma => exact HEq.rfl
  case hG => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ => as_aux_lemma => exact HEq.rfl

/-- Heterogeneous equality identifying `twoTermCocycleFromRa` with `LinearizationCocycleFromRa`. -/
theorem twoTermCocycleFromRa_heq_body (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    HEq (twoTermCocycleFromRa S G hX action hProd hTriple lin)
      (LinearizationCocycleFromRa hX hProd hTriple action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) lin) := by
  have comp_three_heq :
      ∀ {C C' : Type (u + 2)} {i : CategoryStruct.{u + 1} C} {i' : CategoryStruct.{u + 1} C'}
        (hC : C = C') (hi : HEq i i')
        {A₁ A₂ A₃ A₄ : C} {B₁ B₂ B₃ B₄ : C'}
        {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄}
        {g₁ : B₁ ⟶ B₂} {g₂ : B₂ ⟶ B₃} {g₃ : B₃ ⟶ B₄}
        (h₁ : HEq A₁ B₁) (h₂ : HEq A₂ B₂) (h₃ : HEq A₃ B₃) (h₄ : HEq A₄ B₄)
        (k₁ : HEq f₁ g₁) (k₂ : HEq f₂ g₂) (k₃ : HEq f₃ g₃),
        HEq (f₁ ≫ f₂ ≫ f₃) (g₁ ≫ g₂ ≫ g₃) := by
    intro C C' i i' hC hi A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ h₄ k₁ k₂ k₃
    subst hC hi h₁ h₂ h₃ h₄ k₁ k₂ k₃; exact HEq.rfl
  unfold twoTermCocycleFromRa LinearizationCocycleFromRa
  refine comp_three_heq ?hC ?hi ?h₁ ?h₂ ?h₃ ?h₄ ?k₁ ?k₂ ?k₃
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₂ => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl

/-- `twoTermCocycleLaw` with the middle congruence isomorphism abstracted as a variable. -/
theorem twoTermCocycleLaw_iff_of_eq (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (I : dmModulePullback ((action.assoc ≫ₛ action.actWhisker) ≫ₛ
        groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hTriple ≅
      dmModulePullback (action.faceDrop ≫ₛ action.smul) hX hTriple)
    (hI : dmModulePullbackCongr hX hTriple (equivariantLinearization_hbq S G action) = I) :
    twoTermCocycleLaw S G hX action hProd hTriple lin ↔
      twoTermCocycleLeft S G hX action hProd hTriple lin =
        twoTermCocycleToBq S G hX action hProd hTriple lin ≫ I.hom.app M ≫
          twoTermCocycleFromRa S G hX action hProd hTriple lin := by
  unfold twoTermCocycleLaw
  rw [hI]

/-- `LinearizationCocycleBody` with the middle congruence isomorphism abstracted as a variable. -/
theorem linearizationCocycleBody_iff_of_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (I : dmModulePullback (b ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ a) hX hT)
    (hI : dmModulePullbackCongr hX hT c₃ = I) :
    LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin ↔
      LinearizationCocycleLeft hX hD hT m r a q c₁ lin =
        LinearizationCocycleToBq hX hD hT m b a q c₂ lin ≫ I.hom.app M ≫
          LinearizationCocycleFromRa hX hD hT r a q lin := by
  rw [LinearizationCocycleBody_iff hX hD hT m b r a q c₁ c₂ c₃ lin]
  rw [hI]

/-- Equivalence of the two cocycle forms for any middle comparison isomorphism `I`. -/
theorem twoTermCocycle_forms_iff (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (I : dmModulePullback ((action.assoc ≫ₛ action.actWhisker) ≫ₛ
        groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hTriple ≅
      dmModulePullback (action.faceDrop ≫ₛ action.smul) hX hTriple) :
    twoTermCocycleLeft S G hX action hProd hTriple lin =
        twoTermCocycleToBq S G hX action hProd hTriple lin ≫ I.hom.app M ≫
          twoTermCocycleFromRa S G hX action hProd hTriple lin ↔
    LinearizationCocycleLeft hX hProd hTriple action.mulWhisker action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) lin =
      LinearizationCocycleToBq hX hProd hTriple action.mulWhisker
        (action.assoc ≫ₛ action.actWhisker) action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        action.mul_smul lin ≫ I.hom.app M ≫
        LinearizationCocycleFromRa hX hProd hTriple action.faceDrop action.smul
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) lin := by
  have eq_comp_app_comp_iff :
      ∀ {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K} {iK' : Category.{u + 1} K'}
        {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
        (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
        {M : K} {M' : K'} {F G : K ⥤ C} {F' G' : K' ⥤ C'} {I : F ≅ G} {I' : F' ≅ G'}
        {A₁ A₄ : C} {B₁ B₄ : C'} {f : A₁ ⟶ A₄} {f₁ : A₁ ⟶ F.obj M} {f₃ : G.obj M ⟶ A₄}
        {g : B₁ ⟶ B₄} {g₁ : B₁ ⟶ F'.obj M'} {g₃ : G'.obj M' ⟶ B₄}
        (hM : HEq M M') (hF : HEq F F') (hG : HEq G G') (h₁ : HEq A₁ B₁) (h₄ : HEq A₄ B₄)
        (kI : HEq I I') (k : HEq f g) (k₁ : HEq f₁ g₁) (k₃ : HEq f₃ g₃),
        f = f₁ ≫ I.hom.app M ≫ f₃ ↔ g = g₁ ≫ I'.hom.app M' ≫ g₃ := by
    intro K K' C C' iK iK' i i' hK hiK hC hi M M' F G F' G' I I' A₁ A₄ B₁ B₄ f f₁ f₃ g g₁ g₃
      hM hF hG h₁ h₄ kI k k₁ k₃
    subst hK hC hiK hi hM hF hG h₁ h₄ kI k k₁ k₃; exact Iff.rfl
  refine eq_comp_app_comp_iff ?hK ?hiK ?hC ?hi ?hM ?hF ?hG ?h₁ ?h₄ ?kI ?k ?k₁ ?k₃
  case k => as_aux_lemma => exact twoTermCocycleLeft_heq_body S G hX action hProd hTriple lin
  case k₁ => as_aux_lemma => exact twoTermCocycleToBq_heq_body S G hX action hProd hTriple lin
  case k₃ => as_aux_lemma => exact twoTermCocycleFromRa_heq_body S G hX action hProd hTriple lin
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF => as_aux_lemma => exact HEq.rfl
  case hG => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case kI => as_aux_lemma => exact HEq.rfl

/-- `twoTermCocycleLaw` is equivalent to `LinearizationCocycleBody` specialized to the action maps. -/
theorem twoTermCocycleLaw_iff_body (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    twoTermCocycleLaw S G hX action hProd hTriple lin ↔
      LinearizationCocycleBody hX hProd hTriple action.mulWhisker
        (action.assoc ≫ₛ action.actWhisker) action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
        (equivariantLinearization_hbq S G action) lin := by
  obtain ⟨I, hI⟩ : ∃ I, dmModulePullbackCongr hX hTriple
      (equivariantLinearization_hbq S G action) = I := ⟨_, rfl⟩
  exact (twoTermCocycleLaw_iff_of_eq S G hX action hProd hTriple lin I hI).trans
    ((twoTermCocycle_forms_iff S G hX action hProd hTriple lin I).trans
      (linearizationCocycleBody_iff_of_eq hX hProd hTriple action.mulWhisker
        (action.assoc ≫ₛ action.actWhisker) action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
        (equivariantLinearization_hbq S G action) lin I hI).symm)

end HodgeAtoms
