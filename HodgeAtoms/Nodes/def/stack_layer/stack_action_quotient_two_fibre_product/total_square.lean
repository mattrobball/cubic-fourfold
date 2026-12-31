module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap_comp_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.total_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.pullback_square_transport

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F₀ F₁ F₂ W : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀}
  {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
  {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) W}

/-- For an action equivalent to the action-diagram 2-fibre product, the square of total
categories of equivariant torsor maps is a 2-pullback. -/
theorem exists_stackActionQuotientTotal_square
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (α : A.action ⟶ (coherentActionTwoFibreProductAction G f g).action)
    (hα : ∀ x, (α.app x).toFunctor.IsEquivalence) :
    ∃ ε : stackActionQuotientTotalMap G (α ≫ coherentActionTwoFibreProductFst G f g) ⋙
          stackActionQuotientTotalMap G f ≅
        stackActionQuotientTotalMap G (α ≫ coherentActionTwoFibreProductSnd G f g) ⋙
          stackActionQuotientTotalMap G g,
      (∀ x, ∃ h, (stackActionQuotientProjection G A₀).map (ε.hom.app x) = eqToHom h) ∧
      (∀ {x y} (n : (stackActionQuotientTotalMap G
            (α ≫ coherentActionTwoFibreProductFst G f g)).obj x ⟶
          (stackActionQuotientTotalMap G
            (α ≫ coherentActionTwoFibreProductFst G f g)).obj y)
        (m : (stackActionQuotientTotalMap G
            (α ≫ coherentActionTwoFibreProductSnd G f g)).obj x ⟶
          (stackActionQuotientTotalMap G
            (α ≫ coherentActionTwoFibreProductSnd G f g)).obj y),
        (stackActionQuotientTotalMap G f).map n ≫ ε.hom.app y =
          ε.hom.app x ≫ (stackActionQuotientTotalMap G g).map m →
          ∃! h : x ⟶ y,
            (stackActionQuotientTotalMap G
              (α ≫ coherentActionTwoFibreProductFst G f g)).map h = n ∧
            (stackActionQuotientTotalMap G
              (α ≫ coherentActionTwoFibreProductSnd G f g)).map h = m) ∧
      ∀ (y : StackActionQuotientTotal G A₁) (c : StackActionQuotientTotal G A₂)
        (ζ : (stackActionQuotientTotalMap G f).obj y ≅
          (stackActionQuotientTotalMap G g).obj c),
        ∃ (z : StackActionQuotientTotal G A)
          (k : y ≅ (stackActionQuotientTotalMap G
            (α ≫ coherentActionTwoFibreProductFst G f g)).obj z)
          (l : c ≅ (stackActionQuotientTotalMap G
            (α ≫ coherentActionTwoFibreProductSnd G f g)).obj z),
          (stackActionQuotientTotalMap G f).map k.hom ≫ ε.hom.app z =
            ζ.hom ≫ (stackActionQuotientTotalMap G g).map l.hom := by
  obtain ⟨ε₀, hv, full, ess⟩ := exists_stackActionQuotientTotal_productSquare G f g
  obtain ⟨θ₁, h1⟩ := stackActionQuotientTotalMap_comp_iso G α
    (coherentActionTwoFibreProductFst G f g)
  obtain ⟨θ₂, h2⟩ := stackActionQuotientTotalMap_comp_iso G α
    (coherentActionTwoFibreProductSnd G f g)
  have := stackActionQuotientTotalMap_isEquivalence G α hα
  obtain ⟨ε, hε, full', ess'⟩ := exists_pullbackSquare_of_equivalence
    (stackActionQuotientTotalMap G α) _ _ _ _ ε₀ _ _ θ₁ θ₂ full ess
  refine ⟨ε, fun x => ?_, full', ess'⟩
  have comp : ∀ {x y z : StackActionQuotientTotal G A₀} {a : x ⟶ y} {b : y ⟶ z},
      (∃ h, (stackActionQuotientProjection G A₀).map a = eqToHom h) →
      (∃ h, (stackActionQuotientProjection G A₀).map b = eqToHom h) →
      ∃ h, (stackActionQuotientProjection G A₀).map (a ≫ b) = eqToHom h := by
    rintro x y z a b ⟨h, e⟩ ⟨h', e'⟩
    exact ⟨h.trans h', by rw [Functor.map_comp, e, e', eqToHom_trans]⟩
  have over : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      {B : CoherentGroupPresheafAction (yonedaGrp.obj G) F} (δ : B.action ⟶ A₀.action)
      {x y : StackActionQuotientTotal G B} (a : x ⟶ y),
      (∃ h, (stackActionQuotientProjection G B).map a = eqToHom h) →
      ∃ h, (stackActionQuotientProjection G A₀).map
        ((stackActionQuotientTotalMap G δ).map a) = eqToHom h := by
    rintro F B δ x y a ⟨h, e⟩
    have e' := Functor.congr_hom (stackActionQuotientTotalMap_comp_projection G δ) a
    rw [Functor.comp_map, e, eqToHom_trans, eqToHom_trans] at e'
    exact ⟨_, e'⟩
  have inv : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      {B : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
      {x y : StackActionQuotientTotal G B} (a : x ≅ y),
      (∃ h, (stackActionQuotientProjection G B).map a.hom = eqToHom h) →
      ∃ h, (stackActionQuotientProjection G B).map a.inv = eqToHom h := by
    rintro F B x y a ⟨h, e⟩
    refine ⟨h.symm, ?_⟩
    rw [← cancel_epi ((stackActionQuotientProjection G B).map a.hom), ← Functor.map_comp,
      a.hom_inv_id, CategoryTheory.Functor.map_id, e, eqToHom_trans, eqToHom_refl]
  rw [hε]
  exact comp (over f _ (inv (θ₁.app x) (h1 x))) (comp (hv _) (over g _ (h2 x)))

end HodgeAtoms.Stack
