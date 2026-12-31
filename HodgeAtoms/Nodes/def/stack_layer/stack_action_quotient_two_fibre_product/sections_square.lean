module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.groth_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.sections_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.postcomp

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F₀ F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀}
  {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
  {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}

/-- The square of equivariant-map categories for the action-diagram fibre product is a
2-pullback, at a fixed torsor, for given fibre and total squares. -/
theorem exists_coherentEquivariantMaps_fibre_square_of
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (εf : coherentActionTwoFibreProductFst G f g ≫ f ≅
      coherentActionTwoFibreProductSnd G f g ≫ g)
    (E : Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductFst G f g) ⋙
          Pseudofunctor.Grothendieck.map f ≅
        Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductSnd G f g) ⋙
          Pseudofunctor.Grothendieck.map g)
    (hEcomp : ∀ x, E.hom.app x =
      (⟨𝟙 x.base, (A₀.action.mapId ⟨x.base⟩).hom.toNatTrans.app _ ≫
        (εf.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber⟩ :
        (Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductFst G f g) ⋙
            Pseudofunctor.Grothendieck.map f).obj x ⟶
          (Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductSnd G f g) ⋙
            Pseudofunctor.Grothendieck.map g).obj x))
    (hvert : ∀ x, ∃ h, (Pseudofunctor.Grothendieck.forget A₀.action).map (E.hom.app x) =
      eqToHom h)
    (gfull : ∀ {x y : (Pseudofunctor.Grothendieck
          (coherentActionTwoFibreProductAction G f g).action)}
        (n : (Pseudofunctor.Grothendieck.map
            (coherentActionTwoFibreProductFst G f g)).obj x ⟶
          (Pseudofunctor.Grothendieck.map
            (coherentActionTwoFibreProductFst G f g)).obj y)
        (m : (Pseudofunctor.Grothendieck.map
            (coherentActionTwoFibreProductSnd G f g)).obj x ⟶
          (Pseudofunctor.Grothendieck.map
            (coherentActionTwoFibreProductSnd G f g)).obj y),
        (Pseudofunctor.Grothendieck.map f).map n ≫ E.hom.app y =
          E.hom.app x ≫ (Pseudofunctor.Grothendieck.map g).map m →
          ∃! h : x ⟶ y,
            (Pseudofunctor.Grothendieck.map
              (coherentActionTwoFibreProductFst G f g)).map h = n ∧
            (Pseudofunctor.Grothendieck.map
              (coherentActionTwoFibreProductSnd G f g)).map h = m)
    (gess : ∀ (y : Pseudofunctor.Grothendieck A₁.action)
        (c : Pseudofunctor.Grothendieck A₂.action)
        (ζ : (Pseudofunctor.Grothendieck.map f).obj y ≅
          (Pseudofunctor.Grothendieck.map g).obj c),
        (∃ h, (Pseudofunctor.Grothendieck.forget A₀.action).map ζ.hom = eqToHom h) →
        ∃ (z : Pseudofunctor.Grothendieck
            (coherentActionTwoFibreProductAction G f g).action)
          (a : y ≅ (Pseudofunctor.Grothendieck.map
            (coherentActionTwoFibreProductFst G f g)).obj z)
          (d : c ≅ (Pseudofunctor.Grothendieck.map
            (coherentActionTwoFibreProductSnd G f g)).obj z),
          (Pseudofunctor.Grothendieck.map f).map a.hom ≫ E.hom.app z =
            ζ.hom ≫ (Pseudofunctor.Grothendieck.map g).map d.hom ∧
          ∃ h, (Pseudofunctor.Grothendieck.forget A₀.action).map
            ((Pseudofunctor.Grothendieck.map f).map a.hom) = eqToHom h)
    (Q : Mod (Over S) G.X) :
    ∃ ε' : coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductFst G f g) Q ⋙
          coherentEquivariantMapsPostcomp G f Q ≅
        coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductSnd G f g) Q ⋙
          coherentEquivariantMapsPostcomp G g Q,
      (∀ Φ d, ∃ h₁ h₂, ((ε'.hom.app Φ).1).app d =
        eqToHom h₁ ≫ E.hom.app (Φ.1.obj d) ≫ eqToHom h₂) ∧
      (∀ {x y} (n : (coherentEquivariantMapsPostcomp G
            (coherentActionTwoFibreProductFst G f g) Q).obj x ⟶
          (coherentEquivariantMapsPostcomp G
            (coherentActionTwoFibreProductFst G f g) Q).obj y)
        (m : (coherentEquivariantMapsPostcomp G
            (coherentActionTwoFibreProductSnd G f g) Q).obj x ⟶
          (coherentEquivariantMapsPostcomp G
            (coherentActionTwoFibreProductSnd G f g) Q).obj y),
        (coherentEquivariantMapsPostcomp G f Q).map n ≫ ε'.hom.app y =
          ε'.hom.app x ≫ (coherentEquivariantMapsPostcomp G g Q).map m →
          ∃! h : x ⟶ y,
            (coherentEquivariantMapsPostcomp G
              (coherentActionTwoFibreProductFst G f g) Q).map h = n ∧
            (coherentEquivariantMapsPostcomp G
              (coherentActionTwoFibreProductSnd G f g) Q).map h = m) ∧
      ∀ (y : CoherentEquivariantMaps G A₁ Q) (c : CoherentEquivariantMaps G A₂ Q)
        (ζ : (coherentEquivariantMapsPostcomp G f Q).obj y ≅
          (coherentEquivariantMapsPostcomp G g Q).obj c),
        ∃ (z : CoherentEquivariantMaps G (coherentActionTwoFibreProductAction G f g) Q)
          (k : y ≅ (coherentEquivariantMapsPostcomp G
            (coherentActionTwoFibreProductFst G f g) Q).obj z)
          (l : c ≅ (coherentEquivariantMapsPostcomp G
            (coherentActionTwoFibreProductSnd G f g) Q).obj z),
          (coherentEquivariantMapsPostcomp G f Q).map k.hom ≫ ε'.hom.app z =
            ζ.hom ≫ (coherentEquivariantMapsPostcomp G g Q).map l.hom := by
  obtain ⟨ε', hε'comp, hfull', hess'⟩ := exists_sections_pullback
    (Pseudofunctor.Grothendieck.forget A₀.action)
    (Pseudofunctor.Grothendieck.map f)
    (Pseudofunctor.Grothendieck.map g)
    (Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductFst G f g))
    (Pseudofunctor.Grothendieck.map (coherentActionTwoFibreProductSnd G f g))
    E hvert gfull (fun y c ζ hζ => gess y c ζ hζ)
    (by simp [← Pseudofunctor.Grothendieck.map_comp_eq])
    (CategoryTheory.Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))
    (coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductFst G f g) Q)
    (coherentEquivariantMapsPostcomp G (coherentActionTwoFibreProductSnd G f g) Q)
    (coherentEquivariantMapsPostcomp G f Q)
    (coherentEquivariantMapsPostcomp G g Q)
    (coherentEquivariantMapsPostcomp_comp_fiberInclusion G _ Q)
    (coherentEquivariantMapsPostcomp_comp_fiberInclusion G _ Q)
    (coherentEquivariantMapsPostcomp_comp_fiberInclusion G _ Q)
    (coherentEquivariantMapsPostcomp_comp_fiberInclusion G _ Q)
  exact ⟨ε', hε'comp, hfull', hess'⟩

end HodgeAtoms.Stack
