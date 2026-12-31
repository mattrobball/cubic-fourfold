module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_iso
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.EqToHom

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Associator identity of `[P/G]`. -/
@[blueprint "def.stack_layer.quotient_stack.coherence_associator"]
theorem pullback_associator {G P : Over S} [GrpObj G] [ModObj G P]
    {b₀ b₁ b₂ b₃ : (Over S)ᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
    (Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) h.unop (f ≫ g).unop)).hom ≫
      Bicategory.whiskerRight
          (Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) g.unop f.unop)).hom
          (pullbackFunctor (G := G) (P := P) h.unop).toCatHom ≫
        (Bicategory.associator
            (pullbackFunctor (G := G) (P := P) f.unop).toCatHom
            (pullbackFunctor (G := G) (P := P) g.unop).toCatHom
            (pullbackFunctor (G := G) (P := P) h.unop).toCatHom).hom ≫
          Bicategory.whiskerLeft
              (pullbackFunctor (G := G) (P := P) f.unop).toCatHom
              (Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) h.unop g.unop)).inv ≫
            (Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) (g ≫ h).unop f.unop)).inv =
      eqToHom (by simp) := by
  have hu : ∀ {T : Over S} {x y : QuotientStackObj G P T} (h : x = y),
      (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
    rintro _ _ _ rfl; rfl
  ext x
  simp only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
    Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
    Cat.whiskerLeft_toNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp,
    Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, NatTrans.toCatHom₂_toNatTrans,
    Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, Functor.comp_obj]
  apply QuotientStackHom.ext
  rw [hu]
  show (pullbackLeftPullbackSndIso x.π (g.unop ≫ f.unop) h.unop).inv ≫
      pullback.map (pullback.snd x.π (g.unop ≫ f.unop)) h.unop
          (pullback.snd (pullback.snd x.π f.unop) g.unop) h.unop
          (pullbackLeftPullbackSndIso x.π f.unop g.unop).inv (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (pullbackLeftPullbackSndIso (pullback.snd x.π f.unop) g.unop h.unop).hom ≫
          (pullbackLeftPullbackSndIso x.π f.unop (h.unop ≫ g.unop)).hom =
      eqToHom (by simp)
  apply pullback.hom_ext
  · rw [eqToHom_comp_pullback_fst x.π (Category.assoc _ _ _).symm]
    simp
  · rw [eqToHom_comp_pullback_snd x.π (Category.assoc _ _ _).symm]
    simp

end HodgeAtoms.Stack.QuotientStack
