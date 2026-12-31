module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_id_iso
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.EqToHom

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Left unitor identity of `[P/G]`. -/
@[blueprint "def.stack_layer.quotient_stack.coherence_left_unitor"]
theorem pullback_left_unitor {G P : Over S} [GrpObj G] [ModObj G P]
    {b₀ b₁ : (Over S)ᵒᵖ} (f : b₀ ⟶ b₁) :
    (Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) f.unop (𝟙 b₀).unop)).hom ≫
      Bicategory.whiskerRight
          (Cat.Hom.isoMk (pullbackIdIso (G := G) (P := P) b₀.unop)).hom
          (pullbackFunctor (G := G) (P := P) f.unop).toCatHom ≫
        (Bicategory.leftUnitor (pullbackFunctor (G := G) (P := P) f.unop).toCatHom).hom =
      eqToHom (by simp) := by
  have hu : ∀ {T : Over S} {x y : QuotientStackObj G P T} (h : x = y),
      (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
    rintro _ _ _ rfl; rfl
  ext x
  simp only [Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
    Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app, NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
    Cat.Hom.comp_toFunctor, Functor.comp_obj]
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  apply QuotientStackHom.ext
  rw [hu]
  show (pullbackLeftPullbackSndIso x.π (𝟙 b₀.unop) f.unop).inv ≫
      pullback.map (pullback.snd x.π (𝟙 b₀.unop)) f.unop x.π f.unop
        (pullback.fst x.π (𝟙 b₀.unop)) (𝟙 _) (𝟙 _) (by simp [pullback.condition]) (by simp) =
      eqToHom (by simp)
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, eqToHom_comp_pullback_fst x.π (by simp)]
    exact pullbackLeftPullbackSndIso_inv_fst x.π _ _
  · rw [Category.assoc, pullback.lift_snd,
      Category.comp_id (pullback.snd (pullback.snd x.π (𝟙 b₀.unop)) f.unop),
      eqToHom_comp_pullback_snd x.π (by simp)]
    exact pullbackLeftPullbackSndIso_inv_snd_snd x.π _ _

end HodgeAtoms.Stack.QuotientStack
