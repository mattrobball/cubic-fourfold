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

/-- Right unitor identity of `[P/G]`. -/
@[blueprint "def.stack_layer.quotient_stack.coherence_right_unitor"]
theorem pullback_right_unitor {G P : Over S} [GrpObj G] [ModObj G P]
    {b₀ b₁ : (Over S)ᵒᵖ} (f : b₀ ⟶ b₁) :
    (Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) (𝟙 b₁).unop f.unop)).hom ≫
      Bicategory.whiskerLeft
          (pullbackFunctor (G := G) (P := P) f.unop).toCatHom
          (Cat.Hom.isoMk (pullbackIdIso (G := G) (P := P) b₁.unop)).hom ≫
        (Bicategory.rightUnitor (pullbackFunctor (G := G) (P := P) f.unop).toCatHom).hom =
      eqToHom (by simp) := by
  have hu : ∀ {T : Over S} {x y : QuotientStackObj G P T} (h : x = y),
      (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
    rintro _ _ _ rfl; rfl
  ext x
  simp only [Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
    Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, NatTrans.toCatHom₂_toNatTrans,
    Functor.toCatHom_toFunctor, Functor.comp_obj]
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  apply QuotientStackHom.ext
  rw [hu]
  show (pullbackLeftPullbackSndIso x.π f.unop (𝟙 b₁.unop)).inv ≫
      pullback.fst (pullback.snd x.π f.unop) (𝟙 b₁.unop) = eqToHom (by simp)
  apply pullback.hom_ext
  · rw [Category.assoc, eqToHom_comp_pullback_fst x.π (by simp)]
    exact pullbackLeftPullbackSndIso_inv_fst x.π _ _
  · rw [Category.assoc, eqToHom_comp_pullback_snd x.π (by simp),
      pullbackLeftPullbackSndIso_inv_fst_snd]
    exact Category.comp_id _

end HodgeAtoms.Stack.QuotientStack
