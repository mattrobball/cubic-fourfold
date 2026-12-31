module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_cell_unique

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The moduli object attached to the total space of a quotient-stack torsor. -/
abbrev qMod {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) :
    Mod (Over S) G.X :=
  letI := q.act; ⟨q.E⟩

/-- The equivariant morphism of moduli objects underlying a torsor automorphism. -/
abbrev torsorModHom {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (β : QuotientStackHom q q) : qMod G q ⟶ qMod G q :=
  letI := q.act
  { hom := β.u, isModHom := β.equivariant }

/-- Precomposition of equivariant maps is contravariantly functorial on compositions:
`(a ≫ b)^* = b^* ⋙ a^*`. -/
lemma precomp_comp_functor {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) {Q : Mod (Over S) G.X}
    (a b : Q ⟶ Q) :
    coherentEquivariantMapsPrecomp G A b ⋙ coherentEquivariantMapsPrecomp G A a =
      coherentEquivariantMapsPrecomp G A (a ≫ b) := by
  let L := coherentEquivariantMapsFunctor G A
  have h := L.map_comp (Quiver.Hom.op b) (Quiver.Hom.op a)
  have hop : Quiver.Hom.op b ≫ Quiver.Hom.op a = Quiver.Hom.op (a ≫ b) :=
    op_comp.symm
  rw [hop] at h
  have h' := congrArg Cat.Hom.toFunctor h
  have hL : ∀ m : Q ⟶ Q, (L.map (Quiver.Hom.op m)).toFunctor =
      coherentEquivariantMapsPrecomp G A m := fun m => rfl
  rw [hL, Cat.Hom.comp_toFunctor, hL, hL] at h'
  exact h'.symm

/-- The fibre functor of the action quotient at a vertical base morphism of a pointed torsor
equals precomposition with the induced torsor automorphism. -/
lemma total_functor_verticalBase_eq (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (β : QuotientStackHom q q) :
    ((strictPseudofunctor ((torsorTotalSpace G).op ⋙
        coherentEquivariantMapsFunctor G
          (trivialCoherentAction (yonedaGrp.obj G) F.val))).map
        (verticalBaseAt G q β).op.toLoc).toFunctor =
      coherentEquivariantMapsPrecomp G (trivialCoherentAction (yonedaGrp.obj G) F.val)
        (torsorModHom G q β) := by
  change ((coherentEquivariantMapsFunctor G
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).map
    (Quiver.Hom.op ((torsorTotalSpace G).map (verticalBaseAt G q β)))).toFunctor = _
  rw [torsorTotalSpace_verticalBaseAt]
  rfl

/-- Every vertical endomorphism of a pointed torsor object in the quotient slice is induced by
a `QuotientStackHom` of the torsor. -/
lemma exists_verticalBaseAt_of_base_eq_id {U : Over S}
    (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (f : (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ⟶
      (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck))
    (hf : f.base = 𝟙 U) :
    ∃ β : QuotientStackHom q q, f = verticalBaseAt G q β := by
  rcases f with ⟨fb, ff⟩
  dsimp only at hf
  subst hf
  let iso := QuotientStack.pullbackIdIso (G := G.X) (P := Over.mk (𝟙 S)) U
  refine ⟨ff ≫ iso.hom.app q, ?_⟩
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  case hfg₁ => rfl
  case hfg₂ =>
    change ff = (ff ≫ iso.hom.app q) ≫ iso.inv.app q
    rw [Category.assoc, iso.hom_inv_id_app]
    exact (Category.comp_id ff).symm

end HodgeAtoms.Stack
