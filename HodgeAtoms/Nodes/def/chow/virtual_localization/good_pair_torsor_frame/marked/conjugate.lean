module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.vertical
import StacksFrontier.AlgebraicGeometry.Stacks.ChowLemma.ChangeOfBaseSpaceStack
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj
public section
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- In a trivialization over the same test, an inverse pointed translation has the positive label. -/
theorem trivialTorsorTranslation_conjugated {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hc : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {U B : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (e : (trivialTorsorFunctor G).obj B ≅
      (⟨U,q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck))
    (he : ∃ h, e.hom.base.left = eqToHom h) :
    ∃ h : B = U, trivialTorsorRightTranslation G (eqToHom h ≫ g) ≫ e.hom ≫
      verticalBaseAt G q (pointedTorsorTranslation G q s hs g⁻¹) = e.hom := by
  obtain ⟨p,hp⟩ := he
  have h := Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom e.hom.base p hp
  have hb : B = U := (Functor.congr_obj (trivialTorsorFunctor_forget G) B).symm.trans h
  refine ⟨hb, ?_⟩
  subst B
  have he : e.hom.base = eqToHom h := by
    apply Over.OverMorphism.ext
    exact hp.trans (over_eqToHom_left_congr h).symm
  rw [← trivialTorsorRightTranslation_vertical G hc q s hs g⁻¹ e.hom ⟨_,he⟩,
    ← Category.assoc, trivialTorsorRightTranslation_mul, eqToHom_refl, Category.id_comp,
    mul_inv_cancel, trivialTorsorRightTranslation_one, Category.id_comp]
end HodgeAtoms.Stack
