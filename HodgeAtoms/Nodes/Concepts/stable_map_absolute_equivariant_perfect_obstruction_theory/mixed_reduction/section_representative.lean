module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj
public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option cleanup.letToHave false in
/-- The comparison of universal sections also holds for any representatives
of the points obtained by the two cube maps. -/
theorem sectionCubeRepresentative {n : ℕ}
    {B₁ B₂ B₃ C₁ C₂ C₃ M₁ M₃ P : StackInGroupoids.{0}}
    (p₂ : StackInGroupoids.Hom P B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (m₁ : StackInGroupoids.Hom P M₁)
    (i₁ : StackInGroupoids.Hom B₂ B₁) (k₁ : StackInGroupoids.Hom C₂ C₁)
    (z₁ : Cell(P, B₁; m₁ ≫ p₁, p₂ ≫ i₁)) (d₁ : Cell(C₂, B₁; k₁ ≫ q₁, q₂ ≫ i₁))
    (p₃ : StackInGroupoids.Hom M₃ B₃) (q₃ : StackInGroupoids.Hom C₃ B₃)
    (b₃ : B₃.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c₃ : C₃.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₃ : q₃ ≫ b₃ ≅ c₃ ≫ (universalPrestableCurve.{0} n).data.projection)
    (m₃ : StackInGroupoids.Hom P M₃)
    (i₃ : StackInGroupoids.Hom B₂ B₃) (k₃ : StackInGroupoids.Hom C₂ C₃)
    (z₃ : Cell(P, B₃; m₃ ≫ p₃, p₂ ≫ i₃)) (d₃ : Cell(C₂, B₃; k₃ ≫ q₃, q₂ ≫ i₃))
    (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P.toSchPseudofunctor)
      (G := markedCurveStack.{0} n))
      (Pseudofunctor.StrongTrans.vcomp m₃ (Pseudofunctor.StrongTrans.vcomp p₃ b₃))
      (Pseudofunctor.StrongTrans.vcomp m₁ (Pseudofunctor.StrongTrans.vcomp p₁ b₁)))
    (hs : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
        let j₁ := (cell[z₁,⟨op T⟩]).app x.fst ≪≫ fib[i₁,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d₁,⟨op T⟩]).app x.snd).symm
        let j₃ := (cell[z₃,⟨op T⟩]).app x.fst ≪≫ fib[i₃,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d₃,⟨op T⟩]).app x.snd).symm
        ((fib[c₃,⟨op T⟩].obj (fib[k₃,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₃.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k₃,⟨op T⟩].obj x.snd) ≫
              fib[b₃,⟨op T⟩].map j₃.inv)).left.hom) ≫
          (MarkedCurveSections.familyHom (T := T)
            ((w.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom =
        ((fib[c₁,⟨op T⟩].obj (fib[k₁,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k₁,⟨op T⟩].obj x.snd) ≫
              fib[b₁,⟨op T⟩].map j₁.inv)).left.hom))
    (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩) :
    let V := LocallyDiscrete.mk (op T)
    ∀ (y : (twoFibreProductStack p₁ q₁).toSchPseudofunctor.obj V)
      (u : (twoFibreProductStack p₃ q₃).toSchPseudofunctor.obj V)
      (_ : y = fib[twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁,V].obj x)
      (_ : u = fib[twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃,V].obj x)
      (hy : y.fst = fib[m₁,V].obj x.fst) (hu : u.fst = fib[m₃,V].obj x.fst),
      ((fib[c₃,V].obj u.snd).val.section_.hom ≫ (MarkedCurveSections.familyHom (T := T)
        ((e₃.inv.as.app V).toNatTrans.app u.snd ≫ fib[b₃,V].map u.iso.inv)).left.hom) ≫
        (MarkedCurveSections.familyHom (T := T)
          (eqToHom (congrArg (fib[p₃,V] ⋙ fib[b₃,V]).obj hu) ≫
            (w.hom.as.app V).toNatTrans.app x.fst ≫
            eqToHom (congrArg (fib[p₁,V] ⋙ fib[b₁,V]).obj hy.symm))).left.hom =
      (fib[c₁,V].obj y.snd).val.section_.hom ≫ (MarkedCurveSections.familyHom (T := T)
        ((e₁.inv.as.app V).toNatTrans.app y.snd ≫ fib[b₁,V].map y.iso.inv)).left.hom := by
  intro V y u ey eu hy hu
  have fy := ey.trans (twoFiberProductCubeMap_obj p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁ V x)
  have fu := eu.trans (twoFiberProductCubeMap_obj p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃ V x)
  clear ey eu
  subst y u
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hs T x

end HodgeAtoms
