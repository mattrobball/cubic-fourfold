module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.base_change_is_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.comparison_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For closed immersions `ιW : W ⟶ X`, `ιV : V ⟶ Y` of stacks in groupoids and morphisms
`f : W ⟶ V`, `p : X ⟶ Y` with `f ≫ ιV ≅ ιW ≫ p`, and for `t : h_T ⟶ V`, there is a closed
immersion `W ×_V h_T ⟶ X ×_Y h_T` (the second fibre product along `t ≫ ιV`) over `h_T`. -/
@[blueprint "reduced_image.base_change_comparison_closed_immersion"]
theorem exists_isClosedImmersion_twoFibreProduct_comparison
    {W X V Y : StackInGroupoids.{u}}
    (ιW : StackInGroupoids.Hom W X) (hιW : IsClosedImmersion ιW)
    (ιV : StackInGroupoids.Hom V Y) (hιV : IsClosedImmersion ιV)
    (f : StackInGroupoids.Hom W V) (p : StackInGroupoids.Hom X Y)
    (e : Nonempty (((show W.toSchPseudofunctor ⟶ V.toSchPseudofunctor from f) ≫
        (show V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from ιV)) ≅
      (show W.toSchPseudofunctor ⟶ X.toSchPseudofunctor from ιW) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p)))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V) :
    ∃ (L : StackInGroupoids.Hom (twoFibreProductStack f t)
        (twoFibreProductStack p (Pseudofunctor.StrongTrans.vcomp t ιV))),
      Nonempty (((show (twoFibreProductStack f t).toSchPseudofunctor ⟶
            (twoFibreProductStack p (Pseudofunctor.StrongTrans.vcomp t ιV)).toSchPseudofunctor
            from L) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV)) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) ∧
      IsClosedImmersion L := by
  let tY : StackInGroupoids.Hom (schemeStack T) Y :=
    Pseudofunctor.StrongTrans.vcomp t ιV
  obtain ⟨E, hE, hproj⟩ := exists_comparison_baseChange_factorization
    ιW ιV f p e.some (fun S => isClosedImmersion_fibrewise_fullyFaithful ιV hιV S) t
  let g : StackInGroupoids.Hom (twoFibreProductStack p tY) X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p tY
  let B : StackInGroupoids.{u} := twoFibreProductStack ιW g
  let E' : StackInGroupoids.Hom (twoFibreProductStack f t) B := E
  let s : StackInGroupoids.Hom B (twoFibreProductStack p tY) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ιW g
  have hs : IsClosedImmersion s :=
    twoFibreProductSnd_isClosedImmersion ιW g hιW
  have hE' : E'.IsFiberwiseEquiv := hE
  have hL : IsClosedImmersion (Pseudofunctor.StrongTrans.vcomp E' s) :=
    IsClosedImmersion.precomp_fiberwiseEquiv E' hE' s hs
  refine ⟨Pseudofunctor.StrongTrans.vcomp E' s, ?_, hL⟩
  exact hproj

end HodgeAtoms.Stack
