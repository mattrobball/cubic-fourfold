module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Relabelling data for a universal stable-map comparison square `(p, q, F, eComm)` along the
canonical marking relabelling `r`: equivalences `iB`, `iC` on the base and curve stacks, the
comparison cells on the square, the induced endomorphism `rU` on the 2-fibre product with its
coherent cube of cells, and an isomorphism `rU ≫ F ≅ F`. -/
@[blueprint "stable_map_relabeling_data"]
structure StableMapRelabelingData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n))
    {B C : StackInGroupoids.{0}}
    (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (eComm : Cell(twoFibreProductStack p q, B;
      (TauCeti.Stack.twoFiberProduct.fst p q) ≫ p,
      (TauCeti.Stack.twoFiberProduct.snd p q) ≫ q)) where
  iB : StackOver.Hom (⟨B, b⟩ : StackOver (Spec (.of ℂ))) ⟨B, b⟩
  iC : StackInGroupoids.Hom C C
  hiB : iB.left.IsFiberwiseEquiv
  hiC : iC.IsFiberwiseEquiv
  eBase : Cell(C, schemeStack (Spec (.of ℂ)); iC ≫ h, h)
  e : Cell((stableMapDMRealization Y n β).X, B;
    (stableMapRelabelingMorphism Y n β σ).left ≫ p,
    p ≫ iB.left)
  eC : Cell(C, B; iC ≫ q, q ≫ iB.left)
  rU : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p q)
  eπ : Cell(twoFibreProductStack p q, (stableMapDMRealization Y n β).X;
    rU ≫ (TauCeti.Stack.twoFiberProduct.fst p q),
    (TauCeti.Stack.twoFiberProduct.fst p q) ≫ 
      (stableMapRelabelingMorphism Y n β σ).left)
  eρ : Cell(twoFibreProductStack p q, C;
    rU ≫ (TauCeti.Stack.twoFiberProduct.snd p q),
    (TauCeti.Stack.twoFiberProduct.snd p q) ≫ iC)
  cube :
    ((@Bicategory.associator (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (twoFibreProductStack p q).toSchPseudofunctor
        (stableMapDMRealization Y n β).X.toSchPseudofunctor
        B.toSchPseudofunctor
        rU (TauCeti.Stack.twoFiberProduct.fst p q) p) ≪≫
      @Bicategory.whiskerLeftIso (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (twoFibreProductStack p q).toSchPseudofunctor
        B.toSchPseudofunctor
        rU
        ((TauCeti.Stack.twoFiberProduct.fst p q) ≫ p)
        ((TauCeti.Stack.twoFiberProduct.snd p q) ≫ q)
        eComm ≪≫
      (@Bicategory.associator (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (twoFibreProductStack p q).toSchPseudofunctor
        C.toSchPseudofunctor
        B.toSchPseudofunctor
        rU (TauCeti.Stack.twoFiberProduct.snd p q) q).symm ≪≫
      @Bicategory.whiskerRightIso (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        C.toSchPseudofunctor
        B.toSchPseudofunctor
        (rU ≫ (TauCeti.Stack.twoFiberProduct.snd p q))
        ((TauCeti.Stack.twoFiberProduct.snd p q) ≫ iC)
        eρ q ≪≫
      @Bicategory.associator (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        C.toSchPseudofunctor
        C.toSchPseudofunctor
        B.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.snd p q) iC q ≪≫
      @Bicategory.whiskerLeftIso (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        C.toSchPseudofunctor
        B.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.snd p q)
        (iC ≫ q)
        (q ≫ iB.left)
        eC ≪≫
      (@Bicategory.associator (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        C.toSchPseudofunctor
        B.toSchPseudofunctor
        B.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.snd p q) q iB.left).symm) =
    (@Bicategory.whiskerRightIso (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (stableMapDMRealization Y n β).X.toSchPseudofunctor
        B.toSchPseudofunctor
        (rU ≫ (TauCeti.Stack.twoFiberProduct.fst p q))
        ((TauCeti.Stack.twoFiberProduct.fst p q) ≫
          (stableMapRelabelingMorphism Y n β σ).left)
        eπ p ≪≫
      @Bicategory.associator (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (stableMapDMRealization Y n β).X.toSchPseudofunctor
        (stableMapDMRealization Y n β).X.toSchPseudofunctor
        B.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.fst p q)
        (stableMapRelabelingMorphism Y n β σ).left p ≪≫
      @Bicategory.whiskerLeftIso (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (stableMapDMRealization Y n β).X.toSchPseudofunctor
        B.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.fst p q)
        ((stableMapRelabelingMorphism Y n β σ).left ≫ p)
        (p ≫ iB.left)
        e ≪≫
      (@Bicategory.associator (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        (stableMapDMRealization Y n β).X.toSchPseudofunctor
        B.toSchPseudofunctor
        B.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.fst p q) p iB.left).symm ≪≫
      @Bicategory.whiskerRightIso (SchPseudofunctor.{0}) _
        (twoFibreProductStack p q).toSchPseudofunctor
        B.toSchPseudofunctor
        B.toSchPseudofunctor
        ((TauCeti.Stack.twoFiberProduct.fst p q) ≫ p)
        ((TauCeti.Stack.twoFiberProduct.snd p q) ≫ q)
        eComm iB.left)
  eF : Nonempty (Cell(twoFibreProductStack p q, schemeStack Y.scheme;
    rU ≫ F, F))

end HodgeAtoms.Stack
