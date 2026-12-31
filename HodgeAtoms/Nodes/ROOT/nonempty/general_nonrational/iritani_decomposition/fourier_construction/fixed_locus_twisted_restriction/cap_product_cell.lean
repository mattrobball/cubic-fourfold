module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
open AlgebraicGeometry CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor


local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g
local notation "assoc" => Bicategory.associator (B := SchPseudofunctor.{0})
local notation "wl" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
local notation "wr" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})


/-- Insert the chosen product presentation in an arm projection. The comparison
uses only its cancellation cells, so it also applies after base change. -/
theorem bigJFixed_cap_product_cell {S : Scheme.{0}} {H Q P X Z A : StackOver S}
    (back : StackOver.Hom H Q) (π : StackOver.Hom Q P) (x : StackOver.Hom P X)
    (r : StackOver.Hom X Z) (f : StackOver.Hom Z X)
    (g : StackOver.Hom X A)
    (cancel : ∀ {Q A D : StackOver S} (t : StackOver.Hom Q X) (v : StackOver.Hom X A)
        (p : StackOver.Hom Q A) (g : StackOver.Hom A D),
        Nonempty Cell(t.left.vcomp v.left,p.left) →
        Nonempty Cell((t.left.vcomp r.left).vcomp (f.left.vcomp (v.left.vcomp g.left)),p.left.vcomp g.left)) :
    let v := back.left.vcomp ((π.left.vcomp x.left).vcomp r.left)
    Nonempty Cell(back.left.vcomp (π.left.vcomp (x.left.vcomp g.left)),
      v.vcomp (f.left.vcomp g.left)) := by
  let t : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from π ≫ x
  let idX : StackOver.Hom X X := 𝟙 X.toOver
  have c := (cancel t idX t g ⟨Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t.left⟩).some
  have d := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g.left
  refine ⟨wl back.left ((assoc π.left x.left g.left).symm ≪≫ c.symm ≪≫
    wl (t.left.vcomp r.left) (wl f.left d)) ≪≫ (assoc _ _ _).symm⟩

end HodgeAtoms
