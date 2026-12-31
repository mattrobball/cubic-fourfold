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

/-- Transfer a projection of the ordered matching through its presentation and
the comparison of the two diagonal pullbacks. -/
theorem bigJFixed_cap_matching_cell {S : Scheme.{0}} {H Q Z M P A : StackOver S}
    (back : StackOver.Hom H Q) (e : StackOver.Hom Q Z) (link : StackOver.Hom Z M)
    (v : StackOver.Hom M A) (π : StackOver.Hom Q P) (π' : StackOver.Hom Z P)
    (w : StackInGroupoids.Hom P.X A.X)
    (he : Cell(e.left.vcomp π'.left,π.left)) (hv : Cell(link.left.vcomp v.left,π'.left.vcomp w)) :
    Nonempty Cell((back.left.vcomp (e.left.vcomp link.left)).vcomp v.left,
      back.left.vcomp (π.left.vcomp w)) := by
  exact ⟨assoc _ _ _ ≪≫ wl back.left (assoc _ _ _ ≪≫ wl e.left hv ≪≫
    (assoc _ _ _).symm ≪≫ wr he w)⟩

end HodgeAtoms
