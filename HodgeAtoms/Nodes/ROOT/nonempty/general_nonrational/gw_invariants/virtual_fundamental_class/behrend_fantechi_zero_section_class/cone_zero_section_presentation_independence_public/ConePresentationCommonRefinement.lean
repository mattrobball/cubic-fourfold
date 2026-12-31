module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_refinement_data
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u


end HodgeAtoms.Stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "B" => Spec (CommRingCat.of ℂ)




open Opposite MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory

section
variable {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  (site : @StackBigFlatSite S F (fun T => hF (op T)))







end

/-- The compatibility data on the canonical 2-fibre product of two charts. -/
def ConePresentationCommonRefinement {Y V V' Ecal : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (f : StackInGroupoids.Hom V Ecal) (g : StackInGroupoids.Hom V' Ecal)
    (p : StackInGroupoids.Hom V Y) (q : StackInGroupoids.Hom V' Y)
    (zeroP : StackInGroupoids.Hom Y V) (zeroQ : StackInGroupoids.Hom Y V')
    (CG : ClosedSubstack V) (CH : ClosedSubstack V') : Type (u + 1) :=
  ConePresentationRefinementData hY (W := twoFibreProductStack f g)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
    p q zeroP zeroQ CG CH


section





end

end HodgeAtoms.Stack
