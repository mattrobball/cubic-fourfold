module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_terminal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

theorem isTerminal_of_cartesian_base {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} (hi : IsClosedImmersion i)
    {x : F.toSchPseudofunctor.CoGrothendieck} {t : X.toSchPseudofunctor.CoGrothendieck}
    (δ : (Pseudofunctor.CoGrothendieck.map i).obj x ⟶ t)
    (A : ClosedBaseChangeChart i) (a : x ⟶ A.u) (b : t ⟶ schemePointObject A.t)
    (sq : IsPullback (show x.base ⟶ t.base from δ.base) a.base b.base A.immersion) :
    Nonempty (IsTerminal (CostructuredArrow.mk δ)) := by
  refine isTerminal_arrow_of_isClosedImmersion hi δ ⟨by
    intro W g h he
    apply sq.hom_ext he
    apply (cancel_mono A.immersion).mp
    rw [Category.assoc, Category.assoc, ← sq.w, ← Category.assoc, he, Category.assoc]⟩ fun y ε => ?_
  obtain ⟨k, hk, -⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian y (ε ≫ b)
  have comm : ε.base ≫ b.base = k.base ≫ A.immersion :=
    congrArg (fun z => z.base) hk.symm
  exact ⟨sq.lift ε.base k.base comm, sq.lift_fst _ _ _⟩

end HodgeAtoms.Stack
