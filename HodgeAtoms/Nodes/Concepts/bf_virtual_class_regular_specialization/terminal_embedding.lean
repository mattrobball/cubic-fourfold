module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A chart of the source of a closed embedding over a common centre
induces a Cartesian embedding chart on any chart above the same centre.
The comparison commutes with the specified terminal arrow of the latter. -/
theorem regularSpecialization_terminalEmbedding {C N W : StackInGroupoids.{u}}
    {e : StackInGroupoids.Hom C N} {p : StackInGroupoids.Hom N W}
    {q : StackInGroupoids.Hom C W} (he : IsClosedImmersion e)
    (eq : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp p) q)
    {U X V : Scheme.{u}} {j : StackInGroupoids.Hom (schemeStack U) W}
    {c : StackInGroupoids.Hom (schemeStack X) C} {f : X ⟶ U}
    (hc : IsTwoCartesian c (schemeStackMap f) q j)
    {n : StackInGroupoids.Hom (schemeStack V) N}
    (a : (map p).obj (schemePointObject n) ⟶ schemePointObject j)
    (ha : Nonempty (IsTerminal (CostructuredArrow.mk a))) :
    ∃ δ : (map e).obj (schemePointObject c) ⟶ schemePointObject n,
      δ.base ≫ a.base = f ∧ IsTwoCartesian c (schemeStackMap (show X ⟶ V from δ.base)) e n := by
  have sq : IsTwoCartesian c (schemeStackMap f) (e.vcomp p) j :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_bottom eq.symm (isTwoCartesian_swap hc))
  obtain ⟨m, hm, tm⟩ := sq.exists_terminal_arrow
  obtain ⟨δ, hδ, -⟩ := (terminal_arrow_iff a).mp ha ((map e).obj (schemePointObject c)) m
  refine ⟨δ, (congrArg (fun k => k.base) hδ).trans hm,
    isTwoCartesian_of_terminal_arrow he n c δ ((terminal_arrow_iff δ).mpr ?_)⟩
  intro d γ
  have E (k : d ⟶ schemePointObject c) :
      (map p).map ((map e).map k ≫ δ) ≫ a = (map (e.vcomp p)).map k ≫ m := by
    rw [Functor.map_comp, Category.assoc, hδ, map_vcomp_map]
  obtain ⟨k, hk, hu⟩ := (terminal_arrow_iff m).mp tm d ((map p).map γ ≫ a)
  exact ⟨k, ((terminal_arrow_iff a).mp ha ((map e).obj d) ((map p).map γ ≫ a)).unique
    ((E k).trans hk) rfl, fun l hl => hu l ((E l).symm.trans
      (congrArg (fun r => (map p).map r ≫ a) hl))⟩
end HodgeAtoms.Stack
