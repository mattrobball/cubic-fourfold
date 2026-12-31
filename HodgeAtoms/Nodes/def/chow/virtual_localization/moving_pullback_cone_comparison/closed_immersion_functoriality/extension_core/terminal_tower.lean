module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.terminal_factor
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On the subbundle axis, the cone chart over the kernel bundle and the
kernel bundle chart over the base give the Cartesian chart of the common sum. -/
theorem coneSpecialization_terminalTower {D V W X : StackInGroupoids.{0}}
    (e : StackInGroupoids.Hom D V) (he : IsClosedImmersion e)
    (p : StackInGroupoids.Hom V X) (z : StackInGroupoids.Hom D W) (g : StackInGroupoids.Hom W X)
    (χ : map (e.vcomp p) ≅ map (z.vcomp g))
    {C Q : Scheme.{0}} (c : StackInGroupoids.Hom (schemeStack C) D)
    (τ : StackInGroupoids.Hom (schemeStack Q) V)
    {u : X.toSchPseudofunctor.CoGrothendieck} {w : W.toSchPseudofunctor.CoGrothendieck}
    (n : (map z).obj (schemePointObject c) ⟶ w)
    (hn : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (l : (map g).obj w ⟶ u) (hl : Nonempty (IsTerminal (CostructuredArrow.mk l)))
    (k : (map p).obj (schemePointObject τ) ⟶ u)
    (hk : Nonempty (IsTerminal (CostructuredArrow.mk k))) :
    ∃ a : (map e).obj (schemePointObject c) ⟶ schemePointObject τ,
      (map p).map a ≫ k = χ.hom.app (schemePointObject c) ≫ (map g).map n ≫ l ∧
      Nonempty (IsTerminal (CostructuredArrow.mk a)) ∧
      IsTwoCartesian c (schemeStackMap (show C ⟶ Q from a.base)) e τ := by
  refine coneSpecialization_terminalFactor e he p (z.vcomp g) χ c τ ((map g).map n ≫ l) ?_ k hk
  apply (terminal_arrow_iff _).mpr
  intro d γ
  obtain ⟨b, hb, ub⟩ := (terminal_arrow_iff l).mp hl ((map z).obj d) γ
  obtain ⟨a, ha, ua⟩ := (terminal_arrow_iff n).mp hn d b
  have eq (f : d ⟶ schemePointObject c) :
      (map (z.vcomp g)).map f ≫ (map g).map n ≫ l =
        (map g).map ((map z).map f ≫ n) ≫ l := by
    rw [map_vcomp_map, Functor.map_comp, Category.assoc]
  refine ⟨a, ?_, fun f hf => ua f (ub _ ((eq f).symm.trans hf))⟩
  exact (eq a).trans ((congrArg (fun b => (map g).map b ≫ l) ha).trans hb)

end HodgeAtoms.Stack
