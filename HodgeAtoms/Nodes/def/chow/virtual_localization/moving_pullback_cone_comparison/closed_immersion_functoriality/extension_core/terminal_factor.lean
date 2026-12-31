module
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A terminal chart of a composite factors through a terminal chart of
the projection. The factor is Cartesian and respects the specified comparison. -/
theorem coneSpecialization_terminalFactor {D V X : StackInGroupoids.{0}}
    (e : StackInGroupoids.Hom D V) (he : IsClosedImmersion e)
    (p : StackInGroupoids.Hom V X) (z : StackInGroupoids.Hom D X)
    (χ : map (e.vcomp p) ≅ map z)
    {C Q : Scheme.{0}} (c : StackInGroupoids.Hom (schemeStack C) D)
    (τ : StackInGroupoids.Hom (schemeStack Q) V)
    {u : X.toSchPseudofunctor.CoGrothendieck}
    (n : (map z).obj (schemePointObject c) ⟶ u)
    (hn : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (k : (map p).obj (schemePointObject τ) ⟶ u)
    (hk : Nonempty (IsTerminal (CostructuredArrow.mk k))) :
    ∃ a : (map e).obj (schemePointObject c) ⟶ schemePointObject τ,
      (map p).map a ≫ k = χ.hom.app (schemePointObject c) ≫ n ∧
      Nonempty (IsTerminal (CostructuredArrow.mk a)) ∧
      IsTwoCartesian c (schemeStackMap (show C ⟶ Q from a.base)) e τ := by
  let y := schemePointObject c
  obtain ⟨a, ha, -⟩ := (terminal_arrow_iff k).mp hk ((map e).obj y) (χ.hom.app y ≫ n)
  have term : Nonempty (IsTerminal (CostructuredArrow.mk a)) := by
    apply (terminal_arrow_iff a).mpr
    intro d γ
    have test (f : d ⟶ y) : (map e).map f ≫ a = γ ↔
        (map z).map f ≫ n = χ.inv.app d ≫ (map p).map γ ≫ k := by
      rw [← cancel_epi (χ.hom.app d), Iso.hom_inv_id_app_assoc, ← χ.hom.naturality_assoc,
        map_vcomp_map, ← ha, ← Category.assoc, ← Functor.map_comp]
      exact ⟨fun eq => by rw [eq], fun eq =>
        ((terminal_arrow_iff k).mp hk ((map e).obj d) ((map p).map γ ≫ k)).unique eq rfl⟩
    exact (existsUnique_congr test).mpr ((terminal_arrow_iff n).mp hn d _)
  exact ⟨a, ha, term, isTwoCartesian_of_terminal_arrow he τ c a term⟩

end HodgeAtoms.Stack
