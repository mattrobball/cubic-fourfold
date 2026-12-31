module
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cartesian_arrows

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

/-- A terminal arrow whose base already factors through a monomorphism
of test schemes lifts to a terminal arrow over the smaller test scheme. -/
theorem coneSpecialization_terminalShrink {F X : StackInGroupoids.{0}}
    {w : StackInGroupoids.Hom F X} {z : F.toSchPseudofunctor.CoGrothendieck}
    {u v : X.toSchPseudofunctor.CoGrothendieck}
    (k : (map w).obj z ⟶ u) (hk : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    (b : v ⟶ u) [Mono b.base] (j : z.base ⟶ v.base) (e : j ≫ b.base = k.base) :
    ∃ k' : (map w).obj z ⟶ v, k'.base = j ∧ k' ≫ b = k ∧
      Nonempty (IsTerminal (CostructuredArrow.mk k')) := by
  have := X.isGroupoid v.base
  obtain ⟨k',⟨hj,he⟩,-⟩ := existsUnique_coGrothendieck_hom b k j e
  refine ⟨k',hj,he,(terminal_arrow_iff k').2 fun d a => ?_⟩
  obtain ⟨l,hl,hu⟩ := (terminal_arrow_iff k).1 hk d (a ≫ b)
  refine ⟨l,?_,fun m hm => hu m ?_⟩
  · have h : ((map w).map l ≫ k') ≫ b = a ≫ b := by rw [Category.assoc,he,hl]
    have hb : ((map w).map l ≫ k').base = a.base :=
      (cancel_mono b.base).mp (congrArg (fun t => t.base) h)
    exact (existsUnique_coGrothendieck_hom b (a ≫ b) a.base rfl).unique ⟨hb,h⟩ ⟨rfl,rfl⟩
  · change (map w).map m ≫ k = a ≫ b
    change (map w).map m ≫ k' = a at hm
    rw [← he, ← Category.assoc, hm]
end HodgeAtoms.Stack
