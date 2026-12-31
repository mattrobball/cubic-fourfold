module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.HilbertGraph

universe u

/-- A group action on `P` restricts to an invariant open and closed subscheme `PB`. -/
@[blueprint "quotient_clopen_restriction_action"]
theorem quotientClopenRestrictionAction {S : Scheme.{u}} (G P PB : Over S)
    [GrpObj G] [ModObj G P] (m : PB ⟶ P) [IsOpenImmersion m.left]
    [IsClosedImmersion m.left]
    (hm : ∀ (T : Over S) (g : T ⟶ G) (l : T ⟶ PB),
      ∃ l' : T ⟶ PB, l' ≫ m = g • (l ≫ m)) :
    ∃ a : ModObj G PB, letI := a; IsModHom G m := by
  classical
  letI : Mono m := Over.mono_of_mono_left m
  let lift : G ⊗ PB ⟶ PB := (hm (G ⊗ PB) (fst G PB) (snd G PB)).choose
  have hlift : lift ≫ m = (G ◁ m) ≫ γ[G, P] := by
    calc
      lift ≫ m = (fst G PB) • ((snd G PB) ≫ m) := by
        simpa [lift] using (hm (G ⊗ PB) (fst G PB) (snd G PB)).choose_spec
      _ = (G ◁ m) ≫ γ[G, P] := by
        rw [Hom.smul_def]
        apply congrArg (fun f : G ⊗ PB ⟶ G ⊗ P => f ≫ γ[G, P])
        ext <;> simp
  let a : ModObj G PB :=
    HodgeAtoms.ClosedPointAction.openActionFromFactorization m lift hlift
  refine ⟨a, ?_⟩
  letI := a
  exact ⟨hlift⟩

end HodgeAtoms.HilbertGraph
