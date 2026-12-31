module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import Mathlib.Algebra.Group.ULift

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

/-- Translation from a fixed lift identifies all lifts with the maps from
the pulled-back relative differentials to the conormal module. -/
theorem squareZeroSchemeLift_equiv {B Y V V' : Scheme.{u}} (q : Y ⟶ B)
    (k : V ⟶ V') (hk : IsSquareZeroThickening k) (a : V ⟶ Y)
    (g : V' ⟶ Y) (hg : k ≫ g = a) :
    let D := (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    ∃ e : (D ⟶ J) ≃ {t : V' ⟶ Y // k ≫ t = a ∧ t ≫ q = g ≫ q},
      ∀ θ, liftPerturbation q k k.ker a g (e θ).val θ := by
  intro D J
  let L := {t : V' ⟶ Y // k ≫ t = a ∧ t ≫ q = g ≫ q}
  let s₀ : L := ⟨g, hg, rfl⟩
  have ex (θ : D ⟶ J) (s : L) :
      ∃ t : L, liftPerturbation q k k.ker a s.val t.val θ := by
    obtain ⟨t, ht, hq, h⟩ := squareZeroSchemeLift_translate q k hk k.ker rfl a s.val s.2.1 θ
    exact ⟨⟨t, ht, hq.trans s.2.2⟩, h⟩
  choose move hmove using ex
  let C := ULift.{u+1} (D ⟶ J)
  let act (z : Multiplicative C) (s : ULift.{u+1} L) : ULift.{u+1} L :=
    ⟨move z.toAdd.down s.down⟩
  have h := liftTranslation_chartLaws q k hk k.ker rfl a act (fun s => s.down.val)
    (fun _ _ e => ULift.ext (Subtype.ext e)) (fun s => s.down.2.1)
    (fun s t => t.down.2.2.trans s.down.2.2.symm) J (MulEquiv.refl _)
    AddEquiv.ulift (𝟙 J) (fun z s => by
      rw [Category.comp_id]
      exact hmove z.toAdd.down s.down)
  have bij : Function.Bijective (fun θ => move θ s₀) := by
    constructor
    · intro θ φ e
      have eq := h.2.2.injective (a₁ := (Multiplicative.ofAdd (ULift.up θ), ULift.up s₀))
        (a₂ := (Multiplicative.ofAdd (ULift.up φ), ULift.up s₀))
        (Prod.ext (congrArg ULift.up e) rfl)
      exact congrArg (fun p => p.1.toAdd.down) eq
    · intro t
      obtain ⟨⟨z,s⟩, he⟩ := h.2.2.surjective (ULift.up t, ULift.up s₀)
      have hs : s = ULift.up s₀ := congrArg Prod.snd he
      subst s
      exact ⟨z.toAdd.down, congrArg (fun p => p.1.down) he⟩
  exact ⟨Equiv.ofBijective _ bij, fun θ => hmove θ s₀⟩

end HodgeAtoms.Stack
