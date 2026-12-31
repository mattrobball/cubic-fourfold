module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor_flat

/-!
# The trivial torsor `G × P → P`

Stacks Project, tag 04UV: for a group object `G` acting on `P`, the product `G × P` with
projection to `P` and translation on the first factor is an fppf `G`-torsor when `G` is smooth
over the base, and the action `γ[G, P]` is `G`-equivariant for it. Together with the section
`p ↦ (1, p)` this is the object of `[P/G]` over `P` classifying the atlas `P → [P/G]`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- The trivial torsor `G × P → P`, with `G` acting by translation on the first factor, is an
fppf `G`-torsor when `G` is smooth over the base; the action map `γ[G, P] : G × P → P` is
`G`-equivariant for it, and the unit section `p ↦ (1, p)` is a section of both the projection
and of `γ[G, P]`. -/
@[blueprint "def.stack_layer.quotient_stack.trivial_torsor"]
theorem trivialTorsor_isFppfGTorsor (G P : Over S) [GrpObj G] [ModObj G P] [Smooth G.hom] :
    @IsFppfGTorsor S G P (G ⊗ P) _ (TauCeti.freeModObj G P) (snd G P) ∧
    @IsModHom _ _ _ _ _ _ G _ (G ⊗ P) P (TauCeti.freeModObj G P) _ γ[G, P] ∧
    (CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P)) ≫ snd G P = 𝟙 P ∧
    (CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P)) ≫ γ[G, P] = 𝟙 P := by
  letI : ModObj G (G ⊗ P) := TauCeti.freeModObj G P
  have hγfst : γ[G, G ⊗ P] ≫ fst G P =
      CartesianMonoidalCategory.lift (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P) ≫ μ[G] := by
    have hαfst : (α_ G G P).inv ≫ fst (G ⊗ G) P =
        CartesianMonoidalCategory.lift (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P) := by
      ext <;> simp
    simp [Category.assoc]
    rw [← Category.assoc, hαfst]
  have hActOver : γ[G, G ⊗ P] ≫ snd G P = snd G (G ⊗ P) ≫ snd G P := by
    simp [Category.assoc]
  have hEquiv : γ[G, G ⊗ P] ≫ γ[G, P] = (G ◁ γ[G, P]) ≫ γ[G, P] := by
    have hmul := ModObj.mul_smul (M := G) P
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso] at hmul
    have hγE : γ[G, G ⊗ P] = (α_ G G P).inv ≫ (μ[G] ▷ P) := TauCeti.freeMod_smul G P
    rw [hγE, Category.assoc, hmul]
    simp
  -- The unit section and its two evaluations.
  set s : P ⟶ G ⊗ P :=
    CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P) with hs_def
  have hsπ : s ≫ snd G P = 𝟙 P := by
    simp [hs_def]
  have hsγ : s ≫ γ[G, P] = 𝟙 P := by
    have hs : s = (λ_ P).inv ≫ (η[G] ▷ P) := by
      rw [hs_def]
      ext <;> simp
    have hone := ModObj.one_smul (M := G) P
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
    rw [hs, Category.assoc, hone]
    simp
  refine ⟨⟨hActOver, ?_, ?_, ?_, ?_⟩, ⟨hEquiv⟩, hsπ, hsγ⟩
  · rw [Over.snd_left]
    infer_instance
  · constructor
    intro y
    refine ⟨s.left y, ?_⟩
    have hπL : s.left ≫ (snd G P).left = 𝟙 P.left := by
      rw [← Over.comp_left, hsπ]
      rfl
    have h2 : (s.left ≫ (snd G P).left) y = y := by
      rw [hπL]
      rfl
    exact h2
  · rw [Over.snd_left]
    infer_instance
  · exact trivialTorsor_torsorMap_isIso G P

end HodgeAtoms.Stack
