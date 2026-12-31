module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator

public section

open CategoryTheory AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}


/-- Testing equality of two `G`-equivariant maps out of an fppf `G`-torsor at one lift
does not depend on the chosen lift over the same base point. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.torsor_lift_equalizer_test"]
theorem torsorLift_comp_eq_iff {G E B P V : Over S} [GrpObj G] [ModObj G E] [ModObj G P]
    (π : E ⟶ B) [IsFppfGTorsor (G := G) π] (a b : E ⟶ P) [IsModHom G a] [IsModHom G b]
    (x y : V ⟶ E) (sameBase : x ≫ π = y ≫ π) :
    x ≫ a = x ≫ b ↔ y ≫ a = y ≫ b := by
  obtain ⟨g, hg, -⟩ := fppfTorsorSectionTranslator (G := G) π x y sameBase
  obtain ⟨h, hh, -⟩ := fppfTorsorSectionTranslator (G := G) π y x sameBase.symm
  constructor
  · intro h1
    calc y ≫ a = (g • x) ≫ a := by rw [hg]
      _ = g • (x ≫ a) := IsModHom.map_smul a g x
      _ = g • (x ≫ b) := by rw [h1]
      _ = (g • x) ≫ b := (IsModHom.map_smul b g x).symm
      _ = y ≫ b := by rw [hg]
  · intro h1
    calc x ≫ a = (h • y) ≫ a := by rw [hh]
      _ = h • (y ≫ a) := IsModHom.map_smul a h y
      _ = h • (y ≫ b) := by rw [h1]
      _ = (h • y) ≫ b := (IsModHom.map_smul b h y).symm
      _ = x ≫ b := by rw [hh]

/-- If an fppf `G`-torsor has a section, equality of two `G`-equivariant maps out of it
is tested at that section. -/
theorem torsor_eq_iff_section_comp_eq {G E B P : Over S} [GrpObj G] [ModObj G E] [ModObj G P]
    (π : E ⟶ B) [IsFppfGTorsor (G := G) π] (a b : E ⟶ P) [IsModHom G a] [IsModHom G b]
    (s : B ⟶ E) (hs : s ≫ π = 𝟙 B) :
    a = b ↔ s ≫ a = s ≫ b := by
  have sameBase : (π ≫ s) ≫ π = (𝟙 E) ≫ π := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  constructor
  · intro h
    rw [h]
  · intro h
    have key : (π ≫ s) ≫ a = (π ≫ s) ≫ b := by
      calc (π ≫ s) ≫ a = π ≫ (s ≫ a) := Category.assoc π s a
        _ = π ≫ (s ≫ b) := by rw [h]
        _ = (π ≫ s) ≫ b := (Category.assoc π s b).symm
    have h2 := (torsorLift_comp_eq_iff (G := G) π a b (π ≫ s) (𝟙 E) sameBase).mp key
    simpa using h2

/-- If `t : V ⟶ B` admits a lift `x` to an fppf `G`-torsor `E`, equality of two
`G`-equivariant maps out of `E` at `x` tests equality on a whole fibre product
`V ×_B E`, i.e. at its second projection, for any pullback square. -/
theorem torsor_comp_eq_iff_isPullback_snd_comp_eq {G E B P V W : Over S} [GrpObj G] [ModObj G E]
    [ModObj G P] (π : E ⟶ B) [IsFppfGTorsor (G := G) π] (a b : E ⟶ P) [IsModHom G a] [IsModHom G b]
    (t : V ⟶ B) (x : V ⟶ E) (hx : x ≫ π = t) (p₁ : W ⟶ V) (p₂ : W ⟶ E)
    (hpb : IsPullback p₁ p₂ t π) :
    x ≫ a = x ≫ b ↔ p₂ ≫ a = p₂ ≫ b := by
  have sameBase : p₂ ≫ π = (p₁ ≫ x) ≫ π := by
    calc p₂ ≫ π = p₁ ≫ t := hpb.w.symm
      _ = p₁ ≫ (x ≫ π) := by rw [hx]
      _ = (p₁ ≫ x) ≫ π := (Category.assoc p₁ x π).symm
  constructor
  · intro h1
    apply (torsorLift_comp_eq_iff (G := G) π a b p₂ (p₁ ≫ x) sameBase).mpr
    calc (p₁ ≫ x) ≫ a = p₁ ≫ (x ≫ a) := Category.assoc p₁ x a
      _ = p₁ ≫ (x ≫ b) := by rw [h1]
      _ = (p₁ ≫ x) ≫ b := (Category.assoc p₁ x b).symm
  · intro h1
    let σ : V ⟶ W := hpb.lift (𝟙 V) x (by rw [Category.id_comp, hx])
    have hσ : σ ≫ p₂ = x := hpb.lift_snd (𝟙 V) x (by rw [Category.id_comp, hx])
    calc x ≫ a = (σ ≫ p₂) ≫ a := by rw [hσ]
      _ = σ ≫ (p₂ ≫ a) := Category.assoc σ p₂ a
      _ = σ ≫ (p₂ ≫ b) := by rw [h1]
      _ = (σ ≫ p₂) ≫ b := (Category.assoc σ p₂ b).symm
      _ = x ≫ b := by rw [hσ]

end HodgeAtoms.Stack
