module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The group element carrying one lift to another is the group projection
of the inverse torsor shear. It is unique on the given test scheme. -/
@[blueprint "fppf_torsor_section_translator"]
def fppfTorsorSectionTranslator {S : Scheme.{u}} {G E B V : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [t : IsFppfGTorsor (G := G) π]
    (s₀ s₁ : V ⟶ E) (sameBase : s₀ ≫ π = s₁ ≫ π) :
    {g : V ⟶ G // g • s₀ = s₁ ∧ ∀ h : V ⟶ G, h • s₀ = s₁ → h = g} := by
  let σ := fppfTorsorMap π t.actOver
  let z : V.left ⟶ pullback π.left π.left :=
    pullback.lift s₁.left s₀.left (congrArg Over.Hom.left sameBase.symm)
  let m := z ≫ inv σ
  have recovers : m ≫ σ = z := by simp [m]
  have first : σ ≫ pullback.fst π.left π.left = γ[G, E].left := pullback.lift_fst _ _ _
  have second : σ ≫ pullback.snd π.left π.left = (snd G E).left := pullback.lift_snd _ _ _
  have old : m ≫ (snd G E).left = s₀.left := by
    rw [← second, ← Category.assoc, recovers]
    exact pullback.lift_snd _ _ _
  have newPoint : m ≫ γ[G, E].left = s₁.left := by
    rw [← first, ← Category.assoc, recovers]
    exact pullback.lift_fst _ _ _
  let pair : V ⟶ G ⊗ E := Over.homMk m (by
    rw [← Over.w (snd G E), ← Category.assoc, old, Over.w])
  let g := pair ≫ fst G E
  have hp : pair ≫ snd G E = s₀ := Over.OverMorphism.ext old
  have hg : lift g s₀ = pair := CartesianMonoidalCategory.hom_ext _ _
    (lift_fst _ _) ((lift_snd _ _).trans hp.symm)
  refine ⟨g, ?_, ?_⟩
  · change lift g s₀ ≫ γ[G, E] = s₁
    rw [hg]
    exact Over.OverMorphism.ext newPoint
  · intro h translates
    have eq : (lift h s₀).left ≫ σ = z := by
      apply pullback.hom_ext
      · rw [Category.assoc, first, pullback.lift_fst]
        exact congrArg Over.Hom.left translates
      · rw [Category.assoc, second, pullback.lift_snd]
        exact congrArg Over.Hom.left (lift_snd h s₀)
    have same : lift h s₀ = pair := Over.OverMorphism.ext ((cancel_mono σ).1 (eq.trans recovers.symm))
    exact (lift_fst h s₀).symm.trans (congrArg (· ≫ fst G E) same)

end HodgeAtoms.Stack
