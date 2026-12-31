module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} {U : C}
  {D : Type*} [Category D]

/-- Uniqueness of natural transformations out of a slice site sheafification that
agree on the essential image of the restriction functor. Given an adjunction
`j ⊣ rL` from the slice site to the base site, an object `A₀` of the base and a
tautological section `t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶ rL.obj A₀` such that
every object `X` fits into a pullback square
`IsPullback (adj.unit.app X) (terminal.from X) (rL.map (p X)) t`
(for `p : ∀ X, j.obj X ⟶ A₀`), any two natural transformations `ν₁, ν₂ : F ⟹ G`
into a functor `G` that preserves pullbacks and terminal objects that agree on
all objects of the form `rL.obj Y` are equal. -/
theorem slice_extend_unique
    {F G : Sheaf (J.over U) (Type w) ⥤ D}
    (rL : Sheaf J (Type w) ⥤ Sheaf (J.over U) (Type w))
    {j : Sheaf (J.over U) (Type w) ⥤ Sheaf J (Type w)}
    (adj : j ⊣ rL)
    (A₀ : Sheaf J (Type w))
    (p : ∀ X : Sheaf (J.over U) (Type w), j.obj X ⟶ A₀)
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶ rL.obj A₀)
    (hPull : ∀ X : Sheaf (J.over U) (Type w),
      IsPullback (adj.unit.app X) (terminal.from X) (rL.map (p X)) t)
    [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimit (Functor.empty.{0} (Sheaf (J.over U) (Type w))) G]
    {ν₁ ν₂ : F ⟶ G}
    (hagree : ∀ Y : Sheaf J (Type w), ν₁.app (rL.obj Y) = ν₂.app (rL.obj Y)) :
    ν₁ = ν₂ := by
  ext X
  have hSq : IsPullback (G.map (adj.unit.app X)) (G.map (terminal.from X))
      (G.map (rL.map (p X))) (G.map t) :=
    (hPull X).map G
  have htermG : IsTerminal (G.obj (⊤_ (Sheaf (J.over U) (Type w)))) :=
    IsTerminal.isTerminalObj G _ terminalIsTerminal
  refine hSq.hom_ext ?_ ?_
  · calc ν₁.app X ≫ G.map (adj.unit.app X)
        = F.map (adj.unit.app X) ≫ ν₁.app (rL.obj (j.obj X)) := (ν₁.naturality _).symm
      _ = F.map (adj.unit.app X) ≫ ν₂.app (rL.obj (j.obj X)) := by rw [hagree]
      _ = ν₂.app X ≫ G.map (adj.unit.app X) := ν₂.naturality _
  · calc ν₁.app X ≫ G.map (terminal.from X)
        = F.map (terminal.from X) ≫ ν₁.app (⊤_ (Sheaf (J.over U) (Type w))) := (ν₁.naturality _).symm
      _ = F.map (terminal.from X) ≫ ν₂.app (⊤_ (Sheaf (J.over U) (Type w))) := htermG.hom_ext _ _
      _ = ν₂.app X ≫ G.map (terminal.from X) := ν₂.naturality _

end HodgeAtoms.Stack
