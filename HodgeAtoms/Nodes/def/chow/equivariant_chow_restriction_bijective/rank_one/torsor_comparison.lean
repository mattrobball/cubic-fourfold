module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map of stacks compatible, up to isomorphism, with maps over a scheme to a third stack over
the scheme is itself a map over the scheme. -/
theorem exists_stackOver_hom_of_iso {B : Scheme.{u}} {X Y Z : StackOver B}
    (f : StackInGroupoids.Hom X.X Y.X) (g : StackOver.Hom Y Z) (l : StackOver.Hom X Z)
    (i : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp g.left) l.left) :
    ∃ f' : StackOver.Hom X Y, f'.left = f := by
  have hg : (g.left ≫ Z.toBase : Y.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) =
    Y.toBase := Over.w g
  have hl : (l.left ≫ Z.toBase : X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) =
    X.toBase := Over.w l
  have key : (f ≫ Y.toBase : X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) =
      X.toBase := by
    rw [← hg, ← hl]
    exact hom_schemeStack_eq_of_iso
      ((Bicategory.associator (B := SchPseudofunctor.{u}) f g.left Z.toBase).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) i Z.toBase)
  exact ⟨Over.homMk f key, rfl⟩

/-- Let `P` be the base change of `f : B ⟶ G` along a point `t : O ⟶ G`, and `E` the base change
of `c : B ⟶ G` along the same point, with a map `r : E ⟶ P` over `O`. For `a : UM ⟶ O`, the base
change `W` of `c` along `UM ⟶ O ⟶ G` maps to the base change `UV` of `f` along the same map, over
`UM`, and this map is a base change of `r`. -/
theorem exists_torsor_comparison_square {B G O E P UM UV W : StackInGroupoids.{u}}
    {f c : StackInGroupoids.Hom B G} {t : StackInGroupoids.Hom O G}
    {a : StackInGroupoids.Hom UM O}
    {x : StackInGroupoids.Hom UV B} {w : StackInGroupoids.Hom UV UM}
    (hUV : IsTwoCartesian x w f (a.vcomp t))
    {p : StackInGroupoids.Hom P B} {pO : StackInGroupoids.Hom P O}
    (hP : IsTwoCartesian p pO f t)
    {y : StackInGroupoids.Hom W B} {τ : StackInGroupoids.Hom W UM}
    (hW : IsTwoCartesian y τ c (a.vcomp t))
    {e : StackInGroupoids.Hom E B} {eO : StackInGroupoids.Hom E O}
    (hE : IsTwoCartesian e eO c t)
    (r : StackInGroupoids.Hom E P)
    (hr : @Iso (E.toSchPseudofunctor ⟶ O.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (r.vcomp pO) eO) :
    ∃ (ρ : StackInGroupoids.Hom W UV) (w₂ : StackInGroupoids.Hom W E)
      (w₁ : StackInGroupoids.Hom UV P), IsTwoCartesian w₂ ρ r w₁ ∧
        Nonempty (@Iso (W.toSchPseudofunctor ⟶ UM.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (ρ.vcomp w) τ) := by
  obtain ⟨w₁, h₁, -⟩ := exists_isTwoCartesian_of_paste hP (Iso.refl _) hUV
  obtain ⟨w₂, h₂, -⟩ := exists_isTwoCartesian_of_paste hE (Iso.refl _) hW
  obtain ⟨ρ, h₃, i⟩ := exists_isTwoCartesian_of_paste (isTwoCartesian_swap h₁) hr
    (isTwoCartesian_swap h₂)
  exact ⟨ρ, w₂, w₁, isTwoCartesian_swap h₃, i⟩

end HodgeAtoms.Stack
