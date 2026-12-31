module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

/-- Base change of direct images, with a map of sheaves over each square, composes along squares
placed side by side. -/
@[blueprint "HodgeAtoms.Stack.directImageBaseChange_comp"]
theorem directImageBaseChange_comp {X X' X'' S S' S'' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {f'' : X'' ⟶ S''} {g : S' ⟶ S} {g' : X' ⟶ X} {k : S'' ⟶ S'} {g'' : X'' ⟶ X'}
    (w₁ : CommSq g' f' f g) (w₂ : CommSq g'' f'' f' k)
    (w : CommSq (g'' ≫ g') f'' f (k ≫ g))
    (M : X.Modules) (N : X'.Modules) (O : X''.Modules)
    (P : (Scheme.Modules.pullback g').obj M ⟶ N) (Q : (Scheme.Modules.pullback g'').obj N ⟶ O) :
    (pushforwardBaseChange w).app M ≫
        (pushforward f'').map ((pullbackComp g'' g').inv.app M ≫
          (Scheme.Modules.pullback g'').map P ≫ Q) =
      (pullbackComp k g).inv.app ((pushforward f).obj M) ≫
        (Scheme.Modules.pullback k).map ((pushforwardBaseChange w₁).app M ≫ (pushforward f').map P) ≫
          (pushforwardBaseChange w₂).app N ≫ (pushforward f'').map Q := by
  have h : (Scheme.Modules.pullback k).map ((pushforward f').map P) ≫
        (pushforwardBaseChange w₂).app N =
      (pushforwardBaseChange w₂).app ((Scheme.Modules.pullback g').obj M) ≫
        (pushforward f'').map ((Scheme.Modules.pullback g'').map P) :=
    (pushforwardBaseChange w₂).naturality P
  have c : (pushforward f'').map ((pullbackComp g'' g').hom.app M) ≫
        (pushforward f'').map ((pullbackComp g'' g').inv.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact (pushforward f'').map_id _
  have e : (pushforwardBaseChange w).app M =
      (pullbackComp k g).inv.app ((pushforward f).obj M) ≫
        (Scheme.Modules.pullback k).map ((pushforwardBaseChange w₁).app M) ≫
          (pushforwardBaseChange w₂).app ((Scheme.Modules.pullback g').obj M) ≫
            (pushforward f'').map ((pullbackComp g'' g').hom.app M) :=
    pushforwardBaseChange_horiz_comp w₁ w₂ M
  rw [e]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% c, reassoc_of% h]

/-- Base change of direct images along identity maps is the identity comparison. -/
@[blueprint "HodgeAtoms.Stack.directImageBaseChange_id"]
theorem directImageBaseChange_id {X S : Scheme.{u}} {f : X ⟶ S} (w : CommSq (𝟙 X) f f (𝟙 S))
    (M : X.Modules) :
    (pushforwardBaseChange w).app M ≫ (pushforward f).map ((pullbackId X).hom.app M) =
      (pullbackId S).hom.app ((pushforward f).obj M) := by
  refine pullback_hom_ext fun U s => ?_
  have h2 : ((pullbackId S).hom.app ((pushforward f).obj M)).app ((𝟙 S : S ⟶ S) ⁻¹ᵁ U)
      (Scheme.Hom.pullbackSections (𝟙 S) ((pushforward f).obj M) U s) = s :=
    Scheme.Hom.pullbackSections_id _ U s
  refine Eq.trans ?_ h2.symm
  change ((pullbackId X).hom.app M).app (f ⁻¹ᵁ ((𝟙 S : S ⟶ S) ⁻¹ᵁ U))
      (((pushforwardBaseChange w).app M).app ((𝟙 S : S ⟶ S) ⁻¹ᵁ U)
        (Scheme.Hom.pullbackSections (𝟙 S) ((pushforward f).obj M) U s)) = s
  rw [pushforwardBaseChange_app_app_pullbackSections]
  have e : ∀ (V : X.Opens) (i : V ⟶ V) (x : Γ((Scheme.Modules.pullback (𝟙 X)).obj M, V)),
      ((Scheme.Modules.pullback (𝟙 X)).obj M).presheaf.map i.op x = x := by
    intro V i x
    have : i = 𝟙 V := Subsingleton.elim _ _
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  erw [e]
  exact Scheme.Hom.pullbackSections_id M (f ⁻¹ᵁ U) s

end HodgeAtoms.Stack
