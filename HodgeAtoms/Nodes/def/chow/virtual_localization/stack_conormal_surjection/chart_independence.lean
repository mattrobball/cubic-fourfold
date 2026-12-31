module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

/-!
# A surjection to the conormal sheaf gives one map on each test point of a base change

Let `w` be the base change of a closed immersion `f` along `pZ`, and let `q` be a surjection from the dual of
`N` to the conormal sheaf of `f`. On a test point of the base change, the pullbacks of the values of `q` on
two smooth charts of `f` are equal.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The value of `q` on a smooth chart `A` pulls back to its value on a smooth chart `A₀` which maps to
`A`, and then along an isomorphism `a` from a test point to `A₀`. -/
private theorem pullback_map_eq_of_chart_iso {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    {N : StackFiniteLocallyFreeModule F} (q : StackConormalSurjection f N)
    (A₀ A : ClosedBaseChangeChart f) (hA₀ : IsRepresentableWith (HoldsViaSome @Smooth) A₀.t)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    {x : F.toSchPseudofunctor.CoGrothendieck} {P : Scheme.{u}} {i : x.base ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion i]
    (a : x ⟶ A₀.u) (g : A₀.u ⟶ A.u) (β : schemePointObject A₀.t ⟶ schemePointObject A.t)
    (hg : (Pseudofunctor.CoGrothendieck.map f).map g ≫ A.arrow = A₀.arrow ≫ β)
    {b : P ⟶ A₀.T} (sq₀ : IsPullback i a.base b A₀.immersion)
    (α : x ⟶ A.u) (hα : α = a ≫ g) {ρ : P ⟶ A.T} (hρ : ρ = b ≫ β.base)
    (sq : IsPullback i α.base ρ A.immersion) :
    (dualPullbackIsoOfIso α.base (N.pullback A.u) (N.pullback x)
        (stackFiniteLocallyFree_trans N α)).inv ≫
        (Scheme.Modules.pullback α.base).map (q.map A hA) ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso a.base (N.pullback A₀.u) (N.pullback x)
          (stackFiniteLocallyFree_trans N a)).inv ≫
        (Scheme.Modules.pullback a.base).map (q.map A₀ hA₀) ≫ conormalCartesianMap sq₀ := by
  have sq₁ : IsPullback A₀.immersion g.base β.base A.immersion :=
    (isPullback_of_terminal_arrows A.arrow A.cartesian A₀.arrow A₀.cartesian β g hg.symm).flip
  have hn := q.naturality A₀ A hA₀ hA g β hg sq₁
  have hn' : q.map A₀ hA₀ = (dualPullbackIsoOfIso g.base (N.pullback A.u) (N.pullback A₀.u)
      (stackFiniteLocallyFree_trans N g)).inv ≫
        (Scheme.Modules.pullback g.base).map (q.map A hA) ≫ conormalCartesianMap sq₁ :=
    (Iso.eq_inv_comp _).2 hn.symm
  rw [hn']
  exact (dual_to_conormal_pullback_comp N a g sq₁ sq₀ α hα hρ sq (q.map A hA)).symm

/-- **Independence of the smooth chart.** In a 2-Cartesian square of a closed immersion `f` and a morphism
`pZ`, with base change `w`, let `i` be a terminal arrow from the image of a test point `v` to a test point
`p`, where `p` is smooth over the target. For all smooth charts `A` of `f` and arrows `α`, `β` from `v` and
`p` to `A`, the pullback of the value of `q` on `A` along `α` is the same map. -/
theorem StackConormalSurjection.exists_eq_pullback_of_square {W F Z X : StackInGroupoids.{u}}
    {pW : StackInGroupoids.Hom W F} {f : StackInGroupoids.Hom F X} {w : StackInGroupoids.Hom W Z}
    {pZ : StackInGroupoids.Hom Z X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    (cell : (show W.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w) ≫
        (show Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w f pZ) (hw : IsClosedImmersion w)
    {v : W.toSchPseudofunctor.CoGrothendieck} {p : Z.toSchPseudofunctor.CoGrothendieck}
    (i : (Pseudofunctor.CoGrothendieck.map w).obj v ⟶ p)
    [AlgebraicGeometry.IsClosedImmersion (show v.base ⟶ p.base from i.base)]
    (hi : Nonempty (IsTerminal (CostructuredArrow.mk i)))
    (hp : ∀ (t : StackInGroupoids.Hom (schemeStack p.base) Z) (m : p ⟶ schemePointObject t),
      m.base = 𝟙 _ → IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ)) :
    ∃ Q : (N.pullback ((Pseudofunctor.CoGrothendieck.map pW).obj v)).dual.obj ⟶
        (show v.base ⟶ p.base from i.base).conormal.obj,
      ∀ (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (α : (Pseudofunctor.CoGrothendieck.map pW).obj v ⟶ A.u)
        (β : (Pseudofunctor.CoGrothendieck.map pZ).obj p ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map α ≫ A.arrow =
          squareCellComponent pW f w pZ cell v ≫ (Pseudofunctor.CoGrothendieck.map pZ).map i ≫ β)
        (sq : IsPullback (show v.base ⟶ p.base from i.base) (show v.base ⟶ A.u.base from α.base)
          (show p.base ⟶ A.T from β.base) A.immersion),
        (dualPullbackIsoOfIso α.base (N.pullback A.u)
            (N.pullback ((Pseudofunctor.CoGrothendieck.map pW).obj v))
            (stackFiniteLocallyFree_trans N α)).inv ≫
          (Scheme.Modules.pullback α.base).map (q.map A hA) ≫ conormalCartesianMap sq = Q := by
  obtain ⟨A₀, hA₀, a, a', b, b', haa', hbb', hb'b, ha'a, hab⟩ :=
    exists_closedBaseChangeChart_of_square cell hsq hw i hi hp
  let PF := Pseudofunctor.CoGrothendieck.map f
  have ha : IsIso (show v.base ⟶ A₀.u.base from a.base) :=
    ⟨a'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
  have hb : IsIso (show p.base ⟶ A₀.T from b.base) :=
    ⟨b'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
  have hcb : (show v.base ⟶ p.base from i.base) ≫ (show p.base ⟶ A₀.T from b.base) =
      (show v.base ⟶ A₀.u.base from a.base) ≫ A₀.immersion := by
    have h : a.base ≫ A₀.arrow.base = (squareCellComponent pW f w pZ cell v).base ≫ i.base ≫ b.base :=
      congrArg (fun k => k.base) hab
    rw [squareCellComponent_base] at h
    exact ((h.trans (Category.id_comp _))).symm
  have sq₀ : IsPullback (show v.base ⟶ p.base from i.base) (show v.base ⟶ A₀.u.base from a.base)
      (show p.base ⟶ A₀.T from b.base) A₀.immersion := IsPullback.of_vert_isIso ⟨hcb⟩
  refine ⟨_, fun A hA α β h sq => pullback_map_eq_of_chart_iso q A₀ A hA₀ hA a (a' ≫ α) (b' ≫ β) ?_ sq₀ α
    ?_ ?_ sq⟩
  · calc PF.map (a' ≫ α) ≫ A.arrow = PF.map a' ≫ PF.map α ≫ A.arrow :=
          (congrArg (· ≫ A.arrow) (PF.map_comp a' α)).trans (Category.assoc _ _ _)
      _ = PF.map a' ≫ (PF.map a ≫ A₀.arrow) ≫ b' ≫ β := by
          refine congrArg (PF.map a' ≫ ·) (h.trans ?_)
          refine Eq.trans ?_ (congrArg (· ≫ b' ≫ β) hab.symm)
          simp only [Category.assoc]
          rw [reassoc_of% hbb']
      _ = A₀.arrow ≫ b' ≫ β := by
          refine (congrArg (PF.map a' ≫ ·) (Category.assoc _ _ _)).trans ?_
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A₀.arrow ≫ b' ≫ β)
            ((PF.map_comp a' a).symm.trans ((congrArg PF.map ha'a).trans (PF.map_id _)))).trans
              (Category.id_comp _))
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α) haa').trans
      (Category.id_comp _))).symm
  · have k : b ≫ b' ≫ β = β := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β) hbb').trans
      (Category.id_comp _))
    exact (congrArg (fun k => k.base) k).symm

end HodgeAtoms.Stack
