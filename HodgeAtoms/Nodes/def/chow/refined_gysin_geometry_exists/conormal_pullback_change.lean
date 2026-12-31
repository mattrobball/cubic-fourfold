module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false

/-- Compare a smooth chart value to a presentation of its restriction along
a second chart, allowing the closed immersion to be identified by equality. -/
theorem conormal_pullback_change {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    (B A : ClosedBaseChangeChart i)
    (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (a : B.u ⟶ A.u) (b : schemePointObject B.t ⟶ schemePointObject A.t)
    (comm : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow = B.arrow ≫ b)
    {y : F.toSchPseudofunctor.CoGrothendieck} (m : B.u ⟶ y)
    {k : y.base ⟶ B.T} [AlgebraicGeometry.IsClosedImmersion k]
    (q : (N.pullback y).dual.obj ⟶ k.conormal.obj)
    (sm : IsPullback B.immersion m.base (𝟙 B.T) k)
    (hq : Q.map B hB =
      (dualPullbackIsoOfIso m.base _ _ (stackFiniteLocallyFree_trans N m)).inv ≫
        (Scheme.Modules.pullback m.base).map q ≫ conormalCartesianMap sm)
    {j : B.u.base ⟶ B.T} [AlgebraicGeometry.IsClosedImmersion j] (heq : B.immersion = j)
    (sq : IsPullback j a.base b.base A.immersion)
    (sm' : IsPullback j m.base (𝟙 B.T) k) :
    (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).inv ≫
      (Scheme.Modules.pullback a.base).map (Q.map A hA) ≫ conormalCartesianMap sq =
    (dualPullbackIsoOfIso m.base _ _ (stackFiniteLocallyFree_trans N m)).inv ≫
      (Scheme.Modules.pullback m.base).map q ≫ conormalCartesianMap sm' := by
  subst j
  exact ((Iso.inv_comp_eq _).mpr (Q.naturality B A hB hA a b comm sq)).trans hq

end HodgeAtoms.Stack
