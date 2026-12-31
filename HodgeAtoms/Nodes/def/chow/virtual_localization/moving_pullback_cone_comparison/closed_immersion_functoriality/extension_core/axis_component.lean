module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_vertical
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_conormal
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_projection
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "P(" Q "," k "," θ ")" =>
  (dualPullbackIsoOfIso (k).base _ _ (stackFiniteLocallyFree_trans Q k)).hom.app ⊤
    (Scheme.Hom.pullbackSections (k).base _ ⊤ θ)
set_option quotPrecheck false in
local notation "K(" j "," s ")" =>
  Scheme.Modules.Hom.app (j).conormalObjIsoPullbackKer.inv ⊤
    (Scheme.Hom.pullbackSections j (j).ker.sheaf ⊤ s)

theorem coneSpecialization_axisComponent {W : StackInGroupoids.{0}}
    (Q : StackFiniteLocallyFreeModule W) {x y : W.toSchPseudofunctor.CoGrothendieck}
    (a : x ⟶ y) {T T' : Scheme.{0}} (j : y.base ⟶ T) (j' : x.base ⟶ T')
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsClosedImmersion j']
    (b : T' ⟶ T) (sq : j' ≫ b = a.base ≫ j)
    (q : (Q.pullback y).dual.obj ⟶ j.conormal.obj)
    (p : (Q.pullback x).dual.obj ⟶ j'.conormal.obj)
    (hp : (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫ p =
      (Scheme.Modules.pullback a.base).map q ≫ conormalSquareMap sq)
    {I : Type} (v : I → Q.carrier.val.obj (op y)) (i : I)
    (θ : Γ((Q.pullback y).dual.obj, ⊤))
    (hd : ∀ l, (verticalEvaluation (Q.pullback y) S(Q,y,v l)).app ⊤ θ =
      if i = l then (1 : Γ(y.base, ⊤)) else 0)
    (s : Γ(j.ker.sheaf, ⊤)) (s' : Γ(j'.ker.sheaf, ⊤))
    (hs : j'.ker.sheafι.app ⊤ s' = b.appTop (j.ker.sheafι.app ⊤ s))
    (hq : q.app ⊤ θ = -K(j,s)) :
    ∃ t : Γ((Q.pullback x).dual.obj, ⊤),
      (∀ l, (verticalEvaluation (Q.pullback x) S(Q,x,Q.carrier.val.map a.op (v l))).app ⊤ t =
        if i = l then (1 : Γ(x.base, ⊤)) else 0) ∧ p.app ⊤ t = -K(j',s') := by
  refine ⟨P(Q,a,θ), fun l => ?_, coneSpecialization_axisConormal sq _ q p hp θ s s' hs hq⟩
  refine (coneSpecialization_axisDual Q a θ (v l)).trans ?_
  rw [hd]
  split
  · exact map_one a.base.appTop.hom
  · exact map_zero a.base.appTop.hom
end HodgeAtoms.Stack
