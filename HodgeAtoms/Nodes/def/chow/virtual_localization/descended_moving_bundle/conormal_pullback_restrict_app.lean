module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_chart_eval
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false

/-- Evaluation on a restricted dual section agrees with restricting the value
by the conormal map of the refining square. -/
theorem conormal_pullback_restrict_app {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x') (g : x' ⟶ x)
    {T T' T'' : Scheme.{u}} {i : x.base ⟶ T} {i' : x'.base ⟶ T'} {i'' : x''.base ⟶ T''}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i''] {r : T' ⟶ T} {r' : T'' ⟶ T'}
    {v : x''.base ⟶ x'.base} (hf : f.base = v)
    (sq : IsPullback i' g.base r i) (sq' : IsPullback i'' v r' i')
    (h : x'' ⟶ x) (hh : h = f ≫ g) {ρ : T'' ⟶ T} (hρ : ρ = r' ≫ r)
    (sq'' : IsPullback i'' h.base ρ i) (q : (N.pullback x).dual.obj ⟶ i.conormal.obj)
    (z : Γ((N.pullback x').dual.obj, ⊤)) :
    let qc := (dualPullbackIsoOfIso g.base _ _ (stackFiniteLocallyFree_trans N g)).inv ≫
      (Scheme.Modules.pullback g.base).map q ≫ conormalCartesianMap sq
    let qd := (dualPullbackIsoOfIso h.base _ _ (stackFiniteLocallyFree_trans N h)).inv ≫
      (Scheme.Modules.pullback h.base).map q ≫ conormalCartesianMap sq''
    qd.app ⊤ (((stackFiniteLocallyFree_dual N).carrier.val.map f.op).hom z) =
      (conormalCartesianMap sq').app ⊤ (v.pullbackSections i'.conormal.obj ⊤ (qc.app ⊤ z)) := by
  subst v
  intro qc qd
  let e := dualPullbackIsoOfIso f.base _ _ (stackFiniteLocallyFree_trans N f)
  have he : e.hom ≫ qd =
      (Scheme.Modules.pullback f.base).map qc ≫ conormalCartesianMap sq' :=
    (Iso.eq_inv_comp e).mp (dual_to_conormal_pullback_comp N f g sq sq' h hh hρ sq'' q).symm
  have hn := Scheme.Hom.pullbackSections_naturality f.base _ ⊤ qc z
  exact (congrArg (qd.app ⊤) (dual_restrict_app N f z)).trans
    ((congrArg (fun a => Scheme.Modules.Hom.app a ⊤
      (f.base.pullbackSections (N.pullback x').dual.obj ⊤ z)) he).trans
      (congrArg ((conormalCartesianMap sq').app ⊤) hn))

end HodgeAtoms
