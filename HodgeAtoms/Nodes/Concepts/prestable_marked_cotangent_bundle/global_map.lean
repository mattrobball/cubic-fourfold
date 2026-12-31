module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Compatibility on the carrier gives compatibility on global sections for
function-valued maps normalized by the identity slice comparisons. -/
theorem markedLift_global_map {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    {x y : X.toSchPseudofunctor.CoGrothendieck} (t : x ⟶ y)
    {B B' : CommRingCat.{u}} (g : B ⟶ B') (r : Spec B ⟶ y.base) (r' : Spec B' ⟶ x.base)
    (c : L.carrier.val.obj (op y) → B) (c' : L.carrier.val.obj (op x) → B')
    (hc : ∀ s, g (c s) = c' (L.carrier.val.map t.op s))
    (D : (L.pullback y).obj ⟶ (Scheme.Modules.pushforward r).obj (𝟙_ (Spec B).Modules))
    (D' : (L.pullback x).obj ⟶ (Scheme.Modules.pushforward r').obj (𝟙_ (Spec B').Modules))
    (hD : ∀ s, (Scheme.ΓSpecIso B).hom (D.app ⊤ s) = c
      ((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
        (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤) s)))
    (hD' : ∀ s, (Scheme.ΓSpecIso B').hom (D'.app ⊤ s) = c'
      ((L.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (L.pullback x).obj).val.app (op ⊤) s))) :
    let u := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback y)).symm ≫
      (stackFiniteLocallyFree_trans L t).hom.hom
    ∀ s : Γ((L.pullback y).obj, ⊤), (Spec.map g).app ⊤ (D.app ⊤ s) =
      D'.app ⊤ (u.app ⊤ (t.base.pullbackSections (L.pullback y).obj ⊤ s)) := by
  intro u s
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B').hom).1
  have h : (Scheme.ΓSpecIso B').hom ((Spec.map g).app ⊤ (D.app ⊤ s)) =
      g ((Scheme.ΓSpecIso B).hom (D.app ⊤ s)) :=
    congrArg (fun l => l (D.app ⊤ s)) (Scheme.ΓSpecIso_naturality g)
  refine h.trans ?_
  rw [hD, hc, hD']
  exact congrArg c' (stackFiniteLocallyFree_carrierProjection_naturality L t.op s).symm

end HodgeAtoms.Stack
