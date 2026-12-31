module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack



/-- The marked curve family associated to a pointed scheme family has genus zero when its base family does. -/
theorem MarkedCurveFamily.ofPointed_genusZero {T : Scheme.{u}} {n : ℕ}
    {F : PointedPrestableFamily T n} (hF : Stack.GenusZero F.toBase) :
    (MarkedCurveFamily.ofPointed F).GenusZero := by
  intro V f _ P e he _
  change Limits.pullback (yoneda.map F.toBase) (yoneda.map f) ≅ yoneda.obj P.total at e
  change e.hom ≫ yoneda.map P.toBase = pullback.snd (yoneda.map F.toBase) (yoneda.map f) at he
  let k := yoneda.preimage (e.inv ≫ pullback.fst _ _)
  have hk : yoneda.map k = e.inv ≫ pullback.fst _ _ :=
    yoneda.map_preimage _
  have hBase : e.inv ≫ pullback.snd (yoneda.map F.toBase) (yoneda.map f) =
      yoneda.map P.toBase := (Iso.inv_comp_eq e).2 he.symm
  apply Stack.GenusZero.of_isPullback (g' := k) (g := f) (π := F.toBase) _ hF
  apply IsPullback.of_map_of_faithful yoneda
  apply IsPullback.of_iso_pullback _ e.symm hk.symm hBase
  exact ⟨by rw [hk, Category.assoc, pullback.condition, ← Category.assoc, hBase]⟩






end HodgeAtoms.Stack
