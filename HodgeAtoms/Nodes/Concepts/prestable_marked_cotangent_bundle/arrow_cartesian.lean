module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism of tests of the marked stack acts by a cartesian map of total
spaces and preserves each marking over the underlying base map. -/
theorem markedLift_arrow_cartesian {n : ℕ} {x y : (markedCurveStack.{u} n).CoGrothendieck}
    (t : x ⟶ y) :
    let F := familyOf x.fiber
    let G := familyOf y.fiber
    let p := (familyHom t.fiber).left.hom ≫
      pullback.fst G.space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    IsPullback p F.space.hom.hom G.space.hom.hom (yoneda.map t.base) ∧
      ∀ j, (F.marking j).hom ≫ p = yoneda.map t.base ≫ (G.marking j).hom := by
  intro F G p
  let ψ : F ≅ G.pullback t.base :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op x.base⟩)).map t.fiber).hom.iso
  let e : F.space.left.obj ≅ pullback G.space.hom.hom (yoneda.map t.base) :=
    { hom := ψ.hom.1.left.hom
      inv := ψ.inv.1.left.hom
      hom_inv_id := congrArg (fun r => r.1.left.hom) ψ.hom_inv_id
      inv_hom_id := congrArg (fun r => r.1.left.hom) ψ.inv_hom_id }
  have hb : e.hom ≫ pullback.snd _ _ = F.space.hom.hom :=
    congrArg (·.hom) (Over.w ψ.hom.1)
  constructor
  · refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl hb
    change (e.hom ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb]
  · intro j
    have hm : (F.marking j).hom ≫ e.hom = ((G.pullback t.base).marking j).hom :=
      congrArg (·.hom) (ψ.hom.2 j)
    change (F.marking j).hom ≫ e.hom ≫ pullback.fst _ _ = _
    rw [← Category.assoc, hm]
    exact pullback.lift_fst _ _ _

end HodgeAtoms.Stack
