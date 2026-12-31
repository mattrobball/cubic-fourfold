module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_atlas

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Two isomorphic chart values give arrows to both projected chart objects on which
the universal sections agree, including after every further change of base. -/
theorem coneSpecialization_universalPair {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    {T U W : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack U) V.total)
    (w : StackInGroupoids.Hom (schemeStack W) V.total) (a : T ⟶ U) (b : T ⟶ W)
    (e : Nonempty ((v.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
      (w.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩)) :
    let F := L.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    ∃ (o : X.toSchPseudofunctor.obj ⟨op T⟩)
      (f : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ (map V.proj).obj (schemePointObject v))
      (g : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ (map V.proj).obj (schemePointObject w)),
      f.base = a ∧ g.base = b ∧
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (r : x ⟶ ⟨T, o⟩),
        F.map (r ≫ f).op (V.universal.1 (op (schemePointObject v))) =
        F.map (r ≫ g).op (V.universal.1 (op (schemePointObject w))) := by
  intro F
  let y := (v.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩
  obtain ⟨p, hp⟩ := exists_schemePointObject_arrow_of_iso v y a ⟨Iso.refl _⟩
  obtain ⟨q, hq⟩ := exists_schemePointObject_arrow_of_iso w y b e
  refine ⟨(V.proj.app ⟨op T⟩).toFunctor.obj y, (map V.proj).map p,
    (map V.proj).map q, hp, hq, ?_⟩
  intro x r
  rw [op_comp, op_comp, F.map_comp, F.map_comp]
  exact congrArg (F.map r.op) ((V.universal.2 p.op).trans (V.universal.2 q.op).symm)

end HodgeAtoms.Stack
