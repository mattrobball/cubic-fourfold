module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The locus on which a point of the tautological curve misses the i-th
mark is a natural open and contains every other universal marking. -/
theorem tautologicalCurve_away_mark (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let C := (tautologicalCurve Y n β).1
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}
    ∃ U : ∀ T : Over (Spec (.of ℂ)), C.obj ⟨op T⟩ → T.left.Opens,
      (∀ T x y, (x ≅ y) → U T x = U T y) ∧
      (∀ {T V : Over (Spec (.of ℂ))} (g : V ⟶ T) x,
        U V ((C.map g.op.toLoc).toFunctor.obj x) = g.left ⁻¹ᵁ U T x) ∧
      (∀ T (x : C.obj ⟨op T⟩) (t : T.left), t ∈ U T x ↔
        (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) t ∉
          Set.range (x.fst.obj.of.obj.curve.marking i)) ∧
      ∀ T (ξ : M.obj ⟨op T⟩) (j : Fin n), j ≠ i →
        U T (((universalSections Y n β j).app ⟨op T⟩).toFunctor.obj ξ) = ⊤ := by
  have := degreeStableMapProperty_isClosed Y n β
  intro C M
  let z := fun (T : Over (Spec (.of ℂ))) (x : C.obj ⟨op T⟩) =>
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
  let U := fun (T : Over (Spec (.of ℂ))) (x : C.obj ⟨op T⟩) =>
    z T x ⁻¹ᵁ (⟨(Set.range (x.fst.obj.of.obj.curve.marking i))ᶜ,
      (x.fst.obj.of.obj.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩ :
        x.fst.obj.of.obj.curve.total.Opens)
  obtain ⟨-,hom,pull,-⟩ := tautologicalCurve_section_spec Y n β
  refine ⟨U,?_,?_,fun _ _ _ => Iff.rfl,?_⟩
  · intro T x y e
    let l := e.hom.fst.down.hom.iso.hom.hom.curve
    have hz : z T x ≫ l.hom = z T y := hom T x y e.hom
    ext t
    change z T x t ∉ Set.range (x.fst.obj.of.obj.curve.marking i) ↔
      z T y t ∉ Set.range (y.fst.obj.of.obj.curve.marking i)
    have hm : x.fst.obj.of.obj.curve.marking i ≫ l.hom =
        y.fst.obj.of.obj.curve.marking i := l.marking_comp_hom i
    have : IsIso l.hom := inferInstanceAs (IsIso e.hom.fst.down.hom.iso.hom.hom.curve.hom)
    rw [← hz, ← hm]
    apply not_congr
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨v,congrArg (fun u => l.hom u) hv⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,l.hom.isOpenEmbedding.injective hv⟩
  · intro T V g x
    let y := (C.map g.op.toLoc).toFunctor.obj x
    let F := x.fst.obj.of.obj.curve
    let f := pullback.fst F.toBase g.left
    have hz : z V y ≫ f = g.left ≫ z T x := pull g x
    ext t
    change z V y t ∉ Set.range ((F.pullback g.left).marking i) ↔
      z T x (g.left t) ∉ Set.range (F.marking i)
    have he : f (z V y t) = z T x (g.left t) := congrArg (fun k => k t) hz
    rw [← he]
    have : IsClosedImmersion ((F.pullback g.left).marking i) :=
      (F.pullback g.left).isClosedImmersion_marking i
    exact (not_congr (mem_range_of_ker_comap_iff (F.marking i) ((F.pullback g.left).marking i) f (markingPullback_ker F g.left i)
      (z V y t))).symm
  · intro T ξ j hj
    let x := ((universalSections Y n β j).app ⟨op T⟩).toFunctor.obj ξ
    have hz : z T x = x.fst.obj.of.obj.curve.marking j :=
      extraSection_eq_marking_of_hom Y n β j T ξ x (𝟙 x)
    apply top_le_iff.mp
    intro t _
    change z T x t ∉ Set.range (x.fst.obj.of.obj.curve.marking i)
    rw [hz]
    exact fun h => Set.disjoint_left.mp (x.fst.obj.of.obj.curve.pairwise_disjoint_range hj)
      ⟨t,rfl⟩ h

end HodgeAtoms.Stack
