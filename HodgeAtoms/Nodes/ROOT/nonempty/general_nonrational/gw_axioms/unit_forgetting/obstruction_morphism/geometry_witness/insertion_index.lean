module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_marking_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_forgetful_charts
public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

/-- Smooth marking charts indexed by any initial segment, allowing the
two orders of adding the new mark and the auxiliary markings. -/
@[blueprint "HodgeAtoms.Stack.insertion_marking_chart"]
theorem insertion_marking_chart (S : Scheme.{0}) {n m r : ℕ}
    (hr : 3 ≤ r) (h : n + m = r) (d : Fin n ↪ Fin r) (hd : ∀ i, (d i).val = i.val) :
    let F := prestableCurveStack n S
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      ∃ (M : Over S) (U : universalStableMarkedCurve M r)
        (q : (schemeStack M.left).toSchPseudofunctor ⟶ sliceExtension F),
        IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) q ∧
        let D := (markedCurveFamilies n).obj ⟨op M.left⟩
        let z := (q.app ⟨op M.left⟩).toFunctor.obj
          (show ULift.{1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 _⟩⟩)
        let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
          (SliceExtension.base_eq z).symm ▸ z.1.fiber
        let C := ((ShrinkHoms.inverse D).obj z').obj.of
        SliceExtension.g z = M.hom ∧
        ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
          e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
          ∀ i : Fin n, yoneda.map (U.family.obj.of.obj.curve.marking (d i)) ≫ e.hom =
            (C.marking i).hom := by
  subst r
  intro F hG hS
  obtain ⟨M,q,hq⟩ := stableMarkingForgetfulCharts S n hG hS
  let j : {m : ℕ // 3 ≤ n + m} := ⟨m,hr⟩
  have hs := insertion_marking_smooth S n hG hS m hr (M j) (q j) (hq j)
  obtain ⟨_,hb,U,e,he,hm⟩ := hq j
  refine ⟨M j,U,q j,hs,?_,e,he,?_⟩
  · have ht := congrArg (fun a => a.app (op (M j).left) (𝟙 (M j).left)) hb
    exact ht.trans (Category.id_comp (M j).hom)
  · intro i
    rw [show d i = Fin.castAdd m i from Fin.ext (hd i)]
    exact hm i

end HodgeAtoms.Stack
