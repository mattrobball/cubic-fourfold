module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_curve_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.extra_mark_transport
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_ideal

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

theorem qrrCover_markedModel
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
    (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩
      (stableMapDMRealization Y n β)) :
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∃ A : PrestableMap (pullback.snd Y.structureMap T.hom) n,
      let C : Over (Spec (.of ℂ)) := Over.mk (A.curve.toBase ≫ T.hom)
      let X : StackOver (Spec (.of ℂ)) := ⟨schemeStack C.left, schemeStackMap C.hom⟩
      let Z : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
      ∃ (π : StackOver.Hom X Z) (L : StackOver.Hom X (stableMapDMRealization Y (n + 1) β))
        (η : (degreeStableMapProperty Y (n + 1) β).fullsubcategory.obj ⟨op C⟩),
        let F := η.obj.of.obj
        let G := A.pullback A.curve.toBase
        GenusZero A.curve.toBase ∧ π.left = schemeStackMap A.curve.toBase ∧
        IsTwoCartesian π.left L.left f.left q.left ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.X.toSchPseudofunctor) (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
          (π.left.vcomp f.left) (L.left.vcomp q.left)) ∧
        Nonempty ((L.left.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
          HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
            (F := (degreeStableMapProperty Y (n + 1) β).fullsubcategory) C.hom η) ∧
        (∀ (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i)
          (Z : Scheme.{0}) (z : Z ⟶ C.left),
          (s.hom.left.app ⟨op Z⟩).toFunctor.essImage
            ((L.left.app ⟨op Z⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
          z ≫ A.curve.toBase ≫ A.curve.marking i = z) ∧
        ∃ (e : pullback (pullback.snd Y.structureMap T.hom) A.curve.toBase ≅
            pullback Y.structureMap (A.curve.toBase ≫ T.hom))
          (r : F.curve.total ⟶ G.curve.total)
          (hb : r ≫ G.curve.toBase = F.curve.toBase)
          (hs : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _),
          F.curve.marking 0 ≫ r ≫ pullback.fst A.curve.toBase A.curve.toBase = 𝟙 _ ∧
          extraMarkFiberDescription (Nat.succ_pos n) F G e r hb (F.curve.marking 0 ≫ r) hs := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro q
  obtain ⟨ξ0, πS, L, η0, θ, hπS, -, hfib, hLval, -, ψ, hdiag⟩ :=
    stabilizationPullback_curveSquare_stableRange Y n β hStable T f
  let A : PrestableMap (pullback.snd Y.structureMap T.hom) n := ξ0.obj.of.obj
  let C : Over (Spec (.of ℂ)) := Over.mk (A.curve.toBase ≫ T.hom)
  let π : C ⟶ T := Over.homMk A.curve.toBase rfl
  let F := η0.obj.of.obj
  let G := A.pullback A.curve.toBase
  have hCart : IsTwoCartesian πS.left L.left f.left q.left := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff,
      StackOver.twoFibreProductLiftWithCells_left] at hfib
    exact isTwoCartesian_of_lift_isEquivalence πS.left L.left f.left q.left θ
      (fun b => hfib b.unop)
  obtain ⟨-, -, -, hFibers⟩ := actualStabilizationStableRange_curve_and_fibers Y n β hStable
  obtain ⟨hbase, -, -, hdesc⟩ := hFibers C η0
  let d := (actualStabilizationStableRange Y n β hStable).2.val
  let G₀ := ((d.1.app ⟨op C⟩).toFunctor.obj η0).obj.of.obj
  let e : pullback (pullback.snd Y.structureMap T.hom) A.curve.toBase ≅
      pullback Y.structureMap (A.curve.toBase ≫ T.hom) :=
    pullbackLeftPullbackSndIso Y.structureMap T.hom A.curve.toBase
  have he : e.hom ≫ pullback.snd Y.structureMap (A.curve.toBase ≫ T.hom) =
      pullback.snd (pullback.snd Y.structureMap T.hom) A.curve.toBase :=
    pullbackLeftPullbackSndIso_hom_snd Y.structureMap T.hom A.curve.toBase
  let u : G₀.curve ≅ G.curve :=
    { hom := ψ.hom.hom.iso.hom.hom.curve
      inv := ψ.inv.hom.iso.hom.hom.curve
      hom_inv_id := congrArg (fun m => m.hom.iso.hom.hom.curve) ψ.hom_inv_id
      inv_hom_id := congrArg (fun m => m.hom.iso.hom.hom.curve) ψ.inv_hom_id }
  have hmapEq : G.map ≫ e.hom = ((markedMapPull Y.structureMap n π).obj ξ0.obj).of.obj.map := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
        PrestableMap.pullback_map_fst_assoc]
      exact (Category.assoc _ _ _).trans
        (HodgeAtoms.HilbertGraph.markedMapPull_map_fst Y.structureMap n π ξ0.obj).symm
    · rw [Category.assoc, he, G.w]
      exact ((markedMapPull Y.structureMap n π).obj ξ0.obj).of.obj.w.symm
  have humap : u.hom.hom ≫ G.map ≫ e.hom = G₀.map := by
    rw [hmapEq]
    exact ψ.hom.hom.iso.hom.hom.hom_comp_map
  let r : F.curve.total ⟶ G.curve.total := d.2.2.2 C η0 ≫ u.hom.hom
  have hb : r ≫ G.curve.toBase = F.curve.toBase := by
    rw [Category.assoc, u.hom.hom_comp_toBase, hbase]
  have hs : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _ := by
    rw [Category.assoc, hb, F.curve.marking_comp_toBase]
  have h0 : F.curve.marking 0 ≫ r ≫ pullback.fst A.curve.toBase A.curve.toBase = 𝟙 _ := by
    let r₀ : F.curve.total ⟶ G₀.curve.total := d.2.2.2 C η0
    let uH : G₀.curve.total ⟶ pullback A.curve.toBase A.curve.toBase := u.hom.hom
    change F.curve.marking 0 ≫ (r₀ ≫ uH) ≫ pullback.fst A.curve.toBase A.curve.toBase = 𝟙 _
    rw [Category.assoc r₀ uH]
    exact hdiag
  have hd : extraMarkFiberDescription (Nat.succ_pos n) F G e r hb (F.curve.marking 0 ≫ r) hs :=
    extraMarkFiberDescription_postcomp_target_iso F G₀ G e he u humap (d.2.2.2 C η0) hbase
      (F.curve.marking 0 ≫ d.2.2.2 C η0)
      (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase])
      hdesc r rfl hb (F.curve.marking 0 ≫ r) (Category.assoc _ _ _).symm hs
  refine ⟨A, πS, L, η0, ξ0.obj.of.property, hπS, hCart, ⟨θ⟩, hLval, ?_, e, r, hb, hs, h0, hd⟩
  intro i s Z z
  refine (forgettingCartier_chart_incidence Y n β hStable i C.left L.left C.hom η0
    hLval s Z z).trans ?_
  have hu : Mono u.hom.hom := by
    have hh : u.hom.hom ≫ u.inv.hom = 𝟙 _ := congrArg (fun m => m.hom) u.hom_inv_id
    exact mono_of_mono_fac hh
  change z ≫ F.curve.marking 0 ≫ d.2.2.2 C η0 = z ≫ G₀.curve.marking i ↔ _
  rw [← cancel_mono u.hom.hom, Category.assoc, Category.assoc, Category.assoc,
    u.hom.marking_comp_hom]
  change z ≫ F.curve.marking 0 ≫ r = z ≫ G.curve.marking i ↔ _
  have hfst : G.curve.marking i ≫ pullback.fst A.curve.toBase A.curve.toBase =
      A.curve.toBase ≫ A.curve.marking i := A.curve.pullback_marking_fst _ _
  let w := pullback.fst A.curve.toBase A.curve.toBase
  have hl : (z ≫ F.curve.marking 0 ≫ r) ≫ w = z :=
    (Category.assoc z (F.curve.marking 0 ≫ r) w).trans
      ((congrArg (fun v => z ≫ v) ((Category.assoc (F.curve.marking 0) r w).trans h0)).trans
        (Category.comp_id z))
  have hr : (z ≫ G.curve.marking i) ≫ w = z ≫ A.curve.toBase ≫ A.curve.marking i :=
    (Category.assoc z (G.curve.marking i) w).trans (congrArg (fun v => z ≫ v) hfst)
  constructor
  · intro H
    exact hr.symm.trans ((congrArg (fun v => v ≫ w) H.symm).trans hl)
  · intro H
    apply pullback.hom_ext
    · exact hl.trans (hr.trans H).symm
    · change _ ≫ G.curve.toBase = _ ≫ G.curve.toBase
      rw [Category.assoc, Category.assoc, hb, F.curve.marking_comp_toBase,
        Category.assoc, G.curve.marking_comp_toBase]
      rfl

end HodgeAtoms.Stack
