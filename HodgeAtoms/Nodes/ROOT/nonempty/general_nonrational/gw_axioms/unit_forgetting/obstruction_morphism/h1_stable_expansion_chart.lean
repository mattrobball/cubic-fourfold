module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_expansion_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pullback
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso

public section
universe u
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Compare a pulled back stabilization with an expansion chart using only
the image of the distinguished section on the original old curve. -/
theorem forgettingStableExpansionChart {S T V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hr : r ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hm : r ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (g : T ⟶ S) (Q : PointedPrestableFamily T n)
    (b : (MarkedCurveFamily.ofPointed G.curve).pullback g ≅ MarkedCurveFamily.ofPointed Q)
    (δ : T ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 T)
    (h0 : yoneda.map δ ≫ b.inv.1.left.hom ≫
        pullback.fst (yoneda.map G.curve.toBase) (yoneda.map g) =
      yoneda.map g ≫ yoneda.map (F.curve.marking 0 ≫ r))
    (P : PointedPrestableFamily T (n + 1)) (hP : GenusZero P.toBase)
    (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
    (hx : extraMarkFiberDescription (Nat.succ_pos n)
      (PrestableMap.const (q := 𝟙 T) P (𝟙 T) (by simp))
      (PrestableMap.const (q := 𝟙 T) Q (𝟙 T) (by simp)) (Iso.refl T) c hc δ hδ) :
    ∃ a : (MarkedCurveFamily.ofPointed F.curve).pullback g ≅ MarkedCurveFamily.ofPointed P,
      a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
        pullback.fst (yoneda.map G.curve.toBase) (yoneda.map g) =
      pullback.fst (yoneda.map F.curve.toBase) (yoneda.map g) ≫ yoneda.map r := by
  let R := pullback.map F.curve.toBase g G.curve.toBase g r (𝟙 T) (𝟙 S)
    (by simpa using hr.symm) (by simp)
  have hR : R ≫ (G.pullback g).curve.toBase = (F.pullback g).curve.toBase :=
    pullbackMap_comp_toBase_eq hr g
  have hfst : R ≫ pullback.fst G.curve.toBase g = pullback.fst F.curve.toBase g ≫ r :=
    pullback.lift_fst _ _ _
  have hm' : R ≫ (G.pullback g).map = (F.pullback g).map := by
    apply pullback.hom_ext
    · erw [Category.assoc, G.pullback_map_fst, F.pullback_map_fst, ← Category.assoc,
        hfst, Category.assoc, hm]
    · exact (Category.assoc _ _ _).trans
        ((congrArg (R ≫ ·) (G.pullback g).w).trans (hR.trans (F.pullback g).w.symm))
  have hs' (i : Fin n) : (F.pullback g).curve.marking i.succ ≫ R =
      (G.pullback g).curve.marking i := by
    apply pullback.hom_ext
    · erw [Category.assoc, hfst, ← Category.assoc, F.curve.pullback_marking_fst,
        G.curve.pullback_marking_fst, Category.assoc, hs]
    · erw [Category.assoc, hR, PointedPrestableFamily.marking_comp_toBase,
        PointedPrestableFamily.marking_comp_toBase]
  let B := MarkedCurveFamily.ofPointedPullbackIso g G.curve
  let A := (MarkedCurveFamily.ofPointedPullbackIso g F.curve).symm
  have hb : b.inv.1.left.hom ≫ b.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun f : MarkedCurveFamily.ofPointed Q ⟶ _ => f.1.left.hom) b.inv_hom_id
  have hb' : b.hom.1.left.hom ≫ b.inv.1.left.hom = 𝟙 _ :=
    congrArg (fun f : (MarkedCurveFamily.ofPointed G.curve).pullback g ⟶ _ =>
      f.1.left.hom) b.hom_inv_id
  have hB : B.hom.1.left.hom ≫ pullback.fst (yoneda.map G.curve.toBase) (yoneda.map g) =
      yoneda.map (pullback.fst G.curve.toBase g) := PreservesPullback.iso_hom_fst _ _ _
  have hsec : yoneda.map ((F.pullback g).curve.marking 0 ≫ R) ≫ B.hom.1.left.hom =
      yoneda.map δ ≫ b.inv.1.left.hom := by
    apply pullback.hom_ext
    · erw [Category.assoc, hB, Category.assoc, h0, ← yoneda.map_comp, Category.assoc,
        hfst, ← Category.assoc, F.curve.pullback_marking_fst, Category.assoc, yoneda.map_comp g]
    · have u : B.hom.1.left.hom ≫ pullback.snd (yoneda.map G.curve.toBase) (yoneda.map g) =
          yoneda.map (G.pullback g).curve.toBase := congrArg (·.hom) (Over.w B.hom.1)
      have v : b.inv.1.left.hom ≫ pullback.snd (yoneda.map G.curve.toBase) (yoneda.map g) =
          yoneda.map Q.toBase := congrArg (·.hom) (Over.w b.inv.1)
      erw [Category.assoc, u, Category.assoc, v, ← yoneda.map_comp, ← yoneda.map_comp,
        Category.assoc, hR, PointedPrestableFamily.marking_comp_toBase, hδ]
  obtain ⟨a, ha, -⟩ := forgettingExpansionChartComparison (F.pullback g) (G.pullback g)
    (GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase g) hF)
    (GenusZero.of_isPullback (IsPullback.of_hasPullback G.curve.toBase g) hG)
    (sF.pullback g) (sG.pullback g) R hR (isForgottenMarkFiberContraction_pullback hfib g)
    hm' hs' Q (B ≪≫ b) δ hδ (by
      change _ ≫ B.hom.1.left.hom ≫ b.hom.1.left.hom = _
      erw [← Category.assoc, hsec, Category.assoc, hb, Category.comp_id]) P hP c hc hx
  refine ⟨A ≪≫ a, ?_⟩
  have hA : A.hom.1.left.hom ≫ yoneda.map (pullback.fst F.curve.toBase g) =
      pullback.fst (yoneda.map F.curve.toBase) (yoneda.map g) := PreservesPullback.iso_inv_fst _ _ _
  change a.hom.1.left.hom ≫ yoneda.map c = yoneda.map R ≫ B.hom.1.left.hom ≫ b.hom.1.left.hom at ha
  change (A.hom.1.left.hom ≫ a.hom.1.left.hom) ≫ _ = _
  erw [Category.assoc, ← Category.assoc a.hom.1.left.hom, ha, Category.assoc (yoneda.map R), Category.assoc B.hom.1.left.hom,
    ← Category.assoc b.hom.1.left.hom, hb', Category.id_comp, hB, ← yoneda.map_comp, hfst,
    yoneda.map_comp, ← Category.assoc, hA]
  rfl
end HodgeAtoms.Stack
