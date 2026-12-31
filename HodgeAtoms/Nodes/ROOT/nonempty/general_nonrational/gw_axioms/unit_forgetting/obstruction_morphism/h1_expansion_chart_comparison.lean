module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_expansion_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_marked_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.constant_map_range

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Compare a stable contraction with an expansion in a chart whose old
marked curve is identified with that of the contracted stable map. -/
theorem forgettingExpansionChartComparison {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hr : r ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hm : r ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (Q : PointedPrestableFamily S n)
    (b : MarkedCurveFamily.ofPointed G.curve ≅ MarkedCurveFamily.ofPointed Q)
    (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 S)
    (h0 : yoneda.map (F.curve.marking 0 ≫ r) ≫ b.hom.1.left.hom = yoneda.map δ)
    (P : PointedPrestableFamily S (n + 1)) (hP : GenusZero P.toBase)
    (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
    (hx : extraMarkFiberDescription (Nat.succ_pos n)
      (PrestableMap.const (q := 𝟙 S) P (𝟙 S) (by simp))
      (PrestableMap.const (q := 𝟙 S) Q (𝟙 S) (by simp)) (Iso.refl S) c hc δ hδ) :
    ∃! a : MarkedCurveFamily.ofPointed F.curve ≅ MarkedCurveFamily.ofPointed P,
      a.hom.1.left.hom ≫ yoneda.map c = yoneda.map r ≫ b.hom.1.left.hom := by
  let z : yoneda.obj G.curve.total ≅ yoneda.obj Q.total :=
    { hom := b.hom.1.left.hom
      inv := b.inv.1.left.hom
      hom_inv_id := by
        have h := congrArg (fun f : MarkedCurveFamily.ofPointed G.curve ⟶
            MarkedCurveFamily.ofPointed G.curve => f.1.left.hom) b.hom_inv_id
        exact h
      inv_hom_id := by
        have h := congrArg (fun f : MarkedCurveFamily.ofPointed Q ⟶
            MarkedCurveFamily.ofPointed Q => f.1.left.hom) b.inv_hom_id
        exact h }
  let e : G.curve.total ≅ Q.total := yoneda.preimageIso z
  have he : yoneda.map e.hom = b.hom.1.left.hom := yoneda.map_preimage z.hom
  have hb : e.hom ≫ Q.toBase = G.curve.toBase := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, he]
    have h := congrArg InducedCategory.Hom.hom (Over.w b.hom.1)
    exact h
  have hmark : ∀ i, G.curve.marking i ≫ e.hom = Q.marking i := by
    intro i
    apply yoneda.map_injective
    rw [yoneda.map_comp, he]
    have h := congrArg InducedCategory.Hom.hom (b.hom.2 i)
    exact h
  let G' : PrestableMap q n :=
    ⟨Q, e.inv ≫ G.map, by rw [Category.assoc, G.w, ← hb, Iso.inv_hom_id_assoc]⟩
  let d : G ≅ G' := PrestableMap.isoMk
    (PointedPrestableFamily.isoMk e hb hmark) (by
      rw [PointedPrestableFamily.isoMk_hom_hom]
      exact Iso.hom_inv_id_assoc e G.map)
  have hr' : (r ≫ e.hom) ≫ Q.toBase = F.curve.toBase := by
    rw [Category.assoc, hb, hr]
  have hfib' : IsForgottenMarkFiberContraction F G' 0 (r ≫ e.hom) hr' :=
    isForgottenMarkFiberContraction_postcomp_iso (G' := G') 0 e.hom hb hfib
  have hm' : (r ≫ e.hom) ≫ G'.map = F.map := by
    change (r ≫ e.hom) ≫ e.inv ≫ G.map = F.map
    rw [Category.assoc, Iso.hom_inv_id_assoc, hm]
  have hs' : ∀ i : Fin n, F.curve.marking i.succ ≫ r ≫ e.hom = Q.marking i := by
    intro i
    rw [← Category.assoc, hs, hmark]
  have h0' : F.curve.marking 0 ≫ r ≫ e.hom = δ := by
    apply yoneda.map_injective
    rw [← Category.assoc, yoneda.map_comp, he]
    exact h0
  have hu := forgettingExpansionComparison F G' hF (genusZero_of_iso d hG)
    sF (PrestableMap.IsStableMap.of_iso d sG) (r ≫ e.hom) hr' hfib' hm' hs'
    δ hδ h0' P hP c hc hx
  have ha := forgettingMarkedUnique F.curve P Q.toBase (r ≫ e.hom) hr' c hc hu
  rw [yoneda.map_comp, he] at ha
  exact ha

end HodgeAtoms.Stack
