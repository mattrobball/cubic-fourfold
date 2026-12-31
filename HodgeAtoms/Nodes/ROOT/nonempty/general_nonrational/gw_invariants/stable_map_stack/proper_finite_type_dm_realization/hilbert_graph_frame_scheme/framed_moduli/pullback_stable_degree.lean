module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

universe u

variable {B Y : Scheme.{u}} (sY : Y ⟶ B) (n : ℕ)

/-- The fibre Euler degree is unchanged by an isomorphism of the total space. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fiber_degree_iso"]
theorem fiberEulerDegree_of_iso_total {X X' M Y : Scheme.{u}} (e : X' ≅ X) (p : X ⟶ M)
    (g : X ⟶ Y) (H : InvertibleSheaf Y) (K : Type u) [Field K] (a : Spec (.of K) ⟶ M) :
    fiberEulerDegree (e.hom ≫ p) (e.hom ≫ g) H K a = fiberEulerDegree p g H K a := by
  rw [fiberEulerDegree_def, fiberEulerDegree_def]
  letI : (pullback p a).Over (Spec (.of K)) := ⟨pullback.snd p a⟩
  letI : (pullback (e.hom ≫ p) a).Over (Spec (.of K)) := ⟨pullback.snd (e.hom ≫ p) a⟩
  let m : pullback (e.hom ≫ p) a ⟶ pullback p a :=
    pullback.map (e.hom ≫ p) a p a e.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hm : m ≫ (pullback p a ↘ Spec (.of K)) = (pullback (e.hom ≫ p) a ↘ Spec (.of K)) := by
    change m ≫ pullback.snd p a = pullback.snd (e.hom ≫ p) a
    simp [m]
  have hfst : pullback.fst (e.hom ≫ p) a ≫ e.hom ≫ g = m ≫ pullback.fst p a ≫ g := by
    simp [m]
  change ((InvertibleSheaf.pullback (pullback.fst (e.hom ≫ p) a ≫ e.hom ≫ g)).obj H).eulerDegree K =
    ((InvertibleSheaf.pullback (pullback.fst p a ≫ g)).obj H).eulerDegree K
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hfst,
    ← LineBundleClass.pullback_comp]
  exact LineBundleClass.eulerDegree_pullback_of_isIso m hm _

/-- Restriction of a stable marked map along a morphism of test schemes is stable. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable"]
theorem markedMapPull_isStableMap {S T : Over B} (a : S ⟶ T)
    (x : MarkedMapObject sY T.hom n) (hx : PrestableMap.IsStableMap x.of.obj) :
    PrestableMap.IsStableMap ((markedMapPull sY n a).obj x).of.obj := by
  have hsq : IsPullback
      (pullback.fst (pullback.snd sY T.hom) a.left ≫ pullback.fst sY T.hom)
      (pullback.snd (pullback.snd sY T.hom) a.left) sY S.hom := by
    rw [← Over.w a]
    exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback sY T.hom)
  have hm : pullback.map (pullback.snd sY T.hom) a.left sY S.hom
      (pullback.fst sY T.hom) (𝟙 _) T.hom (by simp [pullback.condition]) (by simp) =
        hsq.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  have hh : pullback.map (pullback.snd sY T.hom) a.left sY S.hom
      (pullback.fst sY T.hom) (𝟙 _) T.hom (by simp [pullback.condition]) (by simp) ≫
        pullback.snd sY S.hom = pullback.snd (pullback.snd sY T.hom) a.left := by simp
  have : IsIso (pullback.map (pullback.snd sY T.hom) a.left sY S.hom
      (pullback.fst sY T.hom) (𝟙 _) T.hom (by simp [pullback.condition]) (by simp)) := by
    rw [hm]; infer_instance
  exact (HodgeAtoms.isStableMap_postcomp_iff (x.of.obj.pullback a.left) _ hh).mpr
    (hx.pullback a.left)

/-- The map of a restricted marked map, projected to the target, is the first projection of the
restricted curve followed by the original map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_map_fst"]
theorem markedMapPull_map_fst {S T : Over B} (a : S ⟶ T) (x : MarkedMapObject sY T.hom n) :
    ((markedMapPull sY n a).obj x).of.obj.map ≫ pullback.fst sY S.hom =
      pullback.fst x.of.obj.curve.toBase a.left ≫ x.of.obj.map ≫ pullback.fst sY T.hom := by
  have h1 : ((markedMapPull sY n a).obj x).of.obj.map ≫ pullback.fst sY S.hom =
      (x.of.obj.pullback a.left).map ≫ pullback.fst (pullback.snd sY T.hom) a.left ≫
        pullback.fst sY T.hom := by
    change ((x.of.obj.pullback a.left).map ≫ pullback.map (pullback.snd sY T.hom) a.left sY
      S.hom (pullback.fst sY T.hom) (𝟙 _) T.hom (by simp [pullback.condition]) (by simp)) ≫
        pullback.fst sY S.hom = _
    rw [Category.assoc, pullback.lift_fst]
  exact h1.trans (PrestableMap.pullback_map_fst_assoc x.of.obj a.left _)

/-- Restriction of a marked map along a morphism of test schemes keeps the fibrewise degree of
an invertible sheaf on the target. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_degree"]
theorem markedMapPull_degree (H : InvertibleSheaf Y) (d : ℤ) {S T : Over B} (a : S ⟶ T)
    (x : MarkedMapObject sY T.hom n)
    (hx : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      fiberEulerDegree x.of.obj.curve.toBase (x.of.obj.map ≫ pullback.fst sY T.hom) H K s = d)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left) :
    fiberEulerDegree ((markedMapPull sY n a).obj x).of.obj.curve.toBase
      (((markedMapPull sY n a).obj x).of.obj.map ≫ pullback.fst sY S.hom) H K s = d := by
  have hmap := markedMapPull_map_fst sY n a x
  have hbase : ((markedMapPull sY n a).obj x).of.obj.curve.toBase =
      pullback.snd x.of.obj.curve.toBase a.left := by
    rfl
  rw [hmap]
  change fiberEulerDegree (pullback.snd x.of.obj.curve.toBase a.left)
    (pullback.fst x.of.obj.curve.toBase a.left ≫ x.of.obj.map ≫ pullback.fst sY T.hom) H K s = d
  rw [fiberEulerDegree_pullback]
  exact hx K _

end HodgeAtoms.HilbertGraph
