module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.fibrewise_very_ample_rigidity_public
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.polarization_rigid
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- On every geometric fibre of a stable degree-`d` marked map, the pullback of the polarization
sheaf of an arbitrary polarization system is very ample with vanishing first cohomology and
`3*d + n - 1` global sections. -/
theorem fibrewiseData_of_pol
    (S : Over B) (v : MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ)) :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let Cₛ := Limits.pullback v.of.obj.curve.toBase s
      letI : Cₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      ∃ L : InvertibleSheaf Cₛ, IsVeryAmple K Cₛ L ∧
        Nonempty (L ≅ (InvertibleSheaf.pullback (Limits.pullback.fst v.of.obj.curve.toBase s)).obj
          (pol.sheaf S v)) ∧
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
        Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = 3 * d + n - 2 + 1 := by
  intro K _ _ s
  dsimp only
  obtain ⟨-, hva, hdeg⟩ := pol.fiber_veryAmple_and_degree S v v_stable v_deg K s
  have hgenus : Stack.GenusZero (v.of.obj.pullback s).curve.toBase :=
    v.of.property.of_isPullback (IsPullback.of_hasPullback v.of.obj.curve.toBase s)
  have hcoh := genusZeroCurve_cohomology_of_isVeryAmple (v.of.obj.pullback s).curve hgenus
    ((InvertibleSheaf.pullback (Limits.pullback.fst v.of.obj.curve.toBase s)).obj
      (pol.sheaf S v)) hva
  refine ⟨_, hva, ⟨Iso.refl _⟩, hcoh.1, ?_⟩
  have h2 := hcoh.2.trans (congrArg (· + 1) hdeg)
  exact_mod_cast h2

/-- The pushforward of the polarization sheaf of an arbitrary polarization system commutes with
base change on stable degree-`d` marked maps. -/
theorem isIso_pushforwardBaseChange_of_pol
    (S : Over B) (v : MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (T : Scheme.{0}) (g : T ⟶ S.left) :
    IsIso ((Scheme.Modules.pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := v.of.obj.curve.toBase) (g := g)))).app
        (pol.sheaf S v).obj) :=
  (fibrewiseVeryAmple_pushforwardBaseChange v.of.obj.curve (pol.sheaf S v)
    (3 * d + n - 2 + 1) (fibrewiseData_of_pol pol S v v_stable v_deg)).2 T g

/-- The polarized pushforward of an arbitrary polarization system commutes with base change along
every cartesian map of marked families over a stable degree-`d` marked map. -/
theorem isIso_polBaseChange_of_pol
    (S T : Over B) (a : T ⟶ S)
    (v : MarkedMapObject Y.hom S.hom n) (w : MarkedMapObject Y.hom T.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _) = w.of.obj.map ≫ Limits.pullback.fst _ _) :
    IsIso ((Scheme.Modules.pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
      (Scheme.Modules.pushforward w.of.obj.curve.toBase).map
        (pol.pullbackIso a w v c hb hm hf).hom.hom) := by
  have hbc' : IsIso ((Scheme.Modules.pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := v.of.obj.curve.toBase) (g := a.left)))).app
        (pol.sheaf S v).obj) :=
    isIso_pushforwardBaseChange_of_pol pol S v v_stable v_deg T.left a.left
  have h : IsIso ((Scheme.Modules.pushforwardBaseChange hb.toCommSq).app
      (pol.sheaf S v).obj) :=
    HodgeAtoms.isIso_pushforwardBaseChange_app_of_isIso_source
      (CommSq.mk (pullback.condition (f := v.of.obj.curve.toBase) (g := a.left)))
      hb.isoPullback.hom hb.isoPullback_hom_snd hb.isoPullback_hom_fst hb.toCommSq
      (pol.sheaf S v).obj hbc'
  have h2 : IsIso ((Scheme.Modules.pushforward w.of.obj.curve.toBase).map
      (pol.pullbackIso a w v c hb hm hf).hom.hom) := Functor.map_isIso _ _
  exact IsIso.comp_isIso' h h2

end HodgeAtoms
