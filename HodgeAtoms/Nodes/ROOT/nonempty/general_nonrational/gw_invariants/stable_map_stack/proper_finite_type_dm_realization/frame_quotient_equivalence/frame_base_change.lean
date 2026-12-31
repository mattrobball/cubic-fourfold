module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- Base change holds for the polarized direct image of a stable map of degree `d`: for every
cartesian map of marked families into such a family, the base change map is an isomorphism. -/
@[blueprint "HodgeAtoms.Stack.isIso_polBaseChange"]
theorem isIso_polBaseChange (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.over.hom s).Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd Y.over.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))}
    (pol : StableMapPolarizationData Y.over
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hH n d hd)
    (hpol : ∀ (S : Over (Spec (.of ℂ))) (v : MarkedMapObject Y.over.hom S.hom n),
      pol.sheaf S v = HodgeAtoms.stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst _ _)
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))
    {S T : Over (Spec (.of ℂ))} (a : T ⟶ S)
    (w : MarkedMapObject Y.over.hom T.hom n) (v : MarkedMapObject Y.over.hom S.hom n)
    (hv : PrestableMap.IsStableMap v.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) = (d : ℤ))
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _) :
    IsIso ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
      (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom) := by
  have hpoliso : IsIso (pol.pullbackIso a w v c hb hm hf).hom.hom :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).mapIso (pol.pullbackIso a w v c hb hm hf)).hom)
  have he : (1 : ℤ) ≤ 3 * (d : ℤ) + n - 2 := by omega
  have B := boundedPolarizationEmbedding n (d : ℤ) Y N j S ⟨v, hv⟩ (fun K _ _ s => hdeg K s)
  have hbc := (B.2.2 (Int.natCast_nonneg d) he).2.2.1 T.left a.left
  have hbc' : IsIso ((pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := v.of.obj.curve.toBase) (g := a.left)))).app
        (pol.sheaf S v).obj) := by
    rw [hpol S v]
    exact hbc
  have hκ : IsIso hb.isoPullback.hom := inferInstance
  have h : IsIso ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj) :=
    HodgeAtoms.isIso_pushforwardBaseChange_app_of_isIso_source
      (CommSq.mk (pullback.condition (f := v.of.obj.curve.toBase) (g := a.left)))
      hb.isoPullback.hom hb.isoPullback_hom_snd hb.isoPullback_hom_fst hb.toCommSq
      (pol.sheaf S v).obj hbc'
  have h2 : IsIso ((pushforward w.of.obj.curve.toBase).map
      (pol.pullbackIso a w v c hb hm hf).hom.hom) := Functor.map_isIso _ _
  exact IsIso.comp_isIso' h h2

end HodgeAtoms.Stack
