module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.exists_fineModuli_iso_hilbertGraphFrameScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.exists_point_isIso_of_p1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.frameAction_existsUnique_of_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.torsor_transport

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- Transport the fine moduli and the frame action onto the actual Isom scheme.
The projective-line identity test refers to this same action and this same universal pair. -/
@[blueprint "hilbert_graph_frame_scheme_equivariant_presentation"]
theorem hilbertGraphFrameScheme_equivariantPresentation (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let P := hilbertGraphFrameScheme Y N j n d hd
    let G := (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X
    let VeryAmple := ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H)
    (∃ (hH : VeryAmple) (pol : StableMapPolarizationData Y.over H hH n d hd)
      (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol),
        (∀ (T : CSch) (v : MarkedMapObject Y.over.hom T.hom n), pol.sheaf T v =
          stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H) ∧
        Nonempty (fine.P ≅ P)) ∧
    ∀ (hH : VeryAmple) (pol : StableMapPolarizationData Y.over H hH n d hd)
        (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol) (e : fine.P ≅ P),
      let F := (frameAction_exists.1 Y.over H hH n d hd pol fine).choose
      ∃ action : ModObj G P,
        (∀ (S : CSch) (g : S ⟶ G) (p : S ⟶ P),
          letI := action
          g • p = F.act S g (p ≫ e.inv) ≫ e.hom) ∧
        (N = 1 → IsIso j → n = 0 → d = 1 →
          ∃ (p : (𝟙_ CSch) ⟶ P) (i : P ≅ G),
            IsIso ((fine.pullbackObj (𝟙_ CSch) (p ≫ e.inv)).of.obj.map) ∧
            p ≫ i.hom = 1 ∧
            action.smul ≫ i.hom = (G ◁ i.hom) ≫ μ[G] ∧
            ∀ (S : CSch) (x y : S ⟶ P),
              letI := action
              ∃! g : S ⟶ G, g • x = y) := by
  refine ⟨exists_fineModuli_iso_hilbertGraphFrameScheme Y N j n d hd, ?_⟩
  intro hH pol fine e F
  letI : ModObj (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X fine.P :=
    F.isModObjAction
  have hact : ∀ (S : CSch) (g : S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X)
      (x : S ⟶ fine.P), F.act S g x = g • x :=
    (frameAction_exists.1 Y.over _ hH n d hd pol fine).choose_spec.1
  by_cases hcase : N = 1 ∧ IsIso j ∧ n = 0 ∧ d = 1
  · obtain ⟨hN1, hj, hn, hd1⟩ := hcase
    subst hN1 hn
    obtain ⟨p0, hmap⟩ := exists_point_isIso_of_p1 Y.over j
      (by have := hj; exact Functor.map_isIso (Over.forget _) j) hH d hd hd1 pol fine
    have htor := frameAction_existsUnique_of_isIso Y.over _ hH d hd pol fine F (fun S p => by
      obtain ⟨ρ, -, -, h⟩ :=
        (frameAction_exists.1 Y.over _ hH 0 d hd pol fine).choose_spec.2.2.1 S p
      exact ⟨ρ, h⟩) hmap
    have hiso := hmap _ p0
    obtain ⟨action, hkey, i, hi1, hi2, hP⟩ :=
      exists_iso_of_existsUnique_smul_transport e p0
        (fun S x y => by simpa only [hact] using htor S x y)
    refine ⟨action, fun S g x => (hkey S g x).trans
      (congrArg (· ≫ e.hom) (hact S g (x ≫ e.inv))).symm, fun _ _ _ _ => ?_⟩
    refine ⟨p0 ≫ e.hom, i, ?_, hi1, hi2, hP⟩
    rw [show (p0 ≫ e.hom) ≫ e.inv = p0 by simp]
    exact hiso
  · obtain ⟨action, hkey⟩ := exists_transport_smul
      (G := (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X) e
    exact ⟨action, fun S g x => (hkey S g x).trans
      (congrArg (· ≫ e.hom) (hact S g (x ≫ e.inv))).symm,
      fun hN1 hj hn hd1 => (hcase ⟨hN1, hj, hn, hd1⟩).elim⟩

end HodgeAtoms.HilbertGraph
