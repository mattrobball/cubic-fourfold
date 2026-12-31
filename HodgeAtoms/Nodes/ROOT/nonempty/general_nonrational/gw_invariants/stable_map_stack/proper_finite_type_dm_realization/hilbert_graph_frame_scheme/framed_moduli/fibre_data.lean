module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The sections of a frame of the pushed forward polarization of a stable map restrict, on every
geometric fibre, to a basis of the sections of a very ample line bundle. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_data"]
theorem fibre_data_of_frame (Y : Over Base) (H : InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) (pol : StableMapPolarizationData Y H hH n d hd)
    (S : Over Base) (v : MarkedMapObject Y.hom S.hom n)
    (hsheaf : pol.sheaf S v = stableMapPolarization v.of.obj.curve
      (v.of.obj.map ≫ pullback.fst Y.hom S.hom) H)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    {e : ℕ} (φ : SheafOfModules.free (R := S.left.ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S.left) :
    letI : (pullback v.of.obj.curve.toBase y).Over (Spec (.of K)) :=
      ⟨pullback.snd v.of.obj.curve.toBase y⟩
    let A' := (InvertibleSheaf.pullback (pullback.fst v.of.obj.curve.toBase y)).obj (pol.sheaf S v)
    Module.finrank K Γ(A'.obj, ⊤) = e + 1 ∧ IsVeryAmple K (pullback v.of.obj.curve.toBase y) A' ∧
      ∃ b : Module.Basis (Fin (e + 1)) K Γ(A'.obj, ⊤), ∀ a, b a =
        (pullback.fst v.of.obj.curve.toBase y).pullbackSectionsLE (pol.sheaf S v).obj ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge ((Scheme.Modules.Hom.app (X := S.left) φ.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) (Fin (e + 1)) (op ⊤) a)) := by
  letI : (pullback v.of.obj.curve.toBase y).Over (Spec (.of K)) :=
    ⟨pullback.snd v.of.obj.curve.toBase y⟩
  intro A'
  have hbc := framedModuli_isIso_pushforwardBaseChange Y H hH n d hd S ⟨v, v_stable⟩ v_deg
    (pol.sheaf S v) hsheaf (Spec (.of K)) y
  let sq : CommSq (pullback.fst v.of.obj.curve.toBase y) (pullback.snd v.of.obj.curve.toBase y)
    v.of.obj.curve.toBase y := ⟨pullback.condition⟩
  have hva := (pol.fiber_veryAmple_and_degree S v v_stable v_deg K y).2.1
  obtain ⟨b, hb⟩ := exists_basis_of_frame (X := pullback v.of.obj.curve.toBase y) A'.obj
    (pulledFrame sq (Iso.refl _) φ hbc)
  have hb' : ∀ a, b a =
      (pullback.fst v.of.obj.curve.toBase y).pullbackSectionsLE (pol.sheaf S v).obj ⊤ ⊤
        (Scheme.Hom.preimage_top _).ge ((Scheme.Modules.Hom.app (X := S.left) φ.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) (Fin (e + 1)) (op ⊤) a)) :=
    fun a => (hb a).trans (pulledFrame_app_freeBasis sq (Iso.refl _) φ hbc a)
  refine ⟨?_, hva, b, hb'⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end HodgeAtoms.HilbertGraph
