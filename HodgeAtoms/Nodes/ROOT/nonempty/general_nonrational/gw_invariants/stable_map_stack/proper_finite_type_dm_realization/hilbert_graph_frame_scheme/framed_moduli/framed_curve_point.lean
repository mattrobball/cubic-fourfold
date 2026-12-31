module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_hilbert_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A framed stable map is the pullback of the universal stable map along a point of the rigidified
Hilbert locus, with the pullback of the line bundle of the frame space identified with its
polarization so that the coordinates go to the frame. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_curve_point"]
theorem exists_framed_curve_point (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] {n d : ℕ}
    (hd : 3 ≤ 3 * d + n) {H : InvertibleSheaf Y.over.left}
    (hHi : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
    (pol : StableMapPolarizationData Y.over H hH n d hd)
    {W Q : Scheme.{0}} {qB : Q ⟶ Base} [IsSeparated qB] {O1 : InvertibleSheaf Q}
    {q : W ⟶ Q} {r : W ⟶ Y.over.left} {w : W ⟶ Base} {hq : q ≫ qB = w}
    (hWp : IsPullback q r qB Y.over.hom)
    {hwP : IsGrothendieckProjective w} {hwF : LocallyOfFinitePresentation w}
    {hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H))}
    {D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
        ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).hom
      (universalIdeal W w ((InvertibleSheaf.pullback q).obj O1)
        ((InvertibleSheaf.pullback r).obj H) hA
        (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val n qB O1 q hq}
    {hlfp : LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H) hA
      (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val.subschemeι ≫ pullback.fst _ w)
        D.unmarked.inclusion)}
    {hr : r ≫ Y.over.hom = w} (cut : HilbertGraphRigidifiedCut D Y.over r hr H d)
    (U : FiberwiseStableTrivial D Y.over r hr H cut.toMarked)
    {e : ℕ} (coords : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward qB).obj O1.obj)
    (hx : ⨆ k, O1.obj.nonvanishingLocus ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k)) = ⊤)
    (S : Over Base) (v : MarkedMapObject Y.over.hom S.hom n)
    (hsheaf : pol.sheaf S v = stableMapPolarization v.of.obj.curve
      (v.of.obj.map ≫ pullback.fst Y.over.hom S.hom) H)
    (hmaps : ∀ s : Fin (e + 1) → Γ((pol.sheaf S v).obj, ⊤),
      ⨆ k, (pol.sheaf S v).obj.nonvanishingLocus (s k) = ⊤ →
      ∃ (g : v.of.obj.curve.total ⟶ Q) (_ : g ≫ qB = v.of.obj.curve.toBase ≫ S.hom)
        (ψ : (Scheme.Modules.pullback g).obj O1.obj ≅ (pol.sheaf S v).obj),
        ∀ k, ψ.hom.app ⊤ (g.pullbackSectionsLE O1.obj ⊤ ⊤ g.preimage_top.ge
          ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))) = s k)
    (hst : PrestableMap.IsStableMap v.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    {J : Type} [Finite J] (ε : J ≃ Fin (e + 1))
    (frame_v : SheafOfModules.free (R := S.left.ringCatSheaf) J ≅
      (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) :
    ∃ (a₁ : S.left ⟶ cut.space) (_ : a₁ ≫ testBase D cut.toMarked = S.hom)
      (t : v.of.obj.curve.total ⟶ U.F.curve.total) (jP : v.of.obj.curve.total ⟶ Q)
      (θ : (Scheme.Modules.pullback jP).obj O1.obj ≅ (pol.sheaf S v).obj),
      IsPullback t v.of.obj.curve.toBase U.F.curve.toBase a₁ ∧
      (∀ i, v.of.obj.curve.marking i ≫ t = a₁ ≫ U.F.curve.marking i) ∧
      t ≫ U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked) =
        v.of.obj.map ≫ pullback.fst Y.over.hom S.hom ∧
      t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D = jP ∧
      ∀ j, θ.hom.app ⊤ (jP.pullbackSectionsLE O1.obj ⊤ ⊤ jP.preimage_top.ge
          ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) (ε j)))) =
        (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) J (op ⊤) j) := by
  let φ : SheafOfModules.free (R := S.left.ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj :=
    reindexedFrame v.of.obj.curve.toBase ε.symm frame_v (Iso.refl _)
  have hφ : ∀ j, (Scheme.Modules.Hom.app (X := S.left) φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) (Fin (e + 1)) (op ⊤) (ε j)) =
      (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) J (op ⊤) j) := by
    intro j
    have h1 := reindexedFrame_app_freeBasis v.of.obj.curve.toBase ε.symm frame_v
      (Iso.refl (pol.sheaf S v).obj) (ε j)
    rw [ε.symm_apply_apply] at h1
    exact h1
  have hfib := fibre_data_of_frame Y.over H hH n d hd pol S v hsheaf hst hdeg φ
  obtain ⟨jP, hjB, θ, hθ⟩ := hmaps _ (iSup_nonvanishingLocus_of_fibres v.of.obj.curve.toBase
    (pol.sheaf S v) e _ hfib)
  obtain ⟨a₀, ha₀, γ, hγ, hγq, hγr, hfr⟩ := exists_framed_hilbert_point Y N i hd hHi hq hWp hA S v
    hst hdeg (pol.sheaf S v) hsheaf coords hx φ jP hjB θ hθ hfib
  obtain ⟨a₁, ha₁, t, ht, hσ, hf, hp⟩ := exists_cut_point cut U S.hom v hst
    (fun K _ _ y => by rw [fiberEulerDegree_def]; exact hdeg K y) a₀ ha₀ hfr γ hγ jP hγq hγr
    (ObjectProperty.isoMk _ (θ ≪≫ eqToIso (congrArg (fun M => M.obj) hsheaf)))
  exact ⟨a₁, ha₁, t, jP, θ, ht, hσ, hf, hp, fun j => (hθ (ε j)).trans (hφ j)⟩

end HodgeAtoms.HilbertGraph
