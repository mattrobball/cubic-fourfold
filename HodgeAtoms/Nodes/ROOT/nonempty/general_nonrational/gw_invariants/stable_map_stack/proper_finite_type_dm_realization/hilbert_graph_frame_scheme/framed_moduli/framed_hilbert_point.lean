module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.graph_hilbert_condition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_family
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A stable map with a map of its curve to the frame space given by a frame of its polarization is
the pullback of the universal embedded family along a framed point of the Hilbert scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_hilbert_point"]
theorem exists_framed_hilbert_point (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] {n d : ℕ}
    (hd : 3 ≤ 3 * d + n) {H : InvertibleSheaf Y.over.left}
    (hH : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
    {W Q : Scheme.{0}} {qB : Q ⟶ Base} [IsSeparated qB] {O1 : InvertibleSheaf Q}
    {q : W ⟶ Q} {r : W ⟶ Y.over.left} {w : W ⟶ Base} (hq : q ≫ qB = w)
    (hWp : IsPullback q r qB Y.over.hom)
    {hwP : IsGrothendieckProjective w} {hwF : LocallyOfFinitePresentation w}
    (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H)))
    (S : Over Base) (v : MarkedMapObject Y.over.hom S.hom n)
    (hst : PrestableMap.IsStableMap v.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (A : InvertibleSheaf v.of.obj.curve.total)
    (hAv : A = stableMapPolarization v.of.obj.curve
      (v.of.obj.map ≫ pullback.fst Y.over.hom S.hom) H)
    {e : ℕ} (coords : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward qB).obj O1.obj)
    (hx : ⨆ k, O1.obj.nonvanishingLocus ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k)) = ⊤)
    (φ : SheafOfModules.free (R := S.left.ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj A.obj)
    (jP : v.of.obj.curve.total ⟶ Q) (hjB : jP ≫ qB = v.of.obj.curve.toBase ≫ S.hom)
    (ψ : (Scheme.Modules.pullback jP).obj O1.obj ≅ A.obj)
    (h : ∀ k, (Scheme.Modules.Hom.app (X := v.of.obj.curve.total) ψ.hom ⊤)
        (jP.pullbackSectionsLE O1.obj ⊤ ⊤ jP.preimage_top.ge
          ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))) =
      (Scheme.Modules.Hom.app (X := S.left) φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) (Fin (e + 1)) (op ⊤) k))
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S.left),
      letI : (pullback v.of.obj.curve.toBase y).Over (Spec (.of K)) :=
        ⟨pullback.snd v.of.obj.curve.toBase y⟩
      let A' := (InvertibleSheaf.pullback (pullback.fst v.of.obj.curve.toBase y)).obj A
      Module.finrank K Γ(A'.obj, ⊤) = e + 1 ∧
        IsVeryAmple K (pullback v.of.obj.curve.toBase y) A' ∧
        ∃ b : Module.Basis (Fin (e + 1)) K Γ(A'.obj, ⊤), ∀ a, b a =
          (pullback.fst v.of.obj.curve.toBase y).pullbackSectionsLE A.obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge ((Scheme.Modules.Hom.app (X := S.left) φ.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) (Fin (e + 1)) (op ⊤) a))) :
    let Hs := bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
      ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)
    let I := (universalIdeal W w ((InvertibleSheaf.pullback q).obj O1)
      ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val
    ∃ (a₀ : S.left ⟶ Hs.left) (_ : a₀ ≫ Hs.hom = S.hom)
      (γ : v.of.obj.curve.total ⟶ I.subscheme),
      IsPullback γ v.of.obj.curve.toBase (I.subschemeι ≫ pullback.fst Hs.hom w) a₀ ∧
      γ ≫ I.subschemeι ≫ pullback.snd Hs.hom w ≫ q = jP ∧
      γ ≫ I.subschemeι ≫ pullback.snd Hs.hom w ≫ r =
        v.of.obj.map ≫ pullback.fst Y.over.hom S.hom ∧
      isFramedNodalPullback qB O1 (I.subschemeι ≫ pullback.fst Hs.hom w)
        (I.subschemeι ≫ pullback.snd Hs.hom w ≫ q) Hs.hom (graph_comm w Hs.hom I qB q hq) a₀ := by
  subst hAv
  subst hH
  intro Hs I
  let π := v.of.obj.curve.toBase
  let f := v.of.obj.map ≫ pullback.fst Y.over.hom S.hom
  have hpre : PrestableFamily π := v.of.obj.curve.prestableFamily
  have hfB : f ≫ Y.over.hom = π ≫ S.hom := by
    have h1 := congrArg (· ≫ S.hom) v.of.obj.w
    simp only [Category.assoc] at h1 ⊢
    rw [← h1, ← pullback.condition]
    simp only [f, Category.assoc]
  let f₀ : v.of.obj.curve.total ⟶ W := hWp.lift jP f (hjB.trans hfB.symm)
  have hf₁ : f₀ ≫ q = jP := hWp.lift_fst _ _ _
  have hf₂ : f₀ ≫ r = f := hWp.lift_snd _ _ _
  have hfw : π ≫ S.hom = f₀ ≫ w := by rw [← hq, ← Category.assoc, hf₁, hjB]
  let δ : v.of.obj.curve.total ⟶ pullback S.hom w := pullback.lift π f₀ hfw
  have hδ₁ : δ ≫ pullback.fst S.hom w = π := pullback.lift_fst _ _ _
  have hδ₂ : δ ≫ pullback.snd S.hom w = f₀ := pullback.lift_snd _ _ _
  have hwpr : IsProper w := inferInstance
  have hδ : IsClosedImmersion δ :=
    isClosedImmersion_of_projection π _ e _ hfib (pullback.fst S.hom w) δ hδ₁
      (pullback.snd S.hom w ≫ q) jP (by rw [← Category.assoc, hδ₂, hf₁]) O1 _ hx ψ h
  let ψ' : (InvertibleSheaf.pullback jP).obj O1 ≅ stableMapPolarization v.of.obj.curve
      (v.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2) :=
    ObjectProperty.isoMk _ ψ
  have hcond := hilbertFiberCondition_ker w ((InvertibleSheaf.pullback q).obj O1)
    ((InvertibleSheaf.pullback r).obj
      ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
    (graphPolynomial (R := ℚ) (3 * d + n - 2) d) (Over.mk S.hom) δ hδ₁ (fun K _ _ y => by
      obtain ⟨hproj, hP⟩ := exists_fibre_hilbertPolynomial n d hd Y N i S v hst hdeg K y
      have e₁ : (pullback.fst π y ≫ δ ≫ pullback.snd S.hom w) ≫ q = pullback.fst π y ≫ jP := by
        rw [Category.assoc, Category.assoc, ← Category.assoc δ, hδ₂, hf₁]
      have e₂ : (pullback.fst π y ≫ δ ≫ pullback.snd S.hom w) ≫ r = pullback.fst π y ≫ f := by
        rw [Category.assoc, Category.assoc, ← Category.assoc δ, hδ₂, hf₂]
      refine ⟨hproj, _, _, ⟨?_⟩, ⟨?_⟩, hP⟩
      · exact (InvertibleSheaf.pullbackCompIsoOfEq e₁).app O1 ≪≫
          ((InvertibleSheaf.pullbackComp (pullback.fst π y) jP).app O1).symm ≪≫
            (InvertibleSheaf.pullback (pullback.fst π y)).mapIso ψ'
      · exact (InvertibleSheaf.pullbackCompIsoOfEq e₂).app _)
  obtain ⟨a₀, ha₀, γ, hγ, hγ₂⟩ := exists_hilbertGraph_point W w _ _ hA _ S.hom δ hcond hδ₁ hδ₂
  have hγq : γ ≫ I.subschemeι ≫ pullback.snd Hs.hom w ≫ q = jP := by
    have h1 := congrArg (· ≫ q) hγ₂
    simp only [Category.assoc] at h1
    exact h1.trans hf₁
  have hγr : γ ≫ I.subschemeι ≫ pullback.snd Hs.hom w ≫ r = f := by
    have h1 := congrArg (· ≫ r) hγ₂
    simp only [Category.assoc] at h1
    exact h1.trans hf₂
  exact ⟨a₀, ha₀, γ, hγ, hγq, hγr, isFramedNodalPullback_of_frames
    hpre.atWorstNodalOfRelativeDimensionOne v.of.property γ hγ _ coords hx φ jP hγq ψ h hfib⟩

end HodgeAtoms.HilbertGraph
