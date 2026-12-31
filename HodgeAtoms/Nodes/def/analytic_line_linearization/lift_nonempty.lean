module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part1
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part3b
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part4
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part5
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».pullback_trivialization_generator
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open Bundle TopologicalSpace Opposite
open scoped MonObj
open scoped Topology

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Transition units in opposite orders multiply to one at a complex point (step of analytic_line_linearization_nonempty) -/
private theorem analyticLineTransInv {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y) :
     ∀ (a b : (analyticLineFrames L).I) (z : ComplexPoint (Over.mk f)),
        z ∈ Point.overOpen ((analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b) →
        Point.evaluate ((analyticLineFrames L).X b ⊓ (analyticLineFrames L).X a)
            ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) b a :
              Γ((Over.mk f).left, (analyticLineFrames L).X b ⊓ (analyticLineFrames L).X a))) z *
          Point.evaluate ((analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b)
            ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) a b :
              Γ((Over.mk f).left, (analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b))) z = 1 
    := by
  have htrans_inv : ∀ (a b : (analyticLineFrames L).I) (z : ComplexPoint (Over.mk f)),
      z ∈ Point.overOpen ((analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b) →
      Point.evaluate ((analyticLineFrames L).X b ⊓ (analyticLineFrames L).X a)
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) b a :
            Γ((Over.mk f).left, (analyticLineFrames L).X b ⊓ (analyticLineFrames L).X a))) z *
        Point.evaluate ((analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b)
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) a b :
            Γ((Over.mk f).left, (analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b))) z = 1 := by
    intro a b z hz
    have hzab : z ∈ (analyticLineCore f L).baseSet a ∩ (analyticLineCore f L).baseSet b := by
      rw [analyticLineCore, topologicalLineBundleOnPoints_baseSet,
        topologicalLineBundleOnPoints_baseSet]
      exact hz
    have h := (analyticLineCore f L).coordChange_comp a b a z ⟨⟨hzab.1, hzab.2⟩, hzab.1⟩ (1 : ℂ)
    rw [analyticLineCore] at h
    have hza' : z ∈ (topologicalLineBundleOnPoints (Over.mk f) L.obj (analyticLineFrames L)).baseSet a := by
      rw [← analyticLineCore]
      exact hzab.1
    rw [topologicalLineBundleOnPoints_coordChange_apply,
      topologicalLineBundleOnPoints_coordChange_apply,
      (topologicalLineBundleOnPoints (Over.mk f) L.obj (analyticLineFrames L)).coordChange_self a z hza' (1 : ℂ)] at h
    simp only [smul_eq_mul, mul_one] at h
    exact h
  intro a b z hz
  exact htrans_inv a b z hz

set_option backward.isDefEq.respectTransparency false in
/-- Joint continuity of the analytic lift of the linearization on the total space (step of analytic_line_linearization_nonempty) -/
private theorem analyticLineLiftContinuous {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
    (L : InvertibleSheaf Y)
    (linearization :
      @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (c : ∀ i j : (analyticLineFrames L).I, Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ)
    (hc :    ∀ i j : (analyticLineFrames L).I, 
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) ) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S));
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom;
    Continuous (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
      (⟨p.1 • p.2.1, ((analyticLineEf f L c p.1 p.2.1) • ContinuousLinearMap.id ℂ ℂ) p.2.2⟩ : TotalSpace ℂ (analyticLineCore f L).Fiber))
    := by
  classical
  letI := algebraicAction
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  haveI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk f)) :=
    complexPoint_continuousSMul (Over.mk f)
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  have hmem : ∀ y : ComplexPoint (Over.mk f),
      y ∈ Point.overOpen ((analyticLineFrames L).X ((analyticLineCore f L).indexAt y)) := by
    intro y
    rw [analyticLineCore, ← topologicalLineBundleOnPoints_baseSet]
    exact (topologicalLineBundleOnPoints (Over.mk f) L.obj (analyticLineFrames L)).mem_baseSet_at y
  have hzpoint_q : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y) = y := fun t y => analyticLineZPointQ f L t y
  have hzpoint_a : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y) = t • y := fun t y => analyticLineZPointA f L t y
  have hzmem : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      analyticLineZPoint f t y ∈ Point.overOpen
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))) := by
    intro t y
    have h1 : (analyticLineQ f) (analyticLineZPoint f t y).underlying ∈ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) := by
      have h : (Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y)).underlying =
          (analyticLineQ f) (analyticLineZPoint f t y).underlying := (Point.underlying_map _ _).symm
      rw [hzpoint_q t y] at h
      rw [← h]
      exact hmem y
    have h2 : (analyticLineA f) (analyticLineZPoint f t y).underlying ∈ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)) := by
      have h : (Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y)).underlying =
          (analyticLineA f) (analyticLineZPoint f t y).underlying := (Point.underlying_map _ _).symm
      rw [hzpoint_a t y] at h
      rw [← h]
      exact hmem (t • y)
    show (analyticLineZPoint f t y).underlying ∈
      (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))
    exact ⟨h1, h2⟩
  have hzmem_gen : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)) (a b : (analyticLineFrames L).I),
      y ∈ Point.overOpen ((analyticLineFrames L).X a) → t • y ∈ Point.overOpen ((analyticLineFrames L).X b) →
      analyticLineZPoint f t y ∈ Point.overOpen ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X a ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X b) := by
    intro t y a b hya htb
    have h1 : (analyticLineQ f) (analyticLineZPoint f t y).underlying ∈ (analyticLineFrames L).X a := by
      have h : (Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y)).underlying =
          (analyticLineQ f) (analyticLineZPoint f t y).underlying := (Point.underlying_map _ _).symm
      rw [hzpoint_q t y] at h
      rw [← h]
      exact hya
    have h2 : (analyticLineA f) (analyticLineZPoint f t y).underlying ∈ (analyticLineFrames L).X b := by
      have h : (Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y)).underlying =
          (analyticLineA f) (analyticLineZPoint f t y).underlying := (Point.underlying_map _ _).symm
      rw [hzpoint_a t y] at h
      rw [← h]
      exact htb
    show (analyticLineZPoint f t y).underlying ∈ (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X a ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X b
    exact ⟨h1, h2⟩
  have hframe_eval : ∀ (i i' j j' : (analyticLineFrames L).I) (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      y ∈ Point.overOpen ((analyticLineFrames L).X i) → y ∈ Point.overOpen ((analyticLineFrames L).X i') →
      t • y ∈ Point.overOpen ((analyticLineFrames L).X j) → t • y ∈ Point.overOpen ((analyticLineFrames L).X j') →
      Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
            Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
          (analyticLineZPoint f t y) =
      Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
            Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
          ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
          (analyticLineZPoint f t y) := fun i i' j j' t y h1 h2 h3 h4 => analyticLineFrameEval f L linearization c hc i i' j j' t y h1 h2 h3 h4
  have htrans_inv : ∀ (a b : (analyticLineFrames L).I) (z : ComplexPoint (Over.mk f)),
      z ∈ Point.overOpen ((analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b) →
      Point.evaluate ((analyticLineFrames L).X b ⊓ (analyticLineFrames L).X a)
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) b a :
            Γ((Over.mk f).left, (analyticLineFrames L).X b ⊓ (analyticLineFrames L).X a))) z *
        Point.evaluate ((analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b)
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) a b :
            Γ((Over.mk f).left, (analyticLineFrames L).X a ⊓ (analyticLineFrames L).X b))) z = 1 := fun a b z hz => analyticLineTransInv f L a b z hz
  have heval_ne : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo)), IsUnit s →
      ∀ (z : ComplexPoint (Over.mk pZ)), z ∈ Point.overOpen Uo →
        Point.evaluate Uo s z ≠ 0 := fun {Z} pZ Uo s hs z hz => analyticLineEvalNe pZ Uo s hs z hz
  · show Continuous (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
      (⟨p.1 • p.2.1, (analyticLineEf f L c p.1 p.2.1 • ContinuousLinearMap.id ℂ ℂ) p.2.2⟩ :
        TotalSpace ℂ (analyticLineCore f L).Fiber))
    rw [continuous_iff_continuousAt]
    intro p0
    obtain ⟨t0, y0, v0⟩ := p0
    set i := (analyticLineCore f L).indexAt y0 with hidef
    set j := (analyticLineCore f L).indexAt (t0 • y0) with hjdef
    have hcont_proj : ContinuousAt
        (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber => p.1 • p.2.1) (t0, ⟨y0, v0⟩) :=
      (continuous_smul.comp (continuous_fst.prodMk
        ((analyticLineCore f L).continuous_proj.comp continuous_snd))).continuousAt
    apply ((analyticLineCore f L).localTriv j).continuousAt_of_comp_left
    · exact hcont_proj
    · show t0 • y0 ∈ ((analyticLineCore f L).localTriv j).baseSet
      rw [← VectorBundleCore.baseSet_at]
      exact (analyticLineCore f L).mem_baseSet_at _
    · have hNopen : IsOpen {p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber |
          p.2.1 ∈ Point.overOpen ((analyticLineFrames L).X i) ∧
            p.1 • p.2.1 ∈ Point.overOpen ((analyticLineFrames L).X j)} := by
        rw [Set.setOf_and]
        apply IsOpen.inter
        · exact (Point.isOpen_overOpen _).preimage
            ((analyticLineCore f L).continuous_proj.comp continuous_snd)
        · exact (Point.isOpen_overOpen _).preimage
            (continuous_smul.comp (continuous_fst.prodMk
              ((analyticLineCore f L).continuous_proj.comp continuous_snd)))
      have hp0N : ((t0, ⟨y0, v0⟩) : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber) ∈
          {p | p.2.1 ∈ Point.overOpen ((analyticLineFrames L).X i) ∧
            p.1 • p.2.1 ∈ Point.overOpen ((analyticLineFrames L).X j)} :=
        ⟨hmem y0, hmem (t0 • y0)⟩
      have hcont_eval : ContinuousOn (fun q : ℂˣ × ComplexPoint (Over.mk f) =>
          Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
            (analyticLineZPoint f q.1 q.2))
          {q | q.2 ∈ Point.overOpen ((analyticLineFrames L).X i) ∧
            q.1 • q.2 ∈ Point.overOpen ((analyticLineFrames L).X j)} := by
        have hev : ContinuousOn (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))))
            (Point.overOpen ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)) := by
          rw [continuousOn_iff']
          intro V hV
          refine ⟨Point.overOpen ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ∩
            Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) ⁻¹' V,
            Point.isOpen_overOpen_inter_preimage _ _ V hV, ?_⟩
          ext z
          simp only [Set.mem_inter_iff, Set.mem_preimage]
          tauto
        have hzmap_cont : Continuous (fun q : ℂˣ × ComplexPoint (Over.mk f) =>
            analyticLineZPoint f q.1 q.2) := by
          have hpair : Continuous (fun p : ComplexPoint T × ComplexPoint (Over.mk f) =>
              CartesianMonoidalCategory.lift p.1 p.2) :=
            (analyticProductCompatibility T (Over.mk f)).symm.continuous
          have hcoord : Continuous (fun q : ℂˣ × ComplexPoint (Over.mk f) =>
              (⟨ClosedPointAction.pointsEquiv.symm q.1, q.2⟩ : ComplexPoint T × ComplexPoint (Over.mk f))) :=
            (continuous_rankOneTorusPoint.comp continuous_fst).prodMk continuous_snd
          have hfun : (fun q : ℂˣ × ComplexPoint (Over.mk f) => analyticLineZPoint f q.1 q.2) =
              (fun p : ComplexPoint T × ComplexPoint (Over.mk f) =>
                CartesianMonoidalCategory.lift p.1 p.2) ∘
              (fun q : ℂˣ × ComplexPoint (Over.mk f) =>
                ((ClosedPointAction.pointsEquiv.symm q.1 : ComplexPoint T), q.2)) := by
            funext q
            simp only [analyticLineZPoint, htPoint, Function.comp_apply]
          rw [hfun]
          exact hpair.comp hcoord
        have hMaps : Set.MapsTo (fun q : ℂˣ × ComplexPoint (Over.mk f) => analyticLineZPoint f q.1 q.2)
            {q | q.2 ∈ Point.overOpen ((analyticLineFrames L).X i) ∧
              q.1 • q.2 ∈ Point.overOpen ((analyticLineFrames L).X j)}
            (Point.overOpen ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)) :=
          fun q hq => hzmem_gen q.1 q.2 i j hq.1 hq.2
        exact hev.comp hzmap_cont.continuousOn hMaps
      have hev_at : ContinuousAt (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
          Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
            (analyticLineZPoint f p.1 p.2.1)) (t0, ⟨y0, v0⟩) := by
        have hφ : Continuous (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
            (p.1, p.2.1)) :=
          continuous_fst.prodMk ((analyticLineCore f L).continuous_proj.comp continuous_snd)
        have hMaps : Set.MapsTo (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
            (p.1, p.2.1))
            {p | p.2.1 ∈ Point.overOpen ((analyticLineFrames L).X i) ∧
              p.1 • p.2.1 ∈ Point.overOpen ((analyticLineFrames L).X j)}
            {q | q.2 ∈ Point.overOpen ((analyticLineFrames L).X i) ∧
              q.1 • q.2 ∈ Point.overOpen ((analyticLineFrames L).X j)} :=
          fun p hp => hp
        exact (hcont_eval.comp hφ.continuousOn hMaps).continuousAt
          (hNopen.mem_nhds hp0N)
      have hw_at : ContinuousAt (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
          (((analyticLineCore f L).localTriv i) p.2).2) (t0, ⟨y0, v0⟩) := by
        apply ContinuousAt.snd
        apply ContinuousAt.comp _ continuousAt_snd
        exact ((analyticLineCore f L).localTriv i).continuousOn.continuousAt
          (((analyticLineCore f L).localTriv i).open_source.mem_nhds (by
            rw [VectorBundleCore.mem_localTriv_source, analyticLineCore,
              topologicalLineBundleOnPoints_baseSet]
            exact hmem y0))
      have hchart : ∀ᶠ p in 𝓝 ((t0, ⟨y0, v0⟩) : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber),
          (((analyticLineCore f L).localTriv j) (⟨p.1 • p.2.1,
              (analyticLineEf f L c p.1 p.2.1 • ContinuousLinearMap.id ℂ ℂ) p.2.2⟩ :
            TotalSpace ℂ (analyticLineCore f L).Fiber)).2 =
            (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
              (analyticLineZPoint f p.1 p.2.1))⁻¹ * (((analyticLineCore f L).localTriv i) p.2).2 := by
        refine Filter.eventually_of_mem (hNopen.mem_nhds hp0N) ?_
        intro p hp
        obtain ⟨t, y, v⟩ := p
        set i' := (analyticLineCore f L).indexAt y with hi'def
        set j' := (analyticLineCore f L).indexAt (t • y) with hj'def
        have hyi' : y ∈ Point.overOpen ((analyticLineFrames L).X i') := hmem y
        have htj' : t • y ∈ Point.overOpen ((analyticLineFrames L).X j') := hmem (t • y)
        have hframe_eq := hframe_eval i i' j j' t y hp.1 hyi' hp.2 htj'
        have htr_i : Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i)
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i :
                Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y *
            Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y = 1 :=
          htrans_inv i i' y (And.intro hp.1 hyi')
        have htr_j : Point.evaluate ((analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j)
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j' j :
                Γ((Over.mk f).left, (analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j))) (t • y) *
            Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) = 1 :=
          htrans_inv j j' (t • y) (And.intro hp.2 htj')
        have hCij : Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
              (analyticLineZPoint f t y) ≠ 0 :=
          heval_ne _ _ _ (Units.isUnit _) _ (hzmem_gen t y i j hp.1 hp.2)
        have hCi'j' : Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
              ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
              (analyticLineZPoint f t y) ≠ 0 :=
          heval_ne _ _ _ (Units.isUnit _) _ (hzmem_gen t y i' j' hyi' htj')
        have h1 : Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
            Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
            (Point.evaluate ((analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j)
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j' j :
                Γ((Over.mk f).left, (analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j))) (t • y) *
              Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
                ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
                (analyticLineZPoint f t y)) =
          Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
            Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
            (Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i)
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i :
                Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y *
              Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
                ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
                (analyticLineZPoint f t y)) := by
          calc Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
              Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
              (Point.evaluate ((analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j)
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j' j :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j))) (t • y) *
                Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
                  ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
                  (analyticLineZPoint f t y))
            = (Point.evaluate ((analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j)
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j' j :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j))) (t • y) *
                Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                  ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                    Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y)) *
                (Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                  ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                    Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
                  Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
                    ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
                    (analyticLineZPoint f t y)) := by ring
          _ = Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
                Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
                  ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
                  (analyticLineZPoint f t y) := by rw [htr_j, one_mul]
          _ = Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
                Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
                  ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
                  (analyticLineZPoint f t y) := hframe_eq
          _ = Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
              Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
              (Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i)
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i :
                  Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y *
                Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
                  ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
                  (analyticLineZPoint f t y)) := by
              have hrw : Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                    ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                      Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
                  Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                    ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                      Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
                  (Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i)
                    ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i :
                      Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y *
                    Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
                      ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
                      (analyticLineZPoint f t y)) =
                  Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                    ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                      Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) *
                    Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
                      ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
                      (analyticLineZPoint f t y) *
                    (Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                      ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                        Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y *
                      Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i)
                        ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i :
                          Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y) := by ring
              rw [hrw, mul_comm (Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i') ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' : Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y) (Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i) ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i : Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y), htr_i, mul_one]
        have hC : Point.evaluate ((analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j)
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j' j :
                Γ((Over.mk f).left, (analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j))) (t • y) *
            Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
              (analyticLineZPoint f t y) =
          Point.evaluate ((analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i)
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i' i :
                Γ((Over.mk f).left, (analyticLineFrames L).X i' ⊓ (analyticLineFrames L).X i))) y *
            Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
              ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
              (analyticLineZPoint f t y) :=
          mul_left_cancel₀ (mul_ne_zero
            (heval_ne f ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j') _ (Units.isUnit _) (t • y) (And.intro hp.2 htj'))
            (heval_ne f ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i') _ (Units.isUnit _) y (And.intro hp.1 hyi'))) h1
        calc (((analyticLineCore f L).localTriv j) (⟨t • y, (analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v⟩ :
              TotalSpace ℂ (analyticLineCore f L).Fiber)).2
            = Point.evaluate ((analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j)
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j' j :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j' ⊓ (analyticLineFrames L).X j))) (t • y) * (analyticLineEf f L c t y * (show ℂ from v)) := by
              simp only [VectorBundleCore.localTriv_apply]
              rw [topologicalLineBundleOnPoints_coordChange_apply]
              first
                | rfl
                | (rw [← hj'def]; simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul])
          _ = (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
                ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
                (analyticLineZPoint f t y))⁻¹ * (((analyticLineCore f L).localTriv i) ⟨y, v⟩).2 := by
              simp only [VectorBundleCore.localTriv_apply]
              rw [topologicalLineBundleOnPoints_coordChange_apply]
              simp only [smul_eq_mul, ContinuousLinearMap.smul_apply,
                ContinuousLinearMap.id_apply, smul_eq_mul, analyticLineEf]
              have hC2 := hC
              have hCi'j'2 := hCi'j'
              rw [hi'def, hj'def] at hC2 hCi'j'2
              field_simp [hCij, hCi'j'2]
              linear_combination (show ℂ from v) * hC2
      have hcont2 : ContinuousAt (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
          (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
            (analyticLineZPoint f p.1 p.2.1))⁻¹ * (((analyticLineCore f L).localTriv i) p.2).2)
          (t0, ⟨y0, v0⟩) :=
        (hev_at.inv₀ (heval_ne _ _ _ (Units.isUnit _) _ (hzmem t0 y0))).mul hw_at
      have hcont2' : ContinuousAt (fun p : ℂˣ × TotalSpace ℂ (analyticLineCore f L).Fiber =>
          (((analyticLineCore f L).localTriv j) (⟨p.1 • p.2.1,
            (analyticLineEf f L c p.1 p.2.1 • ContinuousLinearMap.id ℂ ℂ) p.2.2⟩ :
            TotalSpace ℂ (analyticLineCore f L).Fiber)).2) (t0, ⟨y0, v0⟩) :=
        (continuousAt_congr hchart).mpr hcont2
      exact hcont_proj.prodMk hcont2'

set_option backward.isDefEq.respectTransparency false in
/-- Every coherent linearization of an invertible sheaf on a scheme over `Spec ℂ` with a
rank-one split torus action has a continuous analytic realization on complex points. -/
@[blueprint "analytic_line_linearization_nonempty"]
theorem analyticLineLinearization_nonempty
    {Y : Scheme} (f : Y ⟶ S) (algebraicAction : ModObj T (Over.mk f))
    (L : InvertibleSheaf Y)
    (linearization :
      @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj) :
    Nonempty (AnalyticLineLinearization f algebraicAction L linearization) := by
  classical
  letI := algebraicAction
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  haveI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk f)) :=
    complexPoint_continuousSMul (Over.mk f)
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  have hmem : ∀ y : ComplexPoint (Over.mk f),
      y ∈ Point.overOpen ((analyticLineFrames L).X ((analyticLineCore f L).indexAt y)) := by
    intro y
    rw [analyticLineCore, ← topologicalLineBundleOnPoints_baseSet]
    exact (topologicalLineBundleOnPoints (Over.mk f) L.obj (analyticLineFrames L)).mem_baseSet_at y
  have hzpoint_q : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y) = y := by
    intro t y
    simp only [analyticLineZPoint]
    show CartesianMonoidalCategory.lift (analyticLineTPoint t) y ≫ snd T (Over.mk f) = y
    simp
  have hzpoint_a : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y) = t • y := by
    intro t y
    simp only [analyticLineZPoint]
    show CartesianMonoidalCategory.lift (analyticLineTPoint t) y ≫
        ModObj.smul (M := T) (X := (Over.mk f)) = t • y
    rw [htPoint t, ← CategoryTheory.Hom.smul_def]
    rfl
  have hzmem : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      analyticLineZPoint f t y ∈ Point.overOpen
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))) := by
    intro t y
    have h1 : (analyticLineQ f) (analyticLineZPoint f t y).underlying ∈ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) := by
      have h : (Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y)).underlying =
          (analyticLineQ f) (analyticLineZPoint f t y).underlying := (Point.underlying_map _ _).symm
      rw [hzpoint_q t y] at h
      rw [← h]
      exact hmem y
    have h2 : (analyticLineA f) (analyticLineZPoint f t y).underlying ∈ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)) := by
      have h : (Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y)).underlying =
          (analyticLineA f) (analyticLineZPoint f t y).underlying := (Point.underlying_map _ _).symm
      rw [hzpoint_a t y] at h
      rw [← h]
      exact hmem (t • y)
    show (analyticLineZPoint f t y).underlying ∈
      (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))
    exact ⟨h1, h2⟩
  have hua : (analyticLineUnitMor f) ≫ (analyticLineA f) = 𝟙 Y := by
    simp only [analyticLineUnitMor, analyticLineUOver, analyticLineA,
      ← CategoryTheory.Over.comp_left, CategoryTheory.Category.assoc]
    show Over.Hom.left ((λ_ (Over.mk f)).inv ≫ ((η[T] ▷ (Over.mk f)) ≫ ModObj.smul (M := T) (X := (Over.mk f)))) = Over.Hom.left (𝟙 (Over.mk f))
    apply congrArg Over.Hom.left
    simp only [CategoryTheory.Category.assoc, ModObj.one_smul_self, CategoryTheory.Iso.inv_hom_id]
  have huq : (analyticLineUnitMor f) ≫ (analyticLineQ f) = 𝟙 Y := by
    simp only [analyticLineUnitMor, analyticLineUOver, analyticLineQ,
      ← CategoryTheory.Over.comp_left, CategoryTheory.Category.assoc]
    show Over.Hom.left ((λ_ (Over.mk f)).inv ≫ ((η[T] ▷ (Over.mk f)) ≫ snd T (Over.mk f))) = Over.Hom.left (𝟙 (Over.mk f))
    apply congrArg Over.Hom.left
    simp only [CategoryTheory.Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  have hcExists : ∀ i j : (analyticLineFrames L).I, ∃ u : Γ((T ⊗ (Over.mk f)).left,
        (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ,
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        (u : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := fun i j => analyticLineUnitExists f L linearization i j
  choose c hc using hcExists
  have heval_unit1 : ∀ (y : ComplexPoint (Over.mk f))
      (hle : (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ≤ (analyticLineUnitMor f) ⁻¹ᵁ
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))),
      Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))
        ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt y) :
          Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y)))) (analyticLineZPoint f 1 y) = 1 := fun y hle => analyticLineEvalUnit f L linearization c hc y hle
  have heval_cocycle : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (s • t • y)))
        ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (s • t • y)) :
          Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (s • t • y))))) (analyticLineZPoint f (s * t) y) =
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (s • t • y)))
          ((c ((analyticLineCore f L).indexAt (t • y)) ((analyticLineCore f L).indexAt (s • t • y)) :
            Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (s • t • y))))) (analyticLineZPoint f s (t • y)) *
          Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
              Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y) := fun s t y => analyticLineCocycleEval f L linearization c hc s t y
  have heval_ne : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo)), IsUnit s →
      ∀ (z : ComplexPoint (Over.mk pZ)), z ∈ Point.overOpen Uo →
        Point.evaluate Uo s z ≠ 0 := fun {Z} pZ Uo s hs z hz => analyticLineEvalNe pZ Uo s hs z hz
  have heval_appLE : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo))
      (z : ComplexPoint (Over.mk pZ)) (hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Uo),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appLE Uo ⊤ hz s) =
        Point.evaluate Uo s z := fun {Z} pZ Uo s z hz => analyticLineEvalAppLE pZ Uo s z hz
  refine ⟨⟨fun t y => analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ, ?_, ?_, ?_, ?_⟩⟩
  · refine fun y v => ?_
    have h1 : (1 : ℂˣ) • y = y := one_smul _ _
    have hle1 : (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ≤ (analyticLineUnitMor f) ⁻¹ᵁ
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y)) := by
      rintro x hx
      have hq1 : (analyticLineQ f) ((analyticLineUnitMor f) x) = x := by
        have h : ((analyticLineUnitMor f) ≫ (analyticLineQ f)) x = x := by rw [huq]; rfl
        exact h
      have ha1 : (analyticLineA f) ((analyticLineUnitMor f) x) = x := by
        have h : ((analyticLineUnitMor f) ≫ (analyticLineA f)) x = x := by rw [hua]; rfl
        exact h
      show (analyticLineQ f) ((analyticLineUnitMor f) x) ∈ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ∧
          (analyticLineA f) ((analyticLineUnitMor f) x) ∈ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y)
      rw [hq1, ha1]
      exact ⟨hx, hx⟩
    have hEv : analyticLineEf f L c 1 y = 1 := by
      simp only [analyticLineEf]
      rw [show (analyticLineCore f L).indexAt ((1 : ℂˣ) • y) = (analyticLineCore f L).indexAt y from by rw [h1],
        heval_unit1 y hle1, inv_one]
    show (⟨(1 : ℂˣ) • y, (analyticLineEf f L c 1 y • ContinuousLinearMap.id ℂ ℂ) v⟩ :
        TotalSpace ℂ (analyticLineCore f L).Fiber) = ⟨y, v⟩
    rw [h1]
    congr 1
    show ((analyticLineEf f L c 1 y • ContinuousLinearMap.id ℂ ℂ) v : ℂ) = (v : ℂ)
    simp [hEv]
  · refine fun s t y v => ?_
    show (⟨(s * t) • y, (analyticLineEf f L c (s * t) y • ContinuousLinearMap.id ℂ ℂ) v⟩ :
        TotalSpace ℂ (analyticLineCore f L).Fiber) =
      ⟨s • t • y, (analyticLineEf f L c s (t • y) • ContinuousLinearMap.id ℂ ℂ)
        ((analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v)⟩
    rw [mul_smul]
    congr 1
    show ((analyticLineEf f L c (s * t) y • ContinuousLinearMap.id ℂ ℂ) v : ℂ) =
      (((analyticLineEf f L c s (t • y) • ContinuousLinearMap.id ℂ ℂ)
        ((analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v)) : ℂ)
    have hEv : analyticLineEf f L c (s * t) y = analyticLineEf f L c s (t • y) * analyticLineEf f L c t y := by
      simp only [analyticLineEf]
      rw [show (analyticLineCore f L).indexAt ((s * t) • y) = (analyticLineCore f L).indexAt (s • t • y) from by
          rw [mul_smul], heval_cocycle s t y, mul_inv_rev, mul_comm]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hEv]
    ring
  · exact analyticLineLiftContinuous f L linearization c hc
  · refine fun t y v => ?_
    have hzU : (analyticLineZPoint f t y).underlying ∈
        (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)) :=
      hzmem t y
    have hzproof : (⊤ : (S).Opens) ≤ (analyticLineZPoint f t y).left ⁻¹ᵁ
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))) := by
      intro x _
      have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst hx
      exact hzU
    refine ⟨hzproof, ?_⟩
    show ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          (((analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v : ℂ))) •
        (analyticLineZPoint f t y).left.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
          ⊤ hzproof
          (linearization.pullbackIso.hom.app
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
              inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj
                ((analyticLineFrames L).iso ((analyticLineCore f L).indexAt (t • y)))))) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (show ℂ from v)) •
        (analyticLineZPoint f t y).left.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
          ⊤ hzproof
          ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X ((analyticLineCore f L).indexAt y))
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj
              ((analyticLineFrames L).iso ((analyticLineCore f L).indexAt y))))
    have happLE : (analyticLineZPoint f t y).left.appLE
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
          ⊤ hzproof
          ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
            Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
              Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y)) := by
      rw [← heval_appLE _ _ _ _ hzproof]
      simp
    have himgz : (analyticLineZPoint f t y).left.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
          ⊤ hzproof
          (linearization.pullbackIso.hom.app
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
              inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj
                ((analyticLineFrames L).iso ((analyticLineCore f L).indexAt (t • y)))))) =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
            (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
              ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
                Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                  (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y))) •
          (analyticLineZPoint f t y).left.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            ⊤ hzproof
            ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X ((analyticLineCore f L).indexAt y))
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
              inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj
                ((analyticLineFrames L).iso ((analyticLineCore f L).indexAt y)))) := by
      rw [hc _ _, map_smulₛₗ, happLE]
    rw [himgz, smul_smul]
    congr 1
    have hEvne : Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
        ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
          Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y) ≠ 0 :=
      heval_ne _ _ _ (Units.isUnit _) _ (hzmem t y)
    have hliftv : (((analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v : ℂ)) =
        (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
          ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
            Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y))⁻¹ * (show ℂ from v) := by
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, analyticLineEf]
    calc (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          (((analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v : ℂ)) *
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          (Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
            ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
              Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y))
        = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
            ((((analyticLineEf f L c t y • ContinuousLinearMap.id ℂ ℂ) v : ℂ)) *
              Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                  (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
                ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
                  Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
                    (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y)) := by
          rw [map_mul]
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (show ℂ from v) := by
          congr 1
          rw [hliftv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hEvne, one_mul]


end HodgeAtoms
