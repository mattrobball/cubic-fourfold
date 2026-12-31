module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part4
import HodgeAtoms.Nodes.«def».analytic_line_linearization.frame_change
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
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
/-- The cocycle law of the linearization evaluated at complex points (step of analytic_line_linearization_nonempty) -/
theorem analyticLineCocycleEval {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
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
         ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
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
                  (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y) 
    := by
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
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
  have hzpoint_m : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (analyticLineMOver f) (analyticLineWPoint f s t y) = analyticLineZPoint f (s * t) y := fun s t y => analyticLineZPointM f s t y
  have hzpoint_b : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (analyticLineBOver f) (analyticLineWPoint f s t y) = analyticLineZPoint f s (t • y) := fun s t y => analyticLineZPointB f s t y
  have hzpoint_r : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (analyticLineROver f) (analyticLineWPoint f s t y) = analyticLineZPoint f t y := fun s t y => analyticLineZPointR f s t y
  have hcocycle : ∀ (i j k : (analyticLineFrames L).I) {W : ((T ⊗ T) ⊗ (Over.mk f)).left.Opens}
      (hWm : W ≤ (analyticLineM f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))
      (hWb : W ≤ (analyticLineB f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))
      (hWr : W ≤ (analyticLineR f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
      (analyticLineM f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) W hWm
          ((c i k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))) =
        (analyticLineB f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) W hWb
            ((c j k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))) *
          (analyticLineR f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hWr
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) := fun i j k {W} hWm hWb hWr => analyticLineCocycle f L linearization c hc i j k hWm hWb hWr
  have heval_mul : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (a b : Γ(Z, Uo))
      (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
      Point.evaluate Uo (a * b) z = Point.evaluate Uo a z * Point.evaluate Uo b z := fun {Z} pZ Uo a b z hz => analyticLineEvalMul pZ Uo a b z hz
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
                (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y) := by
    intro s t y
    set i := (analyticLineCore f L).indexAt y with hidef
    set j := (analyticLineCore f L).indexAt (t • y) with hjdef
    set k := (analyticLineCore f L).indexAt (s • t • y) with hkdef
    set W : ((T ⊗ T) ⊗ (Over.mk f)).left.Opens :=
      (analyticLineM f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) ⊓
        (analyticLineB f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) ⊓
        (analyticLineR f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) with hWdef
    have hWm : W ≤ (analyticLineM f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) :=
      inf_le_left.trans inf_le_left
    have hWb : W ≤ (analyticLineB f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) :=
      inf_le_left.trans inf_le_right
    have hWr : W ≤ (analyticLineR f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) :=
      inf_le_right
    have hwW : analyticLineWPoint f s t y ∈ Point.overOpen W := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show analyticLineWPoint f s t y ∈ Point.overOpen ((analyticLineMOver f).left ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))
        rw [← Point.mem_overOpen_map_iff, hzpoint_m]
        have h := hzmem (s * t) y
        rwa [mul_smul] at h
      · show analyticLineWPoint f s t y ∈ Point.overOpen ((analyticLineBOver f).left ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))
        rw [← Point.mem_overOpen_map_iff, hzpoint_b]
        exact hzmem s (t • y)
      · show analyticLineWPoint f s t y ∈ Point.overOpen ((analyticLineROver f).left ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))
        rw [← Point.mem_overOpen_map_iff, hzpoint_r]
        exact hzmem t y
    have heq_m : Point.evaluate W
          ((analyticLineM f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) W hWm
            ((c i k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))))
          (analyticLineWPoint f s t y) =
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k)
          ((c i k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k)))
          (analyticLineZPoint f (s * t) y) := by
      rw [← hzpoint_m s t y, Point.evaluate_map]
      exact (Point.evaluate_res hWm _ _ hwW).symm
    have heq_b : Point.evaluate W
          ((analyticLineB f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k) W hWb
            ((c j k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k))))
          (analyticLineWPoint f s t y) =
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k)
          ((c j k : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X j ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k)))
          (analyticLineZPoint f s (t • y)) := by
      rw [← hzpoint_b s t y, Point.evaluate_map]
      exact (Point.evaluate_res hWb _ _ hwW).symm
    have heq_r : Point.evaluate W
          ((analyticLineR f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hWr
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))))
          (analyticLineWPoint f s t y) =
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
          (analyticLineZPoint f t y) := by
      rw [← hzpoint_r s t y, Point.evaluate_map]
      exact (Point.evaluate_res hWr _ _ hwW).symm
    have h2 := congrArg (fun φ => Point.evaluate W φ (analyticLineWPoint f s t y))
      (hcocycle i j k hWm hWb hWr)
    rw [heval_mul _ _ _ _ _ hwW, heq_m, heq_b, heq_r] at h2
    exact h2
  intro s t y
  exact heval_cocycle s t y

/-- The frame-change scalar identity for the linearization (step of analytic_line_linearization_nonempty) -/
theorem analyticLineFrameSmul {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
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
    ∀ (i i' j j' : (analyticLineFrames L).I) (hU'a : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')) (hU'q : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤ (analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')),
      ((analyticLineA f).appLE ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j') (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'a ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' : Γ((Over.mk f).left, ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))))) • ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j') (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) ((inf_le_right.trans inf_le_right) : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j')) (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j'))) = (analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) ((inf_le_left.trans inf_le_right) : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j)) (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))
    := by
  intro i i' j j' hU'a hU'q
  set U' := ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') with hU'def
  have hspec := congrArg ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j') U' hU'a) (topologicalLineBundleOnPointsTransitionUnit_spec (Over.mk f) L.obj (analyticLineFrames L) j j')
  rw [Scheme.Hom.pullbackSectionsLE_map] at hspec
  rw [map_smulₛₗ] at hspec
  rw [Scheme.Hom.pullbackSectionsLE_map] at hspec
  exact hspec.symm

set_option maxRecDepth 8192 in
/-- The unit comparing the linearization in two pairs of frames (step of analytic_line_linearization_nonempty) -/
theorem analyticLineFrameLaw {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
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
     ∀ (i i' j j' : (analyticLineFrames L).I)
        (hU'a : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤
          (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))
        (hU'q : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤
          (analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')),
        (analyticLineA f).appLE ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
            (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'a
            ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
              Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) *
          (((T ⊗ (Over.mk f)).left.presheaf.map (homOfLE inf_le_right).op)
            ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))) =
        (((T ⊗ (Over.mk f)).left.presheaf.map (homOfLE inf_le_left).op)
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))) *
          (analyticLineQ f).appLE ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
            (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'q
            ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
              Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) 
    := by
  intro i i' j j' hU'a hU'q
  exact pullbackComparison_frame_change (analyticLineA f) (analyticLineQ f) L.obj
    linearization.pullbackIso.hom (analyticLineFrames L).X
    (fun i => Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))
    (fun i j => (topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i j :
      Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X j)))
    (fun i j => topologicalLineBundleOnPointsTransitionUnit_spec (Over.mk f) L.obj (analyticLineFrames L) i j)
    (fun i {_} hW _ _ h => analyticLineCancel L _ ((analyticLineFrames L).iso i) hW h)
    (fun i j => (c i j : Γ((T ⊗ (Over.mk f)).left,
      (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
    hc i i' j j' hU'a hU'q

/-- The frame-change identity for the linearization units evaluated at a complex point (step of analytic_line_linearization_nonempty) -/
theorem analyticLineFrameEval {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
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
         ∀ (i i' j j' : (analyticLineFrames L).I) (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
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
            (analyticLineZPoint f t y) 
    := by
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  have hzpoint_q : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y) = y := fun t y => analyticLineZPointQ f L t y
  have hzpoint_a : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y) = t • y := fun t y => analyticLineZPointA f L t y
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
  have hframe : ∀ (i i' j j' : (analyticLineFrames L).I)
      (hU'a : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤
        (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))
      (hU'q : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤
        (analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')),
      (analyticLineA f).appLE ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
          (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'a
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
            Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) *
        (((T ⊗ (Over.mk f)).left.presheaf.map (homOfLE inf_le_right).op)
          ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))) =
      (((T ⊗ (Over.mk f)).left.presheaf.map (homOfLE inf_le_left).op)
          ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))) *
        (analyticLineQ f).appLE ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
          (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'q
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
            Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) := fun i i' j j' hU'a hU'q => analyticLineFrameLaw f L linearization c hc i i' j j' hU'a hU'q
  have heval_mul : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (a b : Γ(Z, Uo))
      (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
      Point.evaluate Uo (a * b) z = Point.evaluate Uo a z * Point.evaluate Uo b z := fun {Z} pZ Uo a b z hz => analyticLineEvalMul pZ Uo a b z hz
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
          (analyticLineZPoint f t y) := by
    intro i i' j j' t y hyi hyi' htj htj'
    have hU'a : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤
        (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j') := by
      rintro x ⟨⟨-, hj⟩, -, hj'⟩
      exact ⟨hj, hj'⟩
    have hU'q : ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j') ≤
        (analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i') := by
      rintro x ⟨⟨hi, -⟩, hi', -⟩
      exact ⟨hi, hi'⟩
    have hzU' : analyticLineZPoint f t y ∈ Point.overOpen
        (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) :=
      ⟨hzmem_gen t y i j hyi htj, hzmem_gen t y i' j' hyi' htj'⟩
    have e1 : Point.evaluate
          (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j'))
          ((analyticLineA f).appLE ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
            (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'a
            ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
              Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')))) (analyticLineZPoint f t y) =
        Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
            Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) := by
      calc Point.evaluate _
              ((analyticLineA f).appLE ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j') _ hU'a
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')))) (analyticLineZPoint f t y)
          = Point.evaluate ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))
              ((analyticLineA f).app ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')))) (analyticLineZPoint f t y) :=
            (Point.evaluate_res hU'a _ _ hzU').symm
        _ = Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')))
              (Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y)) :=
            (Point.evaluate_map _ _ _ _).symm
        _ = Point.evaluate ((analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) j j' :
                Γ((Over.mk f).left, (analyticLineFrames L).X j ⊓ (analyticLineFrames L).X j'))) (t • y) := by
            rw [hzpoint_a]
    have e2 : Point.evaluate
          (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j'))
          ((analyticLineQ f).appLE ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
            (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) hU'q
            ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
              Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')))) (analyticLineZPoint f t y) =
        Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
          ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
            Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y := by
      calc Point.evaluate _
              ((analyticLineQ f).appLE ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i') _ hU'q
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')))) (analyticLineZPoint f t y)
          = Point.evaluate ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))
              ((analyticLineQ f).app ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
                ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                  Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')))) (analyticLineZPoint f t y) :=
            (Point.evaluate_res hU'q _ _ hzU').symm
        _ = Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')))
              (Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y)) :=
            (Point.evaluate_map _ _ _ _).symm
        _ = Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i')
              ((topologicalLineBundleOnPointsTransitionUnit (Over.mk f) L.obj (analyticLineFrames L) i i' :
                Γ((Over.mk f).left, (analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i'))) y := by
            rw [hzpoint_q]
    have e3 : Point.evaluate
          (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j'))
          (((T ⊗ (Over.mk f)).left.presheaf.map (homOfLE inf_le_left).op)
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))))
          (analyticLineZPoint f t y) =
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))
          (analyticLineZPoint f t y) :=
      (Point.evaluate_res inf_le_left _ _ hzU').symm
    have e4 : Point.evaluate
          (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j'))
          (((T ⊗ (Over.mk f)).left.presheaf.map (homOfLE inf_le_right).op)
            ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j'))))
          (analyticLineZPoint f t y) =
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')
          ((c i' j' : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')))
          (analyticLineZPoint f t y) :=
      (Point.evaluate_res inf_le_right _ _ hzU').symm
    have h2 := congrArg (fun φ => Point.evaluate
      (((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) ⊓
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i' ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j')) φ (analyticLineZPoint f t y))
      (hframe i i' j j' hU'a hU'q)
    rw [heval_mul _ _ _ _ _ hzU', heval_mul _ _ _ _ _ hzU', e1, e2, e3, e4] at h2
    rw [mul_comm (Point.evaluate ((analyticLineFrames L).X i ⊓ (analyticLineFrames L).X i') _ y)]
    exact h2.symm
  intro i i' j j' t y hyi hyi' htj htj'
  exact hframe_eval i i' j j' t y hyi hyi' htj htj'


end HodgeAtoms
