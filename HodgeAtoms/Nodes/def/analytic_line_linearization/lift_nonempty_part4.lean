module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty_part3b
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
/-- Evaluation of a unit section at a complex point in its open is nonzero (step of analytic_line_linearization_nonempty) -/
theorem analyticLineEvalNe :
     ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo)), IsUnit s →
        ∀ (z : ComplexPoint (Over.mk pZ)), z ∈ Point.overOpen Uo →
          Point.evaluate Uo s z ≠ 0 
    := by
  have heval_ne : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo)), IsUnit s →
      ∀ (z : ComplexPoint (Over.mk pZ)), z ∈ Point.overOpen Uo →
        Point.evaluate Uo s z ≠ 0 := by
    intro Z pZ Uo s hs z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, dite_eq_left hz']
    exact IsUnit.ne_zero (IsUnit.map (ConcreteCategory.hom z.stalkHom)
      (IsUnit.map (ConcreteCategory.hom (Z.presheaf.germ Uo z.underlying hz')) hs))
  intro Z pZ Uo s hs z hz
  exact heval_ne pZ Uo s hs z hz

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the section one at a complex point in its open is one (step of analytic_line_linearization_nonempty) -/
theorem analyticLineEvalOne :
     ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens)
        (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
        Point.evaluate Uo (1 : Γ(Z, Uo)) z = 1 
    := by
  have heval_one : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens)
      (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
      Point.evaluate Uo (1 : Γ(Z, Uo)) z = 1 := by
    intro Z pZ Uo z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, dite_eq_left hz']
    have hg : ((Over.mk pZ).left.presheaf.germ Uo z.underlying hz') 1 = 1 := map_one _
    rw [hg]
    exact map_one _
  intro Z pZ Uo z hz
  exact heval_one pZ Uo z hz

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a product of sections at a complex point is the product of the evaluations (step of analytic_line_linearization_nonempty) -/
theorem analyticLineEvalMul :
     ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (a b : Γ(Z, Uo))
        (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
        Point.evaluate Uo (a * b) z = Point.evaluate Uo a z * Point.evaluate Uo b z 
    := by
  have heval_mul : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (a b : Γ(Z, Uo))
      (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
      Point.evaluate Uo (a * b) z = Point.evaluate Uo a z * Point.evaluate Uo b z := by
    intro Z pZ Uo a b z hz
    have hz' : z.underlying ∈ Uo := hz
    rw [Point.evaluate, Point.evaluate, Point.evaluate, dite_eq_left hz',
      dite_eq_left hz', dite_eq_left hz']
    have hg : ((Over.mk pZ).left.presheaf.germ Uo z.underlying hz') (a * b) =
        ((Over.mk pZ).left.presheaf.germ Uo z.underlying hz') a * ((Over.mk pZ).left.presheaf.germ Uo z.underlying hz') b := map_mul _ _ _
    rw [hg, map_mul]
  intro Z pZ Uo a b z hz
  exact heval_mul pZ Uo a b z hz

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a section at a complex point agrees with the stalk map applied through the complex-point morphism (step of analytic_line_linearization_nonempty) -/
theorem analyticLineEvalAppLE :
     ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo))
        (z : ComplexPoint (Over.mk pZ)) (hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Uo),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appLE Uo ⊤ hz s) =
          Point.evaluate Uo s z 
    := by
  have heval_appLE : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens) (s : Γ(Z, Uo))
      (z : ComplexPoint (Over.mk pZ)) (hz : (⊤ : (S).Opens) ≤ z.left ⁻¹ᵁ Uo),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appLE Uo ⊤ hz s) =
        Point.evaluate Uo s z := by
    intro Z pZ Uo s z hz
    have hz' : z.underlying ∈ Uo := hz trivial
    rw [Point.evaluate, dite_eq_left hz']
    have h := Scheme.germ_stalkClosedPointTo (f := z.left) Uo
      (show z.left (IsLocalRing.closedPoint ℂ) ∈ Uo from hz')
    have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) s
    simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply] at h2 ⊢
    exact h2.symm
  intro Z pZ Uo s z hz
  exact heval_appLE pZ Uo s z hz

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit inclusion followed by the first projection (step of analytic_line_linearization_nonempty) -/
theorem analyticLineUOverFst {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y) :
    analyticLineUOver f ≫ fst T (Over.mk f) = SemiCartesianMonoidalCategory.toUnit (Over.mk f) ≫ η[T]
    := by
  rw [analyticLineUOver, CategoryTheory.Category.assoc, whiskerRight_fst, CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit complex point times a point is the image under the unit inclusion (step of analytic_line_linearization_nonempty) -/
theorem analyticLineZPointOne {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y) :
    ∀ (y : ComplexPoint (Over.mk f)), analyticLineZPoint f 1 y = Point.map (analyticLineUOver f) y
    := by
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  intro y
  simp only [analyticLineZPoint]
  show CartesianMonoidalCategory.lift (analyticLineTPoint 1) y = y ≫ analyticLineUOver f
  rw [htPoint]
  have h1 : ClosedPointAction.pointsEquiv.symm (1 : ℂˣ) = 1 := map_one _
  rw [h1]
  apply CartesianMonoidalCategory.hom_ext
  · calc CartesianMonoidalCategory.lift (1 : 𝟙_ (Over S) ⟶ T) y ≫ fst T (Over.mk f)
        = 1 := CartesianMonoidalCategory.lift_fst _ _
      _ = (y ≫ analyticLineUOver f) ≫ fst T (Over.mk f) := by
          have hfst := analyticLineUOverFst f L
          rw [CategoryTheory.Category.assoc, hfst, ← CategoryTheory.Category.assoc]
          have htu : y ≫ SemiCartesianMonoidalCategory.toUnit (Over.mk f) =
              SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over S)) :=
            SemiCartesianMonoidalCategory.toUnit_unique _ _
          rw [htu]
          exact CategoryTheory.Hom.one_def
  · simp only [analyticLineUOver, CartesianMonoidalCategory.lift_snd,
      CategoryTheory.Category.assoc, whiskerRight_snd, leftUnitor_inv_snd,
      CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit of the linearization evaluated at the unit complex point is one (step of analytic_line_linearization_nonempty) -/
theorem analyticLineEvalUnit {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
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
     ∀ (y : ComplexPoint (Over.mk f))
        (hle : (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ≤ (analyticLineUnitMor f) ⁻¹ᵁ
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))),
        Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))
          ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt y) :
            Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
              (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y)))) (analyticLineZPoint f 1 y) = 1 
    := by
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
  have hunit_c : ∀ (i : (analyticLineFrames L).I)
      (hle : (analyticLineFrames L).X i ≤ (analyticLineUnitMor f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i)),
      (analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) ((analyticLineFrames L).X i) hle
        ((c i i : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i))) = 1 := fun i hle => analyticLineUnitLaw f L linearization c hc i hle
  have heval_one : ∀ {Z : Scheme} (pZ : Z ⟶ S) (Uo : Z.Opens)
      (z : ComplexPoint (Over.mk pZ)) (hz : z ∈ Point.overOpen Uo),
      Point.evaluate Uo (1 : Γ(Z, Uo)) z = 1 := fun {Z} pZ Uo z hz => analyticLineEvalOne pZ Uo z hz
  have heval_unit1 : ∀ (y : ComplexPoint (Over.mk f))
      (hle : (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ≤ (analyticLineUnitMor f) ⁻¹ᵁ
        ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))),
      Point.evaluate ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))
        ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt y) :
          Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
            (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y)))) (analyticLineZPoint f 1 y) = 1 := by
    intro y hle
    have hz1 : analyticLineZPoint f 1 y = Point.map (analyticLineUOver f) y :=
      analyticLineZPointOne f L y
    rw [hz1, Point.evaluate_map, ← analyticLineUnitMor,
      Point.evaluate_res hle _ y (hmem y)]
    show Point.evaluate ((analyticLineFrames L).X ((analyticLineCore f L).indexAt y))
      ((analyticLineUnitMor f).appLE _ _ hle ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt y) :
        Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y))))) y = 1
    rw [hunit_c _ hle]
    exact heval_one f _ y (hmem y)
  intro y hle
  exact heval_unit1 y hle

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The multiplication map applied to a triple complex point (step of analytic_line_linearization_nonempty) -/
theorem analyticLineZPointM {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] :
     ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
        Point.map (analyticLineMOver f) (analyticLineWPoint f s t y) = analyticLineZPoint f (s * t) y 
    := by
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  have hzpoint_m : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (analyticLineMOver f) (analyticLineWPoint f s t y) = analyticLineZPoint f (s * t) y := by
    intro s t y
    simp only [analyticLineWPoint, analyticLineZPoint]
    show CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ (analyticLineMOver f) =
      CartesianMonoidalCategory.lift (analyticLineTPoint (s * t)) y
    apply CartesianMonoidalCategory.hom_ext
    · calc (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ analyticLineMOver f) ≫ fst T (Over.mk f)
          = CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t) ≫ μ[T] := by
            rw [analyticLineMOver, CategoryTheory.Category.assoc, whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc]
        _ = analyticLineTPoint s * analyticLineTPoint t := (CategoryTheory.Hom.mul_def _ _).symm
        _ = analyticLineTPoint (s * t) := by
            rw [htPoint s, htPoint t, htPoint (s * t), map_mul]
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint (s * t)) y ≫ fst T (Over.mk f) :=
            (CartesianMonoidalCategory.lift_fst _ _).symm
    · calc (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ analyticLineMOver f) ≫ snd T (Over.mk f)
          = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ snd (T ⊗ T) (Over.mk f) := by
            rw [analyticLineMOver, CategoryTheory.Category.assoc, whiskerRight_snd]
        _ = y := CartesianMonoidalCategory.lift_snd _ _
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint (s * t)) y ≫ snd T (Over.mk f) :=
            (CartesianMonoidalCategory.lift_snd _ _).symm
  intro s t y
  exact hzpoint_m s t y

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The action map applied to a triple complex point (step of analytic_line_linearization_nonempty) -/
theorem analyticLineZPointB {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] :
letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S));
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom;
         ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
        Point.map (analyticLineBOver f) (analyticLineWPoint f s t y) = analyticLineZPoint f s (t • y) 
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
  have hzpoint_b : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (analyticLineBOver f) (analyticLineWPoint f s t y) = analyticLineZPoint f s (t • y) := by
    intro s t y
    simp only [analyticLineWPoint, analyticLineZPoint]
    show CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ (analyticLineBOver f) =
      CartesianMonoidalCategory.lift (analyticLineTPoint s) (t • y)
    apply CartesianMonoidalCategory.hom_ext
    · calc (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ analyticLineBOver f) ≫ fst T (Over.mk f)
          = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ ((α_ T T (Over.mk f)).hom ≫ fst T (T ⊗ Over.mk f)) := by
            simp only [analyticLineBOver, CategoryTheory.Category.assoc, whiskerLeft_fst]
        _ = analyticLineTPoint s := by
            simp only [CartesianMonoidalCategory.lift_lift_associator_hom_assoc, CartesianMonoidalCategory.lift_fst]
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint s) (t • y) ≫ fst T (Over.mk f) :=
            (CartesianMonoidalCategory.lift_fst _ _).symm
    · calc (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ analyticLineBOver f) ≫ snd T (Over.mk f)
          = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ ((α_ T T (Over.mk f)).hom ≫ (snd T (T ⊗ Over.mk f) ≫ ModObj.smul (M := T) (X := (Over.mk f)))) := by
            simp only [analyticLineBOver, CategoryTheory.Category.assoc, whiskerLeft_snd]
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint s) (CartesianMonoidalCategory.lift (analyticLineTPoint t) y) ≫ (snd T (T ⊗ Over.mk f) ≫ ModObj.smul (M := T) (X := (Over.mk f))) := by
            rw [CartesianMonoidalCategory.lift_lift_associator_hom_assoc]
        _ = (CartesianMonoidalCategory.lift (analyticLineTPoint t) y) ≫ ModObj.smul (M := T) (X := (Over.mk f)) := by
            rw [CartesianMonoidalCategory.lift_snd_assoc]
        _ = analyticLineTPoint t • y := (CategoryTheory.Hom.smul_def _ _ _).symm
        _ = t • y := by
            rw [htPoint]
            exact rfl
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint s) (t • y) ≫ snd T (Over.mk f) :=
            (CartesianMonoidalCategory.lift_snd _ _).symm
  intro s t y
  exact hzpoint_b s t y

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The second-factor projection applied to a triple complex point (step of analytic_line_linearization_nonempty) -/
theorem analyticLineZPointR {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] :
     ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
        Point.map (analyticLineROver f) (analyticLineWPoint f s t y) = analyticLineZPoint f t y 
    := by
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  have hzpoint_r : ∀ (s t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (analyticLineROver f) (analyticLineWPoint f s t y) = analyticLineZPoint f t y := by
    intro s t y
    simp only [analyticLineWPoint, analyticLineZPoint]
    show CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ (analyticLineROver f) =
      CartesianMonoidalCategory.lift (analyticLineTPoint t) y
    apply CartesianMonoidalCategory.hom_ext
    · calc (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ analyticLineROver f) ≫ fst T (Over.mk f)
          = analyticLineTPoint t := by
            simp only [analyticLineROver, CategoryTheory.Category.assoc,
              CartesianMonoidalCategory.associator_hom_snd_fst, CartesianMonoidalCategory.lift_fst_assoc,
              CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint t) y ≫ fst T (Over.mk f) :=
            (CartesianMonoidalCategory.lift_fst _ _).symm
    · calc (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y ≫ analyticLineROver f) ≫ snd T (Over.mk f)
          = y := by
            simp only [analyticLineROver, CategoryTheory.Category.assoc,
              CartesianMonoidalCategory.associator_hom_snd_snd, CartesianMonoidalCategory.lift_snd]
        _ = CartesianMonoidalCategory.lift (analyticLineTPoint t) y ≫ snd T (Over.mk f) :=
            (CartesianMonoidalCategory.lift_snd _ _).symm
  intro s t y
  exact hzpoint_r s t y

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The second projection of a product complex point (step of analytic_line_linearization_nonempty) -/
theorem analyticLineZPointQ {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y) :
     ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
        Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y) = y 
    := by
  have htPoint : ∀ t : ℂˣ, analyticLineTPoint t = ClosedPointAction.pointsEquiv.symm t := by
    intro t
    simp only [analyticLineTPoint]
    have h : SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    rw [h, CategoryTheory.Category.id_comp]
  have hzpoint_q : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (snd T (Over.mk f)) (analyticLineZPoint f t y) = y := by
    intro t y
    simp only [analyticLineZPoint]
    show CartesianMonoidalCategory.lift (analyticLineTPoint t) y ≫ snd T (Over.mk f) = y
    simp
  intro t y
  exact hzpoint_q t y

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The action of a torus complex point on a product complex point (step of analytic_line_linearization_nonempty) -/
theorem analyticLineZPointA {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y) :
letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S));
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom;
         ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
        Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y) = t • y 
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
  have hzpoint_a : ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)),
      Point.map (ModObj.smul (M := T) (X := (Over.mk f))) (analyticLineZPoint f t y) = t • y := by
    intro t y
    simp only [analyticLineZPoint]
    show CartesianMonoidalCategory.lift (analyticLineTPoint t) y ≫
        ModObj.smul (M := T) (X := (Over.mk f)) = t • y
    rw [htPoint t, ← CategoryTheory.Hom.smul_def]
    rfl
  intro t y
  exact hzpoint_a t y


end HodgeAtoms
