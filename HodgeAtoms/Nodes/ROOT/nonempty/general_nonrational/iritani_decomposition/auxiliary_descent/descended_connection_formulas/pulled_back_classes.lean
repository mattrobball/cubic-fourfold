module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_components
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.ordinary_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
public import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.vertical_weights

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The class on the master blowup pulled back from a degree-two ordinary class on `X`
along the blowdown followed by the projection to `X`. -/
noncomputable def pulledBackClass
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∀ x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  intro x
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  let psiOver : W[X,I] ⟶ X := masterBlowupBlowdown X I ≫ fst X Pline
  have hψ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap psiOver (t • w) = t • Point.continuousMap psiOver w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map psiOver (t • w) = Point.map psiOver w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        masterBlowupBlowdown X I ≫ fst X Pline =
      w ≫ masterBlowupBlowdown X I ≫ fst X Pline
    have he : g.action.smul ≫ masterBlowupBlowdown X I =
        ((Grp.X T) ◁ masterBlowupBlowdown X I) ≫ a.smul :=
      g.blowdown_equivariant.smul_hom
    have ha : a.smul ≫ fst X Pline = snd (Grp.X T) (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ masterBlowupBlowdown X I) ≫ fst X Pline := by
        simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  let yX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) 2) 2).hom x
  exact (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap psiOver) hψ 2).hom yX

/-- For a trivial-action space `Y` and an equivariant map to the master blowup, the ring
restriction of the pulled-back class is the ordinary-to-Borel image of the pulled-back class
on `Y`. -/
theorem pulledBackClass_restriction
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (Y : Over S) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (htrivY : ∀ (t : ℂˣ) (y : ComplexPoint Y), t • y = y)
    (j : Y ⟶ W[X,I]) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∀ (hj : ∀ (t : ℂˣ) (y : ComplexPoint Y),
      Point.continuousMap j (t • y) = t • Point.continuousMap j y),
    DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom
          (pulledBackClass X I r hr hcodim g x)) =
      ordinaryToBorelCohomology (ComplexPoint Y) htrivY
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Y)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
          ((TopCat.singularCohomologyMap (TopCat.ofHom
            (Point.continuousMap
              (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))) 2).hom x)) +
        (0 : ℂ) • borelLambda (ComplexPoint Y) ℂ := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  intro hj
  let fX : C(ComplexPoint W[X,I], ComplexPoint X) :=
    Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
  have hψ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      fX (t • w) = t • fX w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
      Point.map (masterBlowupBlowdown X I ≫ fst X Pline) w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        masterBlowupBlowdown X I ≫ fst X Pline =
      w ≫ masterBlowupBlowdown X I ≫ fst X Pline
    have he : g.action.smul ≫ masterBlowupBlowdown X I =
        ((Grp.X T) ◁ masterBlowupBlowdown X I) ≫ a.smul :=
      g.blowdown_equivariant.smul_hom
    have ha : a.smul ≫ fst X Pline = snd (Grp.X T) (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ masterBlowupBlowdown X I) ≫ fst X Pline := by
        simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  let yX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) 2) 2).hom x
  let ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 :=
    (borelRestriction (ModuleCat.of ℂ ℂ) fX hψ 2).hom yX
  have hξdef : pulledBackClass X I r hr hcodim g x = ξ := rfl
  have h_yX : DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2 yX =
      ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) :=
    (ordinaryToBorelCohomology_apply_of (ComplexPoint X) (fun _ _ => rfl) 2 x).symm
  have h_pull_yX : DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξ =
      borelCohomologyRingPullback (R := ℂ) fX hψ
        (ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) := by
    calc
      DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξ
          = borelCohomologyRingPullback (R := ℂ) fX hψ
              (DirectSum.of (fun k : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2 yX) := by
            simpa only [ξ, DirectSum.lof_eq_of] using
              (borelCohomologyRingPullback_apply_of (R := ℂ) fX hψ 2 yX).symm
      _ = borelCohomologyRingPullback (R := ℂ) fX hψ
            (ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
              (DirectSum.of (fun k : ℕ =>
                ((TopCat.of (ComplexPoint X)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) := by
            rw [h_yX]
  have h_j_ξ : DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom ξ) =
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap j) hj
        (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) 2 ξ) := by
    simpa only [DirectSum.lof_eq_of] using
      (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap j) hj 2 ξ).symm
  have hcomp : ∀ (t : ℂˣ) (y : ComplexPoint Y),
      (fX.comp (Point.continuousMap j)) (t • y) =
        t • (fX.comp (Point.continuousMap j)) y := by
    intro t y
    change Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
        (Point.continuousMap j (t • y)) =
      t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
        (Point.continuousMap j y)
    rw [hj t y, hψ t]
  have hmap : fX.comp (Point.continuousMap j) =
      Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) := by
    apply ContinuousMap.ext
    intro y
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline) (Point.map j y) =
      Point.map (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) y
    simp only [Point.map_comp_apply]
  have hcompPsi : ∀ (t : ℂˣ) (y : ComplexPoint Y),
      Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) (t • y) =
        t • Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) y := by
    rw [← hmap]
    exact hcomp
  have hcongr : ∀ {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁]
      [ContinuousSMul ℂˣ Y₁] [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
      {f g : C(Y₁, Y₂)} (hf : ∀ (t : ℂˣ) (y : Y₁), f (t • y) = t • f y)
      (hg : ∀ (t : ℂˣ) (y : Y₁), g (t • y) = t • g y) (hfg : f = g)
      (z : BorelCohomologyRing Y₂ ℂ),
      borelCohomologyRingPullback (R := ℂ) f hf z =
        borelCohomologyRingPullback (R := ℂ) g hg z := by
    intro Y₁ Y₂ _ _ _ _ _ _ f g hf hg hfg z
    subst hfg
    rfl
  have hordlof : ordinaryCohomologyPullback ℂ
      (Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))
      (DirectSum.of (fun k : ℕ =>
        ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) =
      DirectSum.of (fun k : ℕ =>
        ((TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
            (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))) 2).hom x) := by
    apply DFinsupp.ext
    intro r
    have h0 := Stack.ordinaryCohomologyPullback_apply ℂ
      (TopCat.ofHom (Point.continuousMap
        (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline))))
      (DirectSum.of (fun k : ℕ =>
        ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) r
    rw [TopCat.hom_ofHom] at h0
    rw [h0]
    by_cases hr2 : r = 2
    · subst hr2
      simp [DirectSum.of_eq_same]
    · have h1 : (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) r = 0 :=
        DirectSum.of_eq_of_ne (β := fun k : ℕ =>
          ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 r x hr2
      have h2 : (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Y)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
              (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))) 2).hom x)) r = 0 :=
        DirectSum.of_eq_of_ne (β := fun k : ℕ =>
          ((TopCat.of (ComplexPoint Y)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 r _ hr2
      rw [h1, map_zero, h2]
  rw [hξdef, h_j_ξ, h_pull_yX]
  calc
    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap j) hj
        (borelCohomologyRingPullback (R := ℂ) fX hψ
          (ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
            (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint X)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)))
        = borelCohomologyRingPullback (R := ℂ)
            (fX.comp (Point.continuousMap j)) hcomp
            (ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
              (DirectSum.of (fun k : ℕ =>
                ((TopCat.of (ComplexPoint X)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) :=
          (borelCohomologyRingPullback_comp (R := ℂ) fX hψ
            (Point.continuousMap j) hj hcomp _).symm
    _ = borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))
          hcompPsi
          (ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
            (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint X)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) :=
          hcongr hcomp hcompPsi hmap _
    _ = ordinaryToBorelCohomology (ComplexPoint Y) htrivY
          (ordinaryCohomologyPullback ℂ
            (Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))
            (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint X)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x)) :=
          borelCohomologyRingPullback_ordinaryToBorel htrivY (fun _ _ => rfl)
            (Point.continuousMap (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))
            hcompPsi _
    _ = ordinaryToBorelCohomology (ComplexPoint Y) htrivY
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Y)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
                (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))) 2).hom x)) := by
          rw [hordlof]
    _ = ordinaryToBorelCohomology (ComplexPoint Y) htrivY
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Y)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
                (j ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))) 2).hom x)) +
          (0 : ℂ) • borelLambda (ComplexPoint Y) ℂ := by
          rw [zero_smul, add_zero]

/-- The three fixed-component restriction equations of the pulled-back class. -/
theorem pulledBackClass_restrictions
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∀ x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.infinityComponent)
            (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
              (iF := g.infinityComponent) (by simp)) 2).hom
            (pulledBackClass X I r hr hcodim g x)) =
        ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          (0 : ℂ) • borelLambda (ComplexPoint X) ℂ) ∧
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.centerComponent)
            (masterFixedInclusion_equivariant g coprod.inr
              (iF := g.centerComponent) (by simp)) 2).hom
            (pulledBackClass X I r hr hcodim g x)) =
        ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X))) 2).hom x)) +
          (0 : ℂ) • borelLambda (ComplexPoint Z[X,I]) ℂ) ∧
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special)
            (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
              (iF := g.special) (by simp)) 2).hom
            (pulledBackClass X I r hr hcodim g x)) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
              (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) 2).hom x)) +
          (0 : ℂ) • borelLambda (ComplexPoint Bl[X,I]) ℂ) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro x
  have hinf : ∀ (t : ℂˣ) (y : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • y) =
        t • Point.continuousMap g.infinityComponent y :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hcen : ∀ (t : ℂˣ) (y : ComplexPoint Z[X,I]),
      Point.continuousMap g.centerComponent (t • y) =
        t • Point.continuousMap g.centerComponent y :=
    masterFixedInclusion_equivariant g coprod.inr
      (iF := g.centerComponent) (by simp)
  have hspe : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • y) =
        t • Point.continuousMap g.special y :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  have hinf_psi : g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline) = 𝟙 X := by
    rw [← Category.assoc, g.infinity_over]
    exact lift_fst _ _
  have hcen_psi : g.centerComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline) =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) := by
    have hcb : g.centerComponent ≫ masterBlowupBlowdown X I =
        (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫
          lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :=
      Over.OverMorphism.ext g.center_over
    rw [← Category.assoc, hcb, Category.assoc, lift_fst, Category.comp_id]
  have hspe_psi : g.special ≫ (masterBlowupBlowdown X I ≫ fst X Pline) =
      (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) := by
    rw [← Category.assoc, g.special_over, Category.assoc, lift_fst, Category.comp_id]
  have hinf_sin : (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
      (g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline)))) 2).hom x = x := by
    have hc : Point.continuousMap
        (g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) =
        ContinuousMap.id (ComplexPoint X) := by
      apply ContinuousMap.ext
      intro z
      change Point.map (g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) z = z
      rw [hinf_psi, Point.map_id]
    have h1 : TopCat.ofHom (Point.continuousMap
        (g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline))) =
        𝟙 (TopCat.of (ComplexPoint X)) := by
      rw [hc, TopCat.ofHom_id]
    rw [h1, TopCat.singularCohomologyMap_id]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hr := pulledBackClass_restriction X I r hr hcodim g x X (fun _ _ => rfl)
      g.infinityComponent hinf
    rw [hinf_sin] at hr
    simpa using hr
  · have hr := pulledBackClass_restriction X I r hr hcodim g x Z[X,I] (fun _ _ => rfl)
      g.centerComponent hcen
    rw [hcen_psi] at hr
    simpa using hr
  · have hr := pulledBackClass_restriction X I r hr hcodim g x Bl[X,I] (fun _ _ => rfl)
      g.special hspe
    rw [hspe_psi] at hr
    simpa using hr

/-- There exists a degree-two class on the master blowup whose three fixed-component
restrictions are the ordinary-to-Borel images of the given class on `X` and its pullbacks to
the centre and the blowup, with zero equivariant parameter. -/
theorem exists_pulled_back_class
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∀ x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      ∃ xi : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2,
        (DirectSum.of (fun k : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ)
              (Point.continuousMap g.infinityComponent)
              (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
                (iF := g.infinityComponent) (by simp)) 2).hom xi) =
          ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
            (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint X)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
            (0 : ℂ) • borelLambda (ComplexPoint X) ℂ) ∧
        (DirectSum.of (fun k : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ)
              (Point.continuousMap g.centerComponent)
              (masterFixedInclusion_equivariant g coprod.inr
                (iF := g.centerComponent) (by simp)) 2).hom xi) =
          ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
            (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
              ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
                (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X))) 2).hom x)) +
            (0 : ℂ) • borelLambda (ComplexPoint Z[X,I]) ℂ) ∧
        (DirectSum.of (fun k : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ)
              (Point.continuousMap g.special)
              (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
                (iF := g.special) (by simp)) 2).hom xi) =
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
            (DirectSum.of (fun k : ℕ =>
              ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
              ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
                (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) 2).hom x)) +
            (0 : ℂ) • borelLambda (ComplexPoint Bl[X,I]) ℂ) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro x
  exact ⟨pulledBackClass X I r hr hcodim g x,
    pulledBackClass_restrictions X I r hr hcodim g h x⟩

/-- The pulled-back class has the expected Kirwan images and lies in the kernel of the
vertical weight map. -/
theorem pulledBackClass_kirwan
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := N₁[X]
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ)).comp
        ((masterCurveCoordinates X I r hr hcodim g).symm.toAddMonoidHom.comp unpack)
    ∀ x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      (kirwanMapX g 2).hom (pulledBackClass X I r hr hcodim g x) = x ∧
      (kirwanMapXTilde h 2).hom (pulledBackClass X I r hr hcodim g x) =
        (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) 2).hom x ∧
      (∀ v : Fin 3 → ℤ,
        weight (pulledBackClass X I r hr hcodim g x) (0, v) = 0) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX unpack weight x
  have hres := pulledBackClass_restrictions X I r hr hcodim g h x
  obtain ⟨hxX, hxZ, hxT⟩ := hres
  have hinf : ∀ (t : ℂˣ) (y : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • y) =
        t • Point.continuousMap g.infinityComponent y :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hcen : ∀ (t : ℂˣ) (y : ComplexPoint Z[X,I]),
      Point.continuousMap g.centerComponent (t • y) =
        t • Point.continuousMap g.centerComponent y :=
    masterFixedInclusion_equivariant g coprod.inr
      (iF := g.centerComponent) (by simp)
  have hspe : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • y) =
        t • Point.continuousMap g.special y :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · exact kirwanMapX_of_restriction X I g hinf (pulledBackClass X I r hr hcodim g x) x 0 hxX
  · have hk := kirwanMapXTilde_of_restriction X I r hr hcodim g h hspe
      (pulledBackClass X I r hr hcodim g x)
      ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) 2).hom x) 0 hxT
    rw [zero_smul, add_zero] at hk
    exact hk
  · intro v
    have hw := masterWeight_vertical X I r hr hcodim g h hinf hcen hspe
      (pulledBackClass X I r hr hcodim g x) x 0
      ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X))) 2).hom x) 0
      ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) 2).hom x) 0 hxX hxZ hxT v
    dsimp only [weight, unpack]
    simpa using hw

/-- The center specialization of the pulled-back class is the pullback of its value on the
centre along an identification `Y ≅ Z[X,I]`. -/
theorem pulledBackClass_kappaZ
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (Y : Over S)
    (e : Y ≅ Z[X,I])
    (ρ : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Y)
    ∀ (hfix : ∀ (t : ℂˣ) (y : ComplexPoint Y),
        t • Point.map (e.hom ≫ g.centerComponent) y =
          Point.map (e.hom ≫ g.centerComponent) y),
      ConcreteCategory.hom (kappaZ Y W[X,I] (e.hom ≫ g.centerComponent) hfix ρ r hr)
          (pulledBackClass X I r hr hcodim g x) =
        (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
          (e.hom ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)))) 2).hom x := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Y)
  intro hfix
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hres := pulledBackClass_restrictions X I r hr hcodim g h x
  obtain ⟨hxX, hxZ, hxT⟩ := hres
  have hcen : ∀ (t : ℂˣ) (y : ComplexPoint Z[X,I]),
      Point.continuousMap g.centerComponent (t • y) =
        t • Point.continuousMap g.centerComponent y :=
    masterFixedInclusion_equivariant g coprod.inr
      (iF := g.centerComponent) (by simp)
  have hcen_psi : g.centerComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline) =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) := by
    have hcb : g.centerComponent ≫ masterBlowupBlowdown X I =
        (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫
          lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :=
      Over.OverMorphism.ext g.center_over
    rw [← Category.assoc, hcb, Category.assoc, lift_fst, Category.comp_id]
  have hj : ∀ (t : ℂˣ) (y : ComplexPoint Y),
      Point.continuousMap (e.hom ≫ g.centerComponent) (t • y) =
        t • Point.continuousMap (e.hom ≫ g.centerComponent) y := by
    intro t y
    change Point.continuousMap (e.hom ≫ g.centerComponent) (t • y) =
      t • Point.continuousMap (e.hom ≫ g.centerComponent) y
    rw [show t • y = y from rfl]
    exact (hfix t y).symm
  have hrestrict := pulledBackClass_restriction X I r hr hcodim g x Y (fun _ _ => rfl)
    (e.hom ≫ g.centerComponent) hj
  rw [show (e.hom ≫ g.centerComponent) ≫ (masterBlowupBlowdown X I ≫ fst X Pline) =
      e.hom ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) by
        rw [Category.assoc, hcen_psi]] at hrestrict
  have h_kappa := kappaZ_of_restriction Y W[X,I] (e.hom ≫ g.centerComponent) hfix ρ r hr
    (fun t y => by
      change Point.continuousMap (e.hom ≫ g.centerComponent) (t • y) =
        t • Point.continuousMap (e.hom ≫ g.centerComponent) y
      rw [show t • y = y from rfl]
      exact (hfix t y).symm)
    (pulledBackClass X I r hr hcodim g x)
    ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
      (e.hom ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)))) 2).hom x) 0 hrestrict
  rw [h_kappa, zero_smul]
  exact add_zero _

end HodgeAtoms
