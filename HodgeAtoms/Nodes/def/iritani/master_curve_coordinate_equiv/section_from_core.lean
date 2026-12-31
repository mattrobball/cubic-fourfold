module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.RingTheory.LocalRing.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_sectionClass_diff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_borel_point_pairing_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_classification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_outside_special_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_special_fixed_paths
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_infinity_fixed_paths
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_center_fibre_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_special_fibre_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_class
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.borel_projective_line_unit_section_difference
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.master_outside_fibre_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.core
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.point_generator
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import Hironaka.Scheme.IdealSheaf.Order.Constructible

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Existence of the canonical coordinate isomorphism `N_1^T(W) ≃+ N_1(X) × ℤ × ℤ × ℤ` for the
equivariant numerical curve group of the master blowup `W`, identifying:
1. the last coordinate `m` with the cocharacter pairing `weightOnePairing g`;
2. the image of every fibre curve class `f : C ⟶ W` with the ordinary numerical coordinate
   `(pr₁_* φ̂_* δ, [X] · δ, -[D̂] · δ, 0)` of `numericalCurveClassOfMap w f.left`;
3. the image of a fixed-point Borel section with cocharacter `m` has zero ordinary
   pushforward to `X`. Its two divisor coordinates are the fibre weights of `O(X_∞)`
   and `O(-D̂)` at the fixed point, each multiplied by `-m` (`-m` on the component
   containing the fixed point, `0` elsewhere).
The isomorphism is existential: not every isomorphism satisfying 1 and 2 satisfies 3.
-/
@[blueprint "master_curve_coordinate_equiv_section_from_core"]
theorem master_curve_coordinate_equiv_section_from_core
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let c := (blowupCurveCoordinateHomomorphism (K := ℂ) ℤ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ e : EquivariantNumericalCurveGroup W[X,I] ≃+ (NX × ℤ × ℤ × ℤ),
      (∀ β, ((e β).2.2.2 : ℂ) = weightOnePairing g β) ∧
      (∀ (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
          [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] (f : C ⟶ W[X,I]),
        let δ := numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I))
        e (masterFibreCurveClass W[X,I] C f) = ((c δ).1, (c δ).2 0, (c δ).2 1, 0)) ∧
      (∀ (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p)
          (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)),
        let secMap := borelApproximationMap (ContinuousMap.const PUnit.{1} p)
          (fun t _ => (hp t).symm) 2
        let β := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map secMap).hom σ
        ∃ hβ : β ∈ borelGeneratedCurveSubgroup W[X,I],
          let coords := e (QuotientAddGroup.mk ⟨β, hβ⟩)
          let m := coords.2.2.2
          let atInfinity := p ∈ Set.range (Point.map g.infinityComponent)
          let atCenter := p ∈ Set.range (Point.map g.centerComponent)
          coords.1 = 0 ∧
            coords.2.1 = @ite ℤ atInfinity (Classical.propDecidable atInfinity) (-m) 0 ∧
            coords.2.2.1 = @ite ℤ atCenter (Classical.propDecidable atCenter) (-m) 0) := by
  classical
  intro NX XP1 hpr1 hXP1 phiHat hphiHat w hw c
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  have : IsProjective (Pline).hom := by
    simpa using projectiveSpace_base_projective (𝟙 S) complexSpecIdentity_isProjective 1
  have : ConnectedSpace (Pline).left := projective_line_connected
  have : AlgebraicGeometry.IsNoetherian (Pline).left :=
    Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S)
  let G := EquivariantNumericalCurveGroup W[X,I]
  let V := NX × ℤ × ℤ × ℤ
  let B := ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let H := borelGeneratedCurveSubgroup W[X,I]
  let send (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p) :=
    (F.map (borelApproximationMap (ContinuousMap.const PUnit.{1} p)
      (fun t _ => (hp t).symm) 2)).hom
  have mem (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p) (σ : B) :
      send p hp σ ∈ H := by
    apply AddSubgroup.subset_closure
    exact Or.inr ⟨p, hp, σ, rfl⟩
  let sec (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p) (σ : B) : G :=
    QuotientAddGroup.mk ⟨send p hp σ, mem p hp σ⟩
  obtain ⟨σ₁, hσ₁⟩ := borelPoint_weightOne_pairing_generator
  -- The last coordinate of a section detects the entire integral base class.
  have hmul (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p)
      (σ : B) (m : ℤ) (hm : (m : ℂ) = weightOnePairing g (sec p hp σ)) :
      σ = m • σ₁ := by
    let u : H := ⟨send p hp σ, mem p hp σ⟩
    obtain ⟨_, _, _, ho, hmu, hc, h⟩ := weightOnePairing_proj g u
    have hcomp := (borelApproximationMap_const_comp_singularHomology_map_id p 2 2
      (fun t _ => (hp t).symm) (fun t y => Subsingleton.elim _ _)).2
    have hproj : (F.map (borelApproximationMap
        (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
        (fun t y => Subsingleton.elim _ _) 2)).hom u.1 = σ := by
      dsimp only [u, send]
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, hcomp]
      rfl
    rw [hproj] at h
    apply sub_eq_zero.mp
    apply masterBorelPointPairingKernel _ ho hmu hc
    rw [map_sub, map_zsmul, hσ₁ ho hmu hc, zsmul_eq_mul, mul_one, ← h, hm, sub_self]
  obtain ⟨e₀, hw₀, hf₀⟩ := master_curve_coordinate_equiv_core X I r hr hcodim g
  let φ : Bl[X,I] ⟶ X := Over.homMk I.blowUpπ rfl
  obtain ⟨x, b, hb, hx⟩ := masterOutsideSpecialPoint X I r hr hcodim
  have hbout : (Point.continuousMap φ b).underlying ∉ Set.range I.subschemeι := by
    rw [show Point.continuousMap φ b = x from hb]
    exact hx
  let ps := Point.continuousMap g.special b
  have hps : ∀ t : ℂˣ, t • ps = ps := fun t =>
    (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp) t b).symm
  let v : V := e₀ (sec ps hps σ₁)
  have hv : v.2.2.2 = 1 := by
    have h := hmul ps hps σ₁ v.2.2.2 (hw₀ _)
    obtain ⟨_, _, _, ho, hmu, hc, _⟩ := weightOnePairing_proj g
      ⟨send ps hps σ₁, mem ps hps σ₁⟩
    have he := hσ₁ ho hmu hc
    have h' := congrArg (equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) ho hmu hc) h
    rw [map_zsmul, he, zsmul_eq_mul, mul_one] at h'
    exact_mod_cast h'.symm
  -- Change the splitting along the integer coordinate and leave the fibre kernel fixed.
  let shear : V ≃+ V :=
    { toFun := fun z => (z.1 - z.2.2.2 • v.1, z.2.1 - z.2.2.2 * v.2.1,
        z.2.2.1 - z.2.2.2 * v.2.2.1, z.2.2.2)
      invFun := fun z => (z.1 + z.2.2.2 • v.1, z.2.1 + z.2.2.2 * v.2.1,
        z.2.2.1 + z.2.2.2 * v.2.2.1, z.2.2.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by
        intro z y
        change ((z.1 + y.1) - (z.2.2.2 + y.2.2.2) • v.1,
          (z.2.1 + y.2.1) - (z.2.2.2 + y.2.2.2) * v.2.1,
          (z.2.2.1 + y.2.2.1) - (z.2.2.2 + y.2.2.2) * v.2.2.1,
          z.2.2.2 + y.2.2.2) = _
        rw [add_zsmul, add_mul, add_mul, ← sub_add_sub_comm, ← sub_add_sub_comm,
          ← sub_add_sub_comm]
        rfl }
  let e := e₀.trans shear
  have hps₁ : e (sec ps hps σ₁) = (0, 0, 0, 1) := by
    change (v.1 - v.2.2.2 • v.1, v.2.1 - v.2.2.2 * v.2.1,
      v.2.2.1 - v.2.2.2 * v.2.2.1, v.2.2.2) = _
    simp [hv]
  have hfix (n : NX) (a d : ℤ) : shear (n, a, d, 0) = (n, a, d, 0) := by
    change (n - (0 : ℤ) • v.1, a - 0 * v.2.1, d - 0 * v.2.2.1, (0 : ℤ)) = _
    simp
  refine ⟨e, hw₀, ?_, ?_⟩
  · intro C hsm hpr hconn hno f δ
    exact (congrArg (fun u => shear u) (hf₀ C f)).trans (hfix _ _ _)
  let a : ComplexPoint Pline := scalingActionEndpoint (B := S) (0 : Fin 2)
  let a' : ComplexPoint Pline := scalingActionEndpoint (B := S) (1 : Fin 2)
  let infPt := Point.continuousMap g.infinityComponent
  have hif (y : ComplexPoint X) : ∀ t : ℂˣ, t • infPt y = infPt y := fun t =>
    (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp) t y).symm
  let value (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p) := e (sec p hp σ₁)
  have paths {p q : ComplexPoint W[X,I]} (hp : ∀ t : ℂˣ, t • p = p)
      (hq : ∀ t : ℂˣ, t • q = q) (pathMap : C(unitInterval, ComplexPoint W[X,I]))
      (h₀ : pathMap 0 = p) (h₁ : pathMap 1 = q) (hfix : ∀ s (t : ℂˣ), t • pathMap s = pathMap s) :
      value p hp = value q hq := by
    apply congrArg e
    apply congrArg (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X,I]) H))
    apply Subtype.ext
    exact borelSection_homology_eq_of_fixed_path hp hq pathMap h₀ h₁ hfix 2 2 σ₁
  have vertical (f : Pline ⟶ W[X,I]) (y : ComplexPoint X)
      (hbd : f ≫ masterBlowupBlowdown X I =
        CartesianMonoidalCategory.lift (toUnit Pline ≫ y) (𝟙 Pline)) :
      (f.left ≫ eqToHom (masterBlowup_left X I)) ≫ phiHat ≫ (fst X Pline).left =
        ProjectiveSpace.toBase (Fin 2) S ≫ y.left ∧
      (f.left ≫ eqToHom (masterBlowup_left X I)) ≫ phiHat ≫ (snd X Pline).left = 𝟙 _ := by
    have h₁ : (f ≫ masterBlowupBlowdown X I) ≫ fst X Pline = toUnit Pline ≫ y := by
      rw [hbd, CartesianMonoidalCategory.lift_fst]
    have h₂ : (f ≫ masterBlowupBlowdown X I) ≫ snd X Pline = 𝟙 Pline := by
      rw [hbd, CartesianMonoidalCategory.lift_snd]
    constructor
    · simpa only [Over.comp_left, masterBlowupBlowdown_left, Category.assoc, phiHat, Over.toUnit_left, Over.mk_hom] using
        congrArg CommaMorphism.left h₁
    · simpa only [Over.comp_left, masterBlowupBlowdown_left, Category.assoc, phiHat,
        Over.id_left] using congrArg CommaMorphism.left h₂
  have step (f : Pline ⟶ W[X,I])
      (ha : ∀ t : ℂˣ, t • a = a) (ha' : ∀ t : ℂˣ, t • a' = a')
      (heq : ∀ (t : ℂˣ) (q : ComplexPoint Pline),
        Point.continuousMap f (t • q) = t • Point.continuousMap f q)
      (p q : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p) (hq : ∀ t : ℂˣ, t • q = q)
      (h₀ : Point.continuousMap f a = p) (h₁ : Point.continuousMap f a' = q)
      (j : ℤ) (hδ : c (numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I))) =
        (0, ![1, j, 0])) :
      value p hp - value q hq = (0, 1, j, 0) := by
    subst p q
    have hcurve := borelProjectiveLineUnitSectionDifference ha ha' σ₁ hσ₁
    let bf := borelApproximationMap (Point.continuousMap f) heq 2
    have hsec (u : ComplexPoint Pline) (hu : ∀ t : ℂˣ, t • u = u)
        (hw : ∀ t : ℂˣ, t • Point.continuousMap f u = Point.continuousMap f u) :
        borelApproximationMap (ContinuousMap.const PUnit.{1} u)
          (fun t _ => (hu t).symm) 2 ≫ bf =
        borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f u))
          (fun t _ => (hw t).symm) 2 := by
      ext z
      induction z using TauCeti.BalancedProduct.ind with
      | h v b =>
        show borelApproximationMap (Point.continuousMap f) heq 2
            (borelApproximationMap (ContinuousMap.const PUnit.{1} u)
              (fun t _ => (hu t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ v b)) =
          borelApproximationMap (ContinuousMap.const PUnit.{1} (Point.continuousMap f u))
            (fun t _ => (hw t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ v b)
        have h1 : borelApproximationMap (ContinuousMap.const PUnit.{1} u)
              (fun t _ => (hu t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ v b) =
            TauCeti.BalancedProduct.mk ℂˣ v u :=
          borelApproximationMap_mk _ _ _ _ _
        have h2 : borelApproximationMap (Point.continuousMap f) heq 2
              (TauCeti.BalancedProduct.mk ℂˣ v u) =
            TauCeti.BalancedProduct.mk ℂˣ v (Point.continuousMap f u) :=
          borelApproximationMap_mk _ _ _ _ _
        have h3 : borelApproximationMap
              (ContinuousMap.const PUnit.{1} (Point.continuousMap f u))
              (fun t _ => (hw t).symm) 2 (TauCeti.BalancedProduct.mk ℂˣ v b) =
            TauCeti.BalancedProduct.mk ℂˣ v (Point.continuousMap f u) :=
          borelApproximationMap_mk _ _ _ _ _
        rw [h1, h2, h3]
    have h : sec _ hp σ₁ - sec _ hq σ₁ = masterFibreCurveClass W[X,I] Pline f := by
      dsimp only [sec]
      rw [← QuotientAddGroup.mk_sub]
      apply congrArg (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X,I]) H))
      apply Subtype.ext
      have hpush := congrArg (F.map bf).hom hcurve
      have hfib : borelFibreInclusion (ComplexPoint Pline) 2 ≫ bf =
          TopCat.ofHom (Point.continuousMap f) ≫ borelFibreInclusion (ComplexPoint W[X,I]) 2 :=
        borelFibreInclusion_borelApproximationMap_comp (Point.continuousMap f) heq 2
      rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
        hsec a ha hp, hsec a' ha' hq, hfib] at hpush
      exact hpush
    change e (sec _ hp σ₁) - e (sec _ hq σ₁) = _
    rw [← map_sub, h]
    have hf := hf₀ Pline f
    dsimp only at hf
    rw [hδ] at hf
    exact (congrArg (fun u => shear u) hf).trans (hfix 0 1 j)
  have hstart : value (infPt x) (hif x) = (0, -1, 0, 1) := by
    obtain ⟨f, hbd, ha, ha', heq, h₀, h₁⟩ := masterSpecialVerticalFibre X I g b hbout
    change Point.continuousMap f a' = infPt (Point.continuousMap φ b) at h₁
    rw [show Point.continuousMap φ b = x from hb] at h₁
    have hbd' : f ≫ masterBlowupBlowdown X I =
        CartesianMonoidalCategory.lift (toUnit Pline ≫ x) (𝟙 Pline) := by
      rw [← hb]
      exact hbd
    obtain ⟨hfst, hsnd⟩ := vertical f x hbd'
    have hmiss : ∀ p, x.left p ∉ Set.range I.subschemeι := by
      intro p
      have hspec : ∀ p q : S, p = q := fun p q => Subsingleton.elim p q
      rw [hspec p (IsLocalRing.closedPoint ℂ)]
      have hu : x.underlying = x.left (IsLocalRing.closedPoint ℂ) :=
        SpecToEquivOfLocalRing_apply_fst X.left (CommRingCat.of ℂ) x.left
      rw [← hu]
      exact hx
    have hδ := BlowupCoefficientRings.masterOutsideFibreCoordinates ℤ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g x.left hmiss _ hfst hsnd
    have h := step f ha ha' heq ps (infPt x) hps (hif x) h₀ h₁ 0 hδ
    rw [show value ps hps = (0, 0, 0, 1) from hps₁] at h
    rw [show value (infPt x) (hif x) = (0, 0, 0, 1) - (0, 1, 0, 0) by
      rw [← h, sub_sub_cancel]]
    change ((0 : NX) - 0, (0 : ℤ) - 1, (0 : ℤ) - 0, (1 : ℤ) - 0) = _
    simp
  have hinf (y : ComplexPoint X) (hp : ∀ t : ℂˣ, t • infPt y = infPt y) :
      value (infPt y) hp = (0, -1, 0, 1) := by
    obtain ⟨pathMap, h₀, h₁, hpathMap⟩ := masterInfinityFixedPaths X I g y x
    exact (paths hp (hif x) pathMap h₀ h₁ hpathMap).trans hstart
  have hspecial (y : ComplexPoint Bl[X,I])
      (hp : ∀ t : ℂˣ, t • Point.continuousMap g.special y = Point.continuousMap g.special y) :
      value (Point.continuousMap g.special y) hp = (0, 0, 0, 1) := by
    obtain ⟨pathMap, h₀, h₁, hpathMap⟩ := masterSpecialFixedPaths X I r hr hcodim g y b
    exact (paths hp hps pathMap h₀ h₁ hpathMap).trans hps₁
  have hcenter (z : ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))
      (hp : ∀ t : ℂˣ, t • Point.continuousMap g.centerComponent z =
        Point.continuousMap g.centerComponent z) :
      value (Point.continuousMap g.centerComponent z) hp = (0, 0, -1, 1) := by
    obtain ⟨f, hbd, ha, ha', heq, h₀, h₁⟩ := masterCenterVerticalFibre X I g z
    let y : ComplexPoint X := z ≫ Over.homMk I.subschemeι rfl
    obtain ⟨hfst, hsnd⟩ := vertical f y hbd
    have hδ := (BlowupCoefficientRings.blowupStrictFiberClass ℤ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g z.left _ hfst hsnd).2
    have h := step f ha ha' heq _ (infPt y) hp (hif y) h₀ h₁ (-1) hδ
    rw [hinf y (hif y)] at h
    rw [sub_eq_iff_eq_add.mp h]
    change ((0 : NX) + 0, (1 : ℤ) + -1, (-1 : ℤ) + 0, (0 : ℤ) + 1) = _
    simp
  intro p hp σ secMap β
  refine ⟨mem p hp σ, ?_⟩
  let n := (e (sec p hp σ)).2.2.2
  have hσ : σ = n • σ₁ := hmul p hp σ n (hw₀ _)
  have heσ : e (sec p hp σ) = n • value p hp := by
    have hsec : sec p hp σ = n • sec p hp σ₁ := by
      dsimp only [sec]
      rw [← QuotientAddGroup.mk_zsmul]
      apply congrArg QuotientAddGroup.mk
      apply Subtype.ext
      change send p hp σ = n • send p hp σ₁
      exact (congrArg (send p hp) hσ).trans (map_zsmul _ _ _)
    rw [hsec, map_zsmul]
  let atInf := p ∈ Set.range (Point.map g.infinityComponent)
  let atCtr := p ∈ Set.range (Point.map g.centerComponent)
  have hi (h : atInf) : value p hp = (0, -1, 0, 1) := by
    obtain ⟨y, hy⟩ := h
    subst p
    exact hinf y hp
  have hc (h : atCtr) : value p hp = (0, 0, -1, 1) := by
    obtain ⟨z, hz⟩ := h
    subst p
    exact hcenter z hp
  change (e (sec p hp σ)).1 = 0 ∧
    (e (sec p hp σ)).2.1 = @ite ℤ atInf (Classical.propDecidable atInf) (-n) 0 ∧
    (e (sec p hp σ)).2.2.1 = @ite ℤ atCtr (Classical.propDecidable atCtr) (-n) 0
  rw [heσ]
  by_cases hu : atInf
  · have hnc : ¬ atCtr := by
      intro hv'
      have h := congrArg (fun t : V => t.2.1) ((hi hu).symm.trans (hc hv'))
      exact neg_ne_zero.mpr one_ne_zero (show (-1 : ℤ) = 0 from h)
    rw [hi hu, ite_eq_left hu, ite_eq_right hnc]
    change n • (0 : NX) = 0 ∧ n • (-1 : ℤ) = -n ∧ n • (0 : ℤ) = 0
    simp
  rw [ite_eq_right hu]
  by_cases ht : atCtr
  · rw [hc ht, ite_eq_left ht]
    change n • (0 : NX) = 0 ∧ n • (0 : ℤ) = 0 ∧ n • (-1 : ℤ) = -n
    simp
  rw [ite_eq_right ht]
  rcases masterFixedPointClassification X I g p hp with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨z, hz⟩
  · exact (hu ⟨y, hy⟩).elim
  · subst p
    rw [hspecial y hp]
    change n • (0 : NX) = 0 ∧ n • (0 : ℤ) = 0 ∧ n • (0 : ℤ) = 0
    simp
  · exact (ht ⟨z, hz⟩).elim

end HodgeAtoms
