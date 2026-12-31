module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_outside_special_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.numerical_curve_map_generators
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint
import HodgeAtoms.Nodes.«def».iritani.borel_section_pairing
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import TauCeti.AlgebraicGeometry.Curves.Smooth

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology Bundle
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "H₂" => (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

/-- An additive character on `N × ℤ³` that vanishes on `N` is determined by its values at three
vectors `(0,-1,0,1)`, `(0,0,-1,1)` and `(0,0,0,1)`. -/
theorem character_eq_of_three_values {G N : Type*} [AddCommGroup G] [AddCommGroup N]
    (e : G ≃+ N × ℤ × ℤ × ℤ) (χ : G →+ ℂ) (uX uZ uT : G)
    (hX : e uX = (0, -1, 0, 1)) (hZ : e uZ = (0, 0, -1, 1)) (hT : e uT = (0, 0, 0, 1))
    (hN : ∀ n, χ (e.symm (n, 0, 0, 0)) = 0) (n : N) (a b m : ℤ) :
    χ (e.symm (n, a, b, m)) =
      (χ uT - χ uX) * a + (χ uT - χ uZ) * b + χ uT * m := by
  have h : e.symm (n, a, b, m) =
      e.symm (n, 0, 0, 0) + (-a) • uX + (-b) • uZ + (m + a + b) • uT := by
    apply e.injective
    simp only [map_add, map_zsmul, hX, hZ, hT, e.apply_symm_apply]
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h]
  simp only [map_add, map_zsmul, hN, zsmul_eq_mul]
  push_cast
  ring

/-- Some integral class of the Borel point has pairing one with `λ`, and its image under every
fixed-point section of the master blowup has cocharacter one. -/
theorem exists_masterSection_base_class {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    ∃ σ₁ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation PUnit.{1} 2) ℂ 2 (borelLambda PUnit.{1} ℂ 2)).hom
          (integralToComplexHomology (borelApproximation PUnit.{1} 2) 2 σ₁) = 1 ∧
      ∀ (p : ComplexPoint W[X,I]) (hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
          ContinuousMap.const PUnit.{1} p (t • q) = t • ContinuousMap.const PUnit.{1} p q)
        (hβ : ((H₂).map (borelApproximationMap (ContinuousMap.const PUnit.{1} p) hp 2)).hom σ₁ ∈
          borelGeneratedCurveSubgroup W[X,I]),
        weightOnePairing g (QuotientAddGroup.mk
          ⟨((H₂).map (borelApproximationMap (ContinuousMap.const PUnit.{1} p) hp 2)).hom σ₁, hβ⟩) =
            1 := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  obtain ⟨σ₁, h₁, hσ₁⟩ := exists_borelPoint_lambda_pairing_one
  refine ⟨σ₁, h₁, fun p hp hβ => ?_⟩
  obtain ⟨_, _, _, ho, hmu, hc, h⟩ := weightOnePairing_proj g ⟨_, hβ⟩
  have hcomp := (borelApproximationMap_const_comp_singularHomology_map_id p 2 2
    hp (fun t y => Subsingleton.elim _ _)).2
  have hproj : ((H₂).map (borelApproximationMap
      (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
      (fun t y => Subsingleton.elim _ _) 2)).hom
        (((H₂).map (borelApproximationMap (ContinuousMap.const PUnit.{1} p) hp 2)).hom σ₁) = σ₁ := by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, hcomp]
    rfl
  rw [hproj] at h
  exact h.trans (hσ₁ ho hmu hc)

set_option cleanup.letToHave false in
/-- A curve in the infinity component `X` of the master blowup has numerical coordinates
`(class of the curve in X, 0, 0)`. -/
theorem masterInfinityCurve_coordinates
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] (h : C ⟶ X) :
    let XP1 : Over S := X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let hpr1 : IsProper (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))]
      infer_instance
    let phiHat := (masterBlowupCentre X I).blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    (equivariantCurveLattice ℂ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.1
        (numericalCurveClassOfMap w
          ((h ≫ g.infinityComponent).left ≫ eqToHom (masterBlowup_left X I))) =
      (numericalCurveClassOfMap X.hom h.left, 0) := by
  intro XP1 hpr1 hXP1 phiHat hphiHat w hw
  let : C.left.Over S := ⟨C.hom⟩
  have : SmoothOfRelativeDimension 1 (C.left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 C.hom)
  have : IsProper (C.left ↘ S) := inferInstanceAs (IsProper C.hom)
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
  have : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
  have : AlgebraicGeometry.IsIntegral C.left :=
    isIntegral_of_irreducibleSpace_of_isReduced C.left
  have : C.left.IsCurveOver ℂ := Scheme.IsCurveOver.of_smooth ℂ C.left
  let inf : X.left ⟶ (masterBlowupCentre X I).blowUp :=
    g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  have hinf : inf ≫ w = X.hom := by
    change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
      phiHat ≫ XP1.hom = X.hom
    rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
      ← masterBlowup_hom]
    exact Over.w g.infinityComponent
  have : IsProper inf := by
    have : IsProper (inf ≫ w) := by rw [hinf]; infer_instance
    exact IsProper.of_comp inf w
  have hpush := properNumericalCurvePushforward_numericalCurveClassOfMap_comp (K := ℂ)
    inf hinf h.left (Over.w h)
  have hleft : (h ≫ g.infinityComponent).left ≫ eqToHom (masterBlowup_left X I) =
      h.left ≫ inf := by
    rw [Over.comp_left, Category.assoc]
  rw [hleft, ← hpush]
  exact (kirwanFixedComponentCoordinates X I r hr hcodim
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1 _

set_option cleanup.letToHave false in
/-- The numerical character of a degree-two Borel class `ξ` of the master blowup, in curve
coordinates. If `ξ` restricts to `aX λ`, `aZ λ`, `aT λ` at the fixed points of the components `X`,
`Z`, `X̃`, and to zero on the ordinary fibre of `X`, then its value on `(n, a, b, m)` is
`(aT - aX) a + (aT - aZ) b + aT m`. -/
theorem masterNumericalCharacter_coordinates
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X T) W := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let restrictsAt (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)
        (p : ComplexPoint W) (c : ℂ) : Prop :=
      ∀ hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
          ContinuousMap.const PUnit.{1} p (t • q) = t • ContinuousMap.const PUnit.{1} p q,
        (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} p) hp 2).hom ξ =
          c • borelLambda PUnit.{1} ℂ 2
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) (aX aZ aT : ℂ),
      (∀ x, restrictsAt ξ (Point.continuousMap g.infinityComponent x) aX) →
      (∀ z, restrictsAt ξ (Point.continuousMap g.centerComponent z) aZ) →
      (∀ y, restrictsAt ξ (Point.continuousMap g.special y) aT) →
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap g.infinityComponent) ≫
          borelFibreInclusion (ComplexPoint W) 2) 2).hom ξ = 0 →
      ∀ d : NX × (Fin 3 → ℤ),
        masterNumericalCharacter W ξ (masterNumericalPairingKernel X I r hr hcodim g ξ)
            ((masterCurveCoordinates X I r hr hcodim g).symm
              ((MasterCurveCoordinate.finAddEquiv NX).symm d)) =
          (aT - aX) * (d.2 0 : ℤ) + (aT - aZ) * (d.2 1 : ℤ) + aT * (d.2 2 : ℤ) := by
  classical
  intro W
  let : ModObj (Grp.X T) W := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  intro NX restrictsAt ξ aX aZ aT hX hZ hT hcurve d
  have hcoord := fun β => congrFun (masterCurveCoordinates_prod X I r hr hcodim g) β
  obtain ⟨hwt, hfib, hsec, -⟩ :=
    Classical.choose_spec (master_curve_coordinate_equiv X I r hr hcodim g)
  generalize Classical.choose (master_curve_coordinate_equiv X I r hr hcodim g) = e
    at hcoord hwt hfib hsec
  have he : (masterCurveCoordinates X I r hr hcodim g).symm
      ((MasterCurveCoordinate.finAddEquiv NX).symm d) =
        e.symm (d.1, d.2 0, d.2 1, d.2 2) := by
    apply e.injective
    rw [e.apply_symm_apply, ← hcoord, Function.comp_apply, AddEquiv.apply_symm_apply,
      MasterCurveCoordinate.finAddEquiv_symm_apply, MasterCurveCoordinate.prodAddEquiv_apply]
  rw [he]
  obtain ⟨σ₁, hσ₁, hone⟩ := exists_masterSection_base_class g
  let χ := masterNumericalCharacter W ξ (masterNumericalPairingKernel X I r hr hcodim g ξ)
  -- A section through a fixed point where `ξ` restricts to `c λ` has value `c`.
  have key (p : ComplexPoint W) (hp : ∀ t : ℂˣ, t • p = p) (c : ℂ) (hc : restrictsAt ξ p c) :
      ∃ u, χ u = c ∧ e u = (0,
        if p ∈ Set.range (Point.map g.infinityComponent) then -1 else 0,
        if p ∈ Set.range (Point.map g.centerComponent) then -1 else 0, 1) := by
    obtain ⟨hβ, h1, h2, h3⟩ := hsec p hp σ₁
    have hm := (hwt _).trans (hone p (fun t _ => (hp t).symm) hβ)
    have hm' : (e (QuotientAddGroup.mk ⟨_, hβ⟩)).2.2.2 = 1 := by exact_mod_cast hm
    refine ⟨QuotientAddGroup.mk ⟨_, hβ⟩, ?_, ?_⟩
    · refine (masterNumericalCharacter_mk W ξ _ _).trans ?_
      refine (borelSection_pairing_of_point_restriction p (fun t _ => (hp t).symm) ξ c
        (hc _) σ₁).trans ?_
      rw [hσ₁, mul_one]
    · refine Prod.ext h1 (Prod.ext (h2.trans ?_) (Prod.ext (h3.trans ?_) hm'))
      · rw [hm']
      · rw [hm']
  obtain ⟨x, y, hyx, hx⟩ := masterOutsideSpecialPoint X I r hr hcodim
  have hy : (y ≫ (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ X.hom) ⟶ X)).left
      (IsLocalRing.closedPoint ℂ) ∉ Set.range I.subschemeι := by
    rw [← hyx] at hx
    exact hx
  have : AlgebraicGeometry.IsIntegral (Over.mk (I.subschemeι ≫ X.hom)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  have : Smooth (Over.mk (I.subschemeι ≫ X.hom)).hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
  obtain ⟨z⟩ := ComplexPoint.instNonemptyComplexPoint (Over.mk (I.subschemeι ≫ X.hom))
  obtain ⟨uX, hχX, huX⟩ := key (Point.continuousMap g.infinityComponent x)
    (fun t => (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp) t x).symm) aX (hX x)
  obtain ⟨uZ, hχZ, huZ⟩ := key (Point.continuousMap g.centerComponent z)
    (fun t => (masterFixedInclusion_equivariant g coprod.inr
      (iF := g.centerComponent) (by simp) t z).symm) aZ (hZ z)
  obtain ⟨uT, hχT, huT⟩ := key (Point.continuousMap g.special y)
    (fun t => (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp) t y).symm) aT (hT y)
  rw [ite_eq_left ⟨x, rfl⟩, ite_eq_right fun ⟨z', hz'⟩ => masterInfinity_ne_center g x z' hz'.symm] at huX
  rw [ite_eq_right fun ⟨x', hx'⟩ => masterInfinity_ne_center g x' z hx', ite_eq_left ⟨z, rfl⟩] at huZ
  rw [ite_eq_right fun ⟨x', hx'⟩ => masterInfinity_ne_special g x' y hx',
    ite_eq_right fun ⟨z', hz'⟩ => masterCenter_ne_special g z' y hy hz'] at huT
  -- Curves in the infinity component generate the kernel coordinates.
  have hN (n : NX) : χ (e.symm (n, 0, 0, 0)) = 0 := by
    let P : AddSubgroup NX := (χ.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl NX _))).ker
    have hP : P = ⊤ := by
      refine numericalCurveMapGenerators X P fun C hconn hsm hpr hno h => ?_
      have hc : _ = _ := masterInfinityCurve_coordinates X I r hr hcodim g C h
      have hf := hfib C (h ≫ g.infinityComponent)
      have hv : e (masterFibreCurveClass W C (h ≫ g.infinityComponent)) =
          (numericalCurveClassOfMap X.hom h.left, 0, 0, 0) := by
        have h1 := congrArg Prod.fst hc
        have h2 := congrFun (congrArg Prod.snd hc) 0
        have h3 := congrFun (congrArg Prod.snd hc) 1
        exact hf.trans (congrArg₂ Prod.mk h1 (congrArg₂ Prod.mk h2 (congrArg₂ Prod.mk h3 rfl)))
      change χ (e.symm (numericalCurveClassOfMap X.hom h.left, 0, 0, 0)) = 0
      rw [← hv, e.symm_apply_apply]
      refine (masterNumericalCharacter_mk W ξ _ _).trans ?_
      exact singularKronecker_pushforward_eq_zero (TopCat.ofHom (Point.continuousMap h))
        (TopCat.ofHom (Point.continuousMap g.infinityComponent) ≫
          borelFibreInclusion (ComplexPoint W) 2) ξ hcurve _
    have : n ∈ P := hP ▸ AddSubgroup.mem_top n
    exact this
  refine (character_eq_of_three_values e χ uX uZ uT huX huZ huT hN d.1 (d.2 0) (d.2 1)
    (d.2 2)).trans ?_
  rw [hχX, hχZ, hχT]

end HodgeAtoms
