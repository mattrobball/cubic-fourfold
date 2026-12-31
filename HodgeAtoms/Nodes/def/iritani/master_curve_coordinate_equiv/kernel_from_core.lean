module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.RingTheory.LocalRing.Basic
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_line_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_line_coordinates

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings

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

/-- Existence of the coordinate isomorphism `N_1^T(W) ≃+ N_1(X) × ℤ × ℤ × ℤ` for the
equivariant numerical curve group of the master blowup `W`, identifying:
1. the last coordinate `m` with the cocharacter pairing `weightOnePairing g`;
2. the image of every fibre curve class `f : C ⟶ W` with the ordinary numerical coordinate
   `(pr₁_* φ̂_* δ, [X] · δ, -[D̂] · δ, 0)` of `numericalCurveClassOfMap w f.left`;
3. the image of a fixed-point Borel section with cocharacter `m` has zero ordinary
   pushforward to `X`. Its two divisor coordinates are the fibre weights of `O(X_∞)`
   and `O(-D̂)` at the fixed point, each multiplied by `m`.
4. the kernel of the cocharacter coordinate `m` with the ordinary subgroup `masterOrdinarySubgroup g`. -/
@[blueprint "master_curve_coordinate_equiv_kernel_from_core"]
theorem master_curve_coordinate_equiv_kernel_from_core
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
    ∀ e : EquivariantNumericalCurveGroup W[X,I] ≃+ (NX × ℤ × ℤ × ℤ),
      (∀ β, ((e β).2.2.2 : ℂ) = weightOnePairing g β) →
      (∀ (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
          [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] (f : C ⟶ W[X,I]),
        let δ := numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I))
        e (masterFibreCurveClass W[X,I] C f) = ((c δ).1, (c δ).2 0, (c δ).2 1, 0)) →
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
            coords.2.2.1 = @ite ℤ atCenter (Classical.propDecidable atCenter) (-m) 0) →
      (∀ β, (e β).2.2.2 = 0 ↔ β ∈ masterOrdinarySubgroup g) := by
  classical
  intro NX XP1 hpr1 hXP1 phiHat hphiHat w hw c
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  intro e _ hf hs
  let O := masterOrdinarySubgroup g
  have mem (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
      [ConnectedSpace C.left] (f : C ⟶ W[X,I]) : masterFibreCurveClass W[X,I] C f ∈ O := by
    rw [show O = _ from masterOrdinarySubgroup_eq_closure g]
    exact AddSubgroup.subset_closure ⟨C, inferInstance, inferInstance, inferInstance, f, rfl⟩
  have hplane : ∀ a b : ℤ, e.symm (0, a, b, 0) ∈ O := by
    let : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
    let : IsProjective (Pline).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 _
          isClosedImmersion := inferInstance
          immersion_toBase := Category.id_comp _ }⟩⟩
    let : AlgebraicGeometry.IsIntegral (Pline).left :=
      HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    let : AlgebraicGeometry.IsNoetherian (Pline).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S)
    let model := (⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ :
      Σ G : Grp (Over S), ModObj G.X Pline)
    have line (f : (Pline).left ⟶ C[X,I].blowUp) (hbase : f ≫ w = (Pline).hom)
        (a b : ℤ) (hcoord : c (numericalCurveClassOfMap w f) = (0, ![a, b, 0])) :
        e.symm (0, a, b, 0) ∈ O := by
      let f' : Pline ⟶ W[X,I] :=
        (Over.homMk f hbase : Pline ⟶ Over.mk w) ≫ (masterBlowupIso X I).inv
      have heq : f'.left ≫ eqToHom (masterBlowup_left X I) = f := by
        dsimp only [f']
        rw [Over.comp_left]
        change (f ≫ (masterBlowupIso X I).inv.left) ≫ eqToHom (masterBlowup_left X I) = f
        rw [masterBlowupIso_inv_left, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hmap : e (masterFibreCurveClass W[X,I] Pline f') = (0, a, b, 0) := by
        have hh := hf Pline f'
        dsimp only at hh
        rw [heq, hcoord] at hh
        exact hh
      rw [← hmap, e.symm_apply_apply]
      exact mem Pline f'
    obtain ⟨z, f, h₁, h₂⟩ := blowupStrictFiberLift ℤ X I r hr hcodim model g
    have hF : e.symm (0, 1, -1, 0) ∈ O := by
      refine line f ?_ 1 (-1) (blowupStrictFiberClass ℤ X I r hr hcodim model g z f h₁ h₂).2
      change f ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = _
      rw [← Over.w (snd X Pline), ← Category.assoc, ← Category.assoc, Category.assoc f, h₂,
        Category.id_comp]
    obtain ⟨z', f', _, _, _, hX, hzero, hD⟩ :=
      exceptionalFiberLineGeometry (K := ℂ) X I r (le_trans one_le_two hr) hcodim model g
    have hE : e.symm (0, 0, 1, 0) ∈ O := by
      refine line f' ?_ 0 1
        (exceptionalFiberLineCoordinates ℤ X I r hr hcodim model g z' f' hX hzero hD)
      change f' ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = _
      rw [← Over.w (snd X Pline), ← Category.assoc, ← Category.assoc, Category.assoc f', hzero,
        Category.assoc, Over.w]
      exact Category.comp_id _
    intro a b
    have heq : ((0, a, b, 0) : NX × ℤ × ℤ × ℤ) =
        a • ((0, 1, -1, 0) : NX × ℤ × ℤ × ℤ) + (b + a) • ((0, 0, 1, 0) : NX × ℤ × ℤ × ℤ) := by
      simp
    rw [heq, map_add, map_zsmul, map_zsmul]
    exact O.add_mem (O.zsmul_mem hF _) (O.zsmul_mem hE _)
  let first : EquivariantNumericalCurveGroup W[X,I] →+ EquivariantNumericalCurveGroup W[X,I] :=
    { toFun := fun β => e.symm ((e β).1, 0, 0, 0)
      map_zero' := by simp
      map_add' := by
        intro y z
        rw [map_add e, ← map_add e.symm]
        apply congrArg e.symm
        simp }
  have hfirst : O.comap first = ⊤ := by
    apply equivariantNumericalCurveGroup_eq_top
    · intro C hC hp hconn f
      let : AlgebraicGeometry.IsNoetherian C.left := Scheme.Hom.isNoetherian_of_field C.hom
      let y := masterFibreCurveClass W[X,I] C f
      have hm : (e y).2.2.2 = 0 := congrArg (fun u => u.2.2.2) (hf C f)
      have hi : first y = y - e.symm (0, (e y).2.1, (e y).2.2.1, 0) := by
        apply e.injective
        change e (e.symm _) = _
        rw [e.apply_symm_apply, map_sub, e.apply_symm_apply]
        simp [Prod.ext_iff, hm]
      change first y ∈ O
      rw [hi]
      exact O.sub_mem (mem C f) (hplane _ _)
    · intro p hp σ sec β hβ
      obtain ⟨hβ', hh, _⟩ := hs p hp σ
      change e.symm ((e (QuotientAddGroup.mk ⟨β, hβ⟩)).1, 0, 0, 0) ∈ O
      rw [show (e (QuotientAddGroup.mk ⟨β, hβ⟩)).1 = 0 from hh]
      exact (map_zero e.symm).symm ▸ O.zero_mem
  intro β
  constructor
  · intro hβ
    have hmem : first β ∈ O := show β ∈ O.comap first by rw [hfirst]; trivial
    have heq : β = first β + e.symm (0, (e β).2.1, (e β).2.2.1, 0) := by
      apply e.injective
      rw [map_add, e.apply_symm_apply]
      change e β = e (e.symm _) + _
      rw [e.apply_symm_apply]
      simp [Prod.ext_iff, hβ]
    exact heq.symm ▸ O.add_mem hmem (hplane _ _)
  · rw [masterOrdinarySubgroup_eq_closure]
    intro hβ
    induction hβ using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨C, hC, hp, hconn, f, rfl⟩ := hy
      let : AlgebraicGeometry.IsNoetherian C.left := Scheme.Hom.isNoetherian_of_field C.hom
      exact congrArg (fun u => u.2.2.2) (hf C f)
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | neg a _ ha => simp [ha]

end HodgeAtoms
