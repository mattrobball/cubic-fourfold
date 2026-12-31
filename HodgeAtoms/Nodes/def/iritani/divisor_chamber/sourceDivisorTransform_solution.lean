module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_solution
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.master_input
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_restriction
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_factors
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.sourceLineNormal_data
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.sourceLine_push
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.fixedLine_integral_rank
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open AlgebraicTopology QRR

/-- The signed infinity denominator has central pole k z. -/
theorem sourceLine_den (X : SmoothProjectiveComplexVariety) :
    let FX := ComplexPoint X.over
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    let R := OrdinaryModeRing FX
    ∀ k : ℕ+, ∃ c : Subalgebra.center ℂ R,
      -masterNormalFactorX X.over k.val = localizedLambda FX -
        fixedDivisorBorelLaurentEvaluation FX c.val ∧
      (0 : R) - (k.val : R) * LaurentPolynomial.T 1 = -c.val := by
    intro FX
    let : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    let : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    intro R k
    have ht : LaurentPolynomial.T 1 ∈ Subalgebra.center ℂ R := by
      rw [Subalgebra.mem_center_iff]
      intro x
      exact (LaurentPolynomial.commute_T _ _).eq.symm
    refine ⟨(k.val : Subalgebra.center ℂ R) * ⟨_, ht⟩, ?_, ?_⟩
    · have hz := (fixedDivisorBorelLaurentEvaluation_spec FX).2.2 1
      rw [Nat.cast_one, pow_one] at hz
      change -masterNormalFactorX X.over k.val = localizedLambda FX -
        fixedDivisorBorelLaurentEvaluation FX
          (((k.val : Subalgebra.center ℂ R) : R) * LaurentPolynomial.T 1)
      rw [masterNormalFactorX_def, map_mul, show ((k.val : Subalgebra.center ℂ R) : R) = (k.val : R) from map_natCast (Subalgebra.center ℂ R).val _, map_natCast,
        hz.trans (localizedZ_def FX).symm]
      rw [Int.cast_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, zero_sub, neg_add, neg_neg, sub_eq_add_neg]
    · simp

open scoped Classical in
/-- The source transform before restoring the string exponential. -/
theorem sourceDivisorTransform_solution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let sx : Λ := (0, ![1, 0, -1])
    let st : Λ := (0, ![0, 0, 1])
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    let restriction := masterBorelRestrictionHom X.over I g
    ∀ f : D → M → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ,
      MasterEquivariantJFunction X I g frame f →
      (∀ d m, MasterBorelTangentCoefficient X I g d (f d m)) →
      ∀ (p : D → M → Polynomial (OrdinaryModeRing FX))
          (a : D → M → ℕ+ →₀ OrdinaryModeRing FX) (vx : Λ → M → OrdinaryModeRing FX),
        (∀ d m, FixedDivisorBorelPartialFractionPresentation FX
          (fun j => -masterNormalFactorX X.over j.val) (restriction (f d m)).1 (p d m) (a d m)) →
        (∀ d m (n : ℤ), vx (coord d + n • sx) m = (divisorTransform 0
          (divisorTransformPartialFractionExpansion 0 ((p d m).comp (-Polynomial.X))
            (-a d m))).coeff (-n)) →
        (∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • sx = l) → ∀ m, vx l m = 0) →
        (∀ l, l ∉ lat.2.1.2.1 → ∀ m, vx l m = 0) →
        let bulk (a : Fin N ×ₗ ℕ) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
        ∃ Q : FourierChartFactors FX Λ (Fin N ×ₗ ℕ) lat.2.1.2.1 lat.1.2.2.2 bulk,
          Q.primary 0 0 = 0 ∧ Q.regular 0 0 = 1 ∧ Q.primary sx 0 = 0 ∧
          OrdinaryFourierSolutionValue X bulk
            (masterFourierNovikovExponents X I r hr codimension g).1 (fun _ => 1)
            Q.primary Q.regular (fun l m z => (vx l m).coeff z) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  intro D M Λ lat coord sx st FX Ft
  let : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  let : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  let : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  let : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  intro restriction f hf _ p a vx hp hm hoff hsupp
  classical
  let W := masterEquivariantTarget X I
  let _ : ModObj (T).X W.over := g.action
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let aw : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let cw : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    smoothOfRelativeDimension_dim X
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap :=
    smoothOfRelativeDimension_dim X
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim X
  obtain ⟨A, hA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety W
  obtain ⟨hX, hZ, hXt, hall⟩ := fixedLocusTwistedRestriction.2 X I r hr codimension g
  haveI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  let Z := (masterCenterNormalData X I r hr codimension).1
  have iZ := ((isTorusFixedComponent_iff W Z _).mp hZ.1).1
  have iXt := ((isTorusFixedComponent_iff W (smoothCenterBlowupVariety X I r hr codimension) _).mp
    hXt.1).1
  haveI hiX : IsClosedImmersion g.infinityComponent.left :=
    ((isTorusFixedComponent_iff W X _).mp hX.1).1
  let bulk (b : Fin N ×ₗ ℕ) : ℤ := 2 - (frame.degree b.1 : ℤ) - 2 * (b.2 : ℤ)
  obtain ⟨j⟩ := masterEquivariantFrame_index_nonempty X I g frame
  letI : Nonempty (Fin N ×ₗ ℕ) := ⟨toLex (j, 0)⟩
  have hposfin : ∀ n : ℕ, {b : Fin N ×ₗ ℕ | (ofLex b).2 ≤ n}.Finite := fun n => by
    refine ((Set.finite_univ (α := Fin N)).prod (Set.finite_Iic n)).preimage
      (f := fun b : Fin N ×ₗ ℕ => ofLex b) ofLex.injective.injOn |>.subset fun b hb => ?_
    exact ⟨Set.mem_univ _, hb⟩
  obtain ⟨hf0, hodd, hmem⟩ := masterJ_line_data X I g frame f hf
  let cc : D →+ Λ := (AddMonoidHom.ofClass lat.1.2.1).comp
    ((AddMonoidHom.ofClass (masterBlowupCurveEquiv X.over I)).comp (AddSubmonoid.subtype D))
  obtain ⟨hcd, hinj⟩ := master_curve_coordinate_mem_and_injective X I r hr codimension g
  have hfib : ∀ l, {d | cc d = l}.Finite := fun _ =>
    Set.Subsingleton.finite (fun _ h _ h' => hinj (Eq.trans h (Eq.symm h')))
  have hcoord0 : ∀ d, cc d = 0 → d = 0 := fun d h => hinj (h.trans (map_zero cc).symm)
  let channel : Λ →+ ℤ :=
    -({toFun := fun l => l.2 2, map_zero' := rfl, map_add' := fun _ _ => rfl} : Λ →+ ℤ)
  have hflat : ∀ l ∈ lat.2.1.1, channel l = 0 := by
    rintro _ ⟨δ, -, rfl⟩
    change -(0 : ℤ) = 0
    exact neg_zero
  have hsx : lat.1.2.2.2 sx = 2 := by
    rw [equivariantCurveLattice_degree_apply X.over I r hr codimension _ g
      (TopologicalSpace.dim X.over.left) 0 ![1, 0, -1]]
    norm_num
  have hi : ∀ (t : ℂˣ) (x : FX), Point.continuousMap g.infinityComponent (t • x) =
      t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  let V : ({-1} : Finset ℤ) → FiniteLocallyFreeSheaf X.scheme :=
    fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit
  obtain ⟨⟨line, hV⟩, hEuler, hclass, hrd⟩ := sourceLineNormal_data X
  obtain ⟨rk, bound, hb, hrk, htop, hbound⟩ :=
    @fixedLine_integral_rank X I _ _ r hr codimension g X _ _ g.infinityComponent hiX
  have hpush := @sourceLine_push X I _ _ r hr codimension g hiX
  let push : N₁[X.over] →+ Λ := (AddMonoidHom.id _).prod 0
  have hEx : ∀ d, (masterFourierNovikovExponents X I r hr codimension g).1 d = push d.val :=
    masterFourierNovikovExponents_fst X I r hr codimension g
  obtain ⟨_, h0, hfin, hC, hev⟩ := sourceExponentFacts X I r hr codimension g
  have hw := exponentWeightSource X I r hr codimension g
  have hd := sourceLine_den X
  choose series he hpf using fun d m =>
    lineSignedExpansion FX true 0 _ _ _ _ (hp d m) hd
  rw [show (masterFourierNovikovExponents X I r hr codimension g).1 = fun d => push d.val from
    funext hEx]
  have hr0 (d : effectiveNumericalCurveClasses X.structureMap) :
      degreeOnNumericalQuotient X.over.hom
        (V ⟨-1, Finset.mem_singleton_self _⟩).det d.val = 0 := hrd d
  have hs0 : (0 : ℤ) • sx = 0 := zero_smul ℤ sx
  have H := @lineDivisorTransform_solution X W aw cw _ _ _ _ _ _ g.infinityComponent hiX Λ (Fin N ×ₗ ℕ) _ _ _ A hA (fun b : Fin N ×ₗ ℕ =>
    (ofLex b).2) hposfin lat.2.1.1 rk hrk htop cc hcd hcoord0 hfib lat.1.2.2.2 hev bulk hinj
    (-1) (Or.inl rfl) (by decide) line V hV 0 ?_ ?_ push hpush ?_ ?_ sx hsx channel
    (by change -(-1 : ℤ) = 1; norm_num) hflat lat.2.1.2.1 bound hb (toLex (j, 0)) ?_
    f hf0 hodd ?_ (@hall hiX iZ iXt A hA N frame (fun b => (ofLex b).2) hposfin f hf).1 series
    (fun d m => (p d m).comp (-Polynomial.X)) (fun d m => -a d m) ?_ vx ?_ hoff hsupp
    hi ?_ ?_ ?_ ?_
  rotate_left
  · simp only [Subalgebra.coe_zero, map_zero, sub_zero, Int.cast_neg, Int.cast_one]
    exact hEuler
  · simp only [Subalgebra.coe_zero, neg_zero]
    exact hclass.symm
  · intro d
    rw [← hEx]
    exact h0 d
  · intro l
    exact (hfin l).subset fun d hd => (hEx d).trans hd
  · change 2 - (frame.degree j : ℤ) - 2 * (0 : ℤ) ≤ bound
    omega
  · intro d m
    have hd := hmem d m
    rw [masterEffectiveOrdinaryCoordinate_degree X I r hr codimension g d,
      masterEffectiveOrdinaryCoordinate_val X I r hr codimension g d] at hd
    exact hd
  · simp only [Subalgebra.coe_zero, map_zero, Int.cast_neg, Int.cast_one]
    exact hpf
  · simp only [Subalgebra.coe_zero, map_zero]
    exact hm
  · intro d m
    have hd := he d m
    dsimp only [restriction] at hd
    rw [masterBorelRestrictionHom_apply X.over I g (f d m)] at hd
    exact hd
  · intro d
    rw [hr0, mul_zero, sub_zero, ← hEx]
    exact hw d
  · intro d
    rw [hr0, hs0, sub_zero, ← hEx]
    exact hC d
  · intro d
    have h := hbound d
    rw [hpush d] at h
    rw [hr0, mul_zero, sub_zero, ← hEx, hw, hEx]
    exact h
  · simp only [hr0, hs0, sub_zero] at H
    exact H

end HodgeAtoms
