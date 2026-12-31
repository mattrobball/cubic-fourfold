module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership
public import Mathlib.Data.PNat.Equiv
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.fixed_divisor_factorizations.actual_fourier_parameters
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.membership
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.lattice
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The fixed-divisor discrete Fourier transforms of `z J_W(θ)`, for `J_W(θ) = M_W(θ) 1`,
factor through the ordinary fundamental solutions of `X` and its blowup `X̃` in the two
chambers, with the stated normalizations at `θ = 0`; the scaled transforms are the
corresponding ruling points `z M_Y(τ) v_Y` on the ordinary genus-zero Givental cones. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.fixed_divisor_factorizations"]
theorem fixedDivisorFactorizations (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      letI : NeZero N := ⟨fun h => Fin.elim0 (h ▸ one)⟩
      let enumerate : J ≃ {a : ℕ // 0 < a} :=
        (Equiv.prodComm (Fin N) ℕ).trans
          ((Nat.divModEquiv N).symm.trans Equiv.pnatEquivNat.symm)
      let bulkDegree (a : J) : ℕ := degree a.1 + 2 * a.2
      ∃ P : MasterFourierParameterSpace X I r hr codimension g (bulk degree),
        let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
        let QW := lat.2.1.1
        let CX := lat.2.1.2.1
        let Ct := lat.2.1.2.2
        let Xt := smoothCenterBlowupVariety X I r hr codimension
        let ex := masterFourierNovikovExponents X I r hr codimension g
        (∀ l : N₁[X.over] × (Fin 3 → ℤ),
          (l ∈ CX ∧ l - (0, ![0, -1, 1]) ∉ CX ∧ ∀ d ∈ QW, d ≠ 0 → l - d ∉ CX) →
            P.source.primary l 0 = (if l = (0, ![1, 0, -1]) then 1 else 0) ∧
            P.source.regular l 0 = (if l = 0 then 1 else 0)) ∧
        (∀ l : N₁[X.over] × (Fin 3 → ℤ),
          (l ∈ Ct ∧ l - (0, ![0, 1, -1]) ∉ Ct ∧ ∀ d ∈ QW, d ≠ 0 → l - d ∉ Ct) →
            P.blowup.primary l 0 = (if l = (0, ![0, 0, 1]) then 1 else 0) ∧
            P.blowup.regular l 0 = (if l = 0 then 1 else 0)) ∧
        ∀ f, MasterFourierDressedSeries X I g N b degree
              (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : A) else 0) f →
          ∃ bx bt,
          let restriction := masterBorelRestrictionHom X.over I g
          FixedDivisorFourierImage FX
              (fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
              (0, ![-1, 0, 1]) true 0
            (masterNormalFactorX X.over) (fun d m => (restriction (f d m)).1) bx ∧
          (∃ exceptional : Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ)),
            exceptional.val =
              LaurentPolynomial.C (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) ∧
            FixedDivisorFourierImage Ft
                (fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
                (0, ![0, 0, 1]) false exceptional
              (masterNormalFactorXt X.over I g) (fun d m => (restriction (f d m)).2.2) bt) ∧
          OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
            P.source.primary P.source.regular bx ∧
          OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
            P.blowup.primary P.blowup.regular bt ∧
          OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
            P.source.primary (fun l m => Polynomial.X * P.source.regular l m)
            (fun l m n => bx l m (n - 1)) ∧
          OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
            P.blowup.primary (fun l m => Polynomial.X * P.blowup.regular l m)
            (fun l m n => bt l m (n - 1)) ∧
          ChamberGiventalMembership X CX lat.1.2.2.2 enumerate bulkDegree ex.1
            P.source.primary P.source.regular (fun l m n => bx l m (n - 1)) ∧
          ChamberGiventalMembership Xt Ct lat.1.2.2.2 enumerate bulkDegree ex.2.1
            P.blowup.primary P.blowup.regular (fun l m n => bt l m (n - 1)) := by
  classical
  dsimp only
  intro b one degree hb hdegree
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨src, blw,
    ⟨f0, bx0, bt0, hf0, hfixX, hfixT, hsolX0, hsolT0⟩, hX0, ht0⟩ :=
    actualFourierParameters X I r hr codimension g N b one degree hb hdegree
  let bulk (degree : Fin N → ℕ) (a : Fin N ×ₗ ℕ) : ℤ :=
    2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let P : MasterFourierParameterSpace X I r hr codimension g (bulk degree) :=
    { source := src
      blowup := blw
      center := fun _ =>
        { primary := fun _ _ => 0
          regular := fun _ _ => 0
          support := by intro d m h; exact ⟨rfl, rfl⟩
          primary_degree := by intro d m n hn; simp at hn
          regular_degree := by intro d m k n hn; simp at hn } }
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let ex := masterFourierNovikovExponents X I r hr codimension g
  letI : NeZero N := ⟨fun h => Fin.elim0 (h ▸ one)⟩
  let enumerate : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a} :=
    (Equiv.prodComm (Fin N) ℕ).trans
      ((Nat.divModEquiv N).symm.trans Equiv.pnatEquivNat.symm)
  let d := fun a : Fin N ×ₗ ℕ => degree a.1 + 2 * a.2
  have hd : bulk degree = fun a => 2 - (d a : ℤ) := by
    funext a
    simp only [bulk,d,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  obtain ⟨w,hw,hi,t,ht,hj⟩ := BlowupCoefficientRings.blowupInteriorDualWeights_exists
    ℂ X.over I r hr codimension _ g
  obtain ⟨hCX,hCt⟩ := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  have hbX := chamber_origin_boundary _ _ _ _ hCX w hw
  have hbt := chamber_origin_boundary _ _ _ _ hCt t ht
  have hX := hX0 0 ⟨lat.2.1.2.1.zero_mem,
    hbX _ (.inr (.inr rfl)) (fun h =>
      one_ne_zero (α := ℤ) (congrFun (congrArg Prod.snd h) 2)),
    fun x hx => hbX x (.inl hx)⟩
  have hT := ht0 0 ⟨lat.2.1.2.2.zero_mem,
    hbt _ (.inr (.inl rfl)) (fun h =>
      one_ne_zero (α := ℤ) (congrFun (congrArg Prod.snd h) 1)),
    fun x hx => hbt x (.inl hx)⟩
  have hx0 : src.primary 0 0 = 0 ∧ src.regular 0 0 = 1 := by
    have h := hX
    simp at h
    obtain ⟨h1, h2⟩ := h
    split_ifs at h1 with h0
    · exact absurd (congrFun (congrArg Prod.snd h0) 0 : (0 : ℤ) = 1) zero_ne_one
    · exact ⟨h1, h2⟩
  have hy0 : blw.primary 0 0 = 0 ∧ blw.regular 0 0 = 1 := by
    have h := hT
    simp at h
    obtain ⟨h1, h2⟩ := h
    split_ifs at h1 with h0
    · exact absurd (congrFun (congrArg Prod.snd h0) 2 : (0 : ℤ) = 1) zero_ne_one
    · exact ⟨h1, h2⟩
  obtain ⟨⟨jX,hinX,hjX⟩,⟨jt,hint,hjt⟩⟩ :=
    masterFourierNovikovExponents_embeddings X I r hr codimension g
  obtain ⟨hmX,hmt,_⟩ := masterFourierNovikovExponents_mem_cones X I r hr codimension g
  have hev := equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g
  have hamp : ∃ H : InvertibleSheaf X.over.left, IsAmple X.over.left H := by
    let : X.over.left.Over S := ⟨X.over.hom⟩
    let : IsGrothendieckProjective (X.over.left ↘ S) := projectiveToGrothendieckProjective X.over.hom
    exact projectiveHasAmpleInvertibleSheaf ℂ X.over.left
  obtain ⟨H,hH⟩ := hamp
  refine ⟨P, ?_, ?_, ?_⟩
  · exact hX0
  · exact ht0
  · intro f hf
    have hfeq : f = f0 := masterFourierDressedSeries_unique X I g N b degree _ f f0 hf hf0
    rw [hfeq]
    refine ⟨bx0, bt0, hfixX, hfixT, hsolX0, hsolT0, ?_, ?_, ?_, ?_⟩
    · exact ordinaryFourierSolutionValue_X_mul X (bulkDegree := bulk degree)
        (exponent := (masterFourierNovikovExponents X I r hr codimension g).1)
        (character := fun _ => 1) (τ := src.primary) hsolX0
    · exact ordinaryFourierSolutionValue_X_mul (smoothCenterBlowupVariety X I r hr codimension)
        (bulkDegree := bulk degree)
        (exponent := (masterFourierNovikovExponents X I r hr codimension g).2.1)
        (character := fun _ => 1) (τ := blw.primary) hsolT0
    · exact chamber_membership_of_solution X lat.2.1.2.1 lat.1.2.2.2 enumerate d ex.1
        hmX jX hinX hjX (masterFourierNovikovExponents_source_degree X I r hr codimension g)
        (fun c => hev c.val) ⟨w,hw,hi⟩ (finite_curve_chamber_sublevel X.over H hH _)
        (bulk degree) hd src hx0.1 hx0.2 hsolX0
    · exact chamber_membership_of_solution (smoothCenterBlowupVariety X I r hr codimension)
        lat.2.1.2.2 lat.1.2.2.2 enumerate d ex.2.1 hmt jt hint hjt
        (masterFourierNovikovExponents_blowup_degree X I r hr codimension g)
        (fun c => hev c.val) ⟨t,ht,hj⟩ (finite_curve_chamber_sublevel X.over H hH _)
        (bulk degree) hd blw hy0.1 hy0.2 hsolT0
end HodgeAtoms
