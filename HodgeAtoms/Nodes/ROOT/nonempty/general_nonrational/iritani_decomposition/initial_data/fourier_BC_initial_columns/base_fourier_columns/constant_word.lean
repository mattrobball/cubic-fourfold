module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.constant_slice

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- Let `v` be a homogeneous equivariant class whose restriction to the component at infinity is an
ordinary class `φ`. The base projection of the lifted word on `v` has, in the `a`-exponents below
the ramification index, the single coefficient `φ` at exponent zero. -/
@[blueprint "base_fourier_columns_constant_word"]
theorem baseFourierColumns_constant_word
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let b := frame.basis
    let degree := frame.degree
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let V := masterOrdinaryCoordinateSubgroup N₁[X.over] →
      (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ
    let Filtration := Σ' (carrier : ℤ → Submodule ℂ V)
      (levels : ∀ w, ℕ → Submodule ℂ (carrier w)), ∀ w, Antitone (levels w)
    let ProjectionMaps (G : Filtration) := FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight degree)) r
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
    let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
      TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    ∀ (one : Fin N), frame.basis one = 1 →
      ∀ P : MasterFourierParameterSpace X I r hr codimension g
        (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)),
        GeometricFourierUnitFactorization X I r hr codimension g N
          frame.basis one frame.degree P →
      ∀ maps : ProjectionMaps G,
        CompletedFourierProjections X I r hr codimension g ampleW h N b degree P maps →
        ∀ word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d,
          (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
            ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
              let p (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
                if δ = 0 ∧ m = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
          ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) (φ : HX),
            (masterBorelRestriction (R := ℂ) X.over I g (DirectSum.of
              (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v)).1 =
              ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) φ →
            ∀ k : ℤ, k < (s : ℤ) →
              (maps.base d (embed d (word d v))).val (0, k) 0 =
                if k = 0 then Polynomial.C φ else 0 := by
  dsimp only
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro one hone P hP maps hmaps word hword d v φ hφ k hk
  obtain ⟨R, hR, hw⟩ := hword d v
  obtain ⟨-, -, bx, bt, cz, vx, _vt, _uz, hImg, -, hvx, -, hX, -, -, hRe⟩ :=
    completedFourierProjections_input_data X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps d _ R hR
  obtain ⟨hv0, -, hReX, -⟩ := hRe 0 0
  have hspos := ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  -- the image and the solution at exponent zero
  have hbx := masterFourierImages_source_zero_exponent X I r hr codimension g _ bx bt cz hImg 0 φ
    ((congrArg (fun y => (masterBorelRestrictionHom X.over I g y).1)
      (masterFourierHomogeneousInput_constant_slice X I r hr codimension g ampleW frame d _ R
        hR)).trans (masterBorelRestrictionHom_constant_infinity X I g _ φ hφ))
  have hcone := masterFourierNovikovExponents_mem_cones X I r hr codimension g
  have hprim := (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
    frame.basis one frame.degree frame.homogeneous P hP).1
  have hvx0 : vx 0 0 = Polynomial.C φ := by
    refine Polynomial.ext fun p => ?_
    have hp := ordinaryFourierSolutionValue_zero_exponent X _ _
      (masterSourceCone_add_eq_zero X I r hr codimension g ampleW) _ hcone.1
      ((masterFourierNovikovExponents_fst_apply X I r hr codimension g 0).trans rfl)
      (fun e he => Subtype.ext (congrArg Prod.fst
        ((masterFourierNovikovExponents_fst_apply X I r hr codimension g e).symm.trans he)))
      (fun _ => 1) rfl P.source.primary (fun l m hl => (P.source.support l m (Or.inl hl)).1) hprim
      vx (fun l m hl => (hvx l m hl).1) bx hX p
    rw [← hp, hbx, Polynomial.coeff_C]
    simp only [Nat.cast_eq_zero]
  -- transport the evaluated coefficient to the weight of the word
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
  let read (w : ℤ) (x : G.1 w) := (maps.base w (TauCeti.ModuleTower.toLimQuotients (R := ℂ)
    (M := G.1 w) (G.2.1 w) (G.2.2 w) x)).val (0, k) 0
  have read_congr {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w') (hxy : x.val = y.val) :
      read w x = read w' y := by
    subst w'
    exact congrArg (read w) (Subtype.ext hxy)
  have hxe : masterShiftedFourierWord X I r hr codimension g ampleW
      ((0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
      (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) R = (word d v).val := by
    rw [show (0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0
      from zero_nsmul _, show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 by simp]
    exact hw.symm
  have hread := read_congr (by simp) ⟨_, hv0⟩ (word d v) hxe
  with_reducible refine hread.symm.trans ?_
  have hδ : ∀ l : N₁[X.over] × (Fin 3 → ℤ),
      l + ((0 : ℕ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
        (0 : ℕ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))) = l := by
    intro l
    rw [zero_nsmul, zero_nsmul, add_zero, add_zero]
  by_cases hk0 : k = 0
  · have hinj := blowupSubstitution_pair_injective (A := N₁[X.over])
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr)) (by exact_mod_cast hspos.ne')
    have hval := fourierCoefficientReindex_apply_of_injective hReX
      (fun l₁ l₂ he => by
        dsimp only at he
        rw [hδ, hδ] at he
        exact hinj he) 0 0
    dsimp only at hval
    rw [hδ, map_zero, map_zero, hvx0] at hval
    rw [ite_eq_left hk0]
    subst hk0
    exact hval
  · rw [ite_eq_right hk0]
    refine fourierCoefficientReindex_eq_zero hReX (0, k) 0 fun l hl => ?_
    dsimp only at hl
    rw [hδ] at hl
    by_cases hlC : l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1
    · have hl0 := masterSourceCone_eq_zero_of_substitution X I r hr codimension g ampleW _ l hlC
        (congrArg Prod.fst hl) ((congrArg Prod.snd hl).trans_lt hk)
      rw [hl0, map_zero, map_zero] at hl
      exact absurd (congrArg Prod.snd hl).symm hk0
    · exact (hvx l 0 hlC).1

end HodgeAtoms
