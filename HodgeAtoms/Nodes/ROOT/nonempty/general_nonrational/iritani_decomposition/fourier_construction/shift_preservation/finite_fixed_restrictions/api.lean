module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry BigOperators MonObj Manifold

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Unfold `MasterPureCocharacterFixedRestrictionsSpec` into its common Novikov offset factorization
and its three fixed-component shift formulas on `X`, `Z`, and `X̃`. -/
theorem masterPureCocharacterFixedRestrictionsSpec_def
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (k : ℤ) (f : localizedRationalGiventalSpace X I r hr hcodim g ω)
    (o : ambientLocalizedGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit
    let multX : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) factorX k).1.1
    let multZ : LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZNeg k *
       iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))
        factorZPos (-k)).1.1
    let multXt : LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ)) factorXt (-k)).1.1
    let input := intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f
    let output := o
    let restriction := masterBorelRestrictionHom X I g
    let x (j : ℤ) : masterOrdinaryCoordinateSubgroup N₁[X] := ⟨(0, ![j, 0, 0]), rfl⟩
    let y (j : ℤ) : masterOrdinaryCoordinateSubgroup N₁[X] := ⟨(0, ![0, j, 0]), rfl⟩
    MasterPureCocharacterFixedRestrictionsSpec X I r hr hcodim g ω k f o ↔
      (∃ h : localizedRationalGiventalSpace X I r hr hcodim g ω,
        output = TauCeti.NovikovSeries.single (x (min 0 k)) 1 *
          intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h) ∧
      ∀ d : masterOrdinaryCoordinateSubgroup N₁[X],
        (restriction (output.coeff d)).1 = multX *
          localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) k
            (restriction (input.coeff (d - x k))).1 ∧
        (restriction (output.coeff d)).2.1 = multZ *
          localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) k
            (restriction (input.coeff (d - y k))).2.1 ∧
        (restriction (output.coeff d)).2.2 = multXt *
          localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k
            (restriction (input.coeff d)).2.2 := by
  rfl

/-- Projection of the pure-cocharacter fixed-restriction specification: the Chern factor
families are homogeneous (degrees `2`, `2r`, `2`, `2`), and every ordinary coefficient of
the output restricts on the three fixed components to the multiplier times the translate
of the shifted input coefficient. -/
theorem masterPureCocharacterFixedRestrictions_spec_components
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (k : ℤ) (f : localizedRationalGiventalSpace X I r hr hcodim g ω)
    (o : ambientLocalizedGiventalSpace X I r hr hcodim g ω)
    (ho : MasterPureCocharacterFixedRestrictionsSpec X I r hr hcodim g ω k f o) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∃ (factorX : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ)
      (factorZNeg : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ)
      (factorZPos : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ)
      (factorXt : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))ˣ),
      (∀ c, (factorX c).1.1 ∈ localizedBorelLoopDegree (ComplexPoint X) ℂ 2) ∧
      (factorX = fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit) ∧
      (∀ c, (factorZNeg c).1.1 ∈ localizedBorelLoopDegree (ComplexPoint Z[X,I]) ℂ (2 * (r : ℤ))) ∧
      (factorZNeg = fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit) ∧
      (∀ c, (factorZPos c).1.1 ∈ localizedBorelLoopDegree (ComplexPoint Z[X,I]) ℂ 2) ∧
      (factorZPos = fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit) ∧
      (∀ c, (factorXt c).1.1 ∈ localizedBorelLoopDegree (ComplexPoint Bl[X,I]) ℂ 2) ∧
      (factorXt = fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit) ∧
      ∀ d : masterOrdinaryCoordinateSubgroup N₁[X],
        (masterBorelRestrictionHom X I g (o.coeff d)).1 =
          ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) factorX k).1.1) *
            localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) k
              ((masterBorelRestrictionHom X I g
                ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff
                  (d - ⟨(0, ![k, 0, 0]), rfl⟩))).1) ∧
        (masterBorelRestrictionHom X I g (o.coeff d)).2.1 =
          (((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZNeg k).1.1) *
            ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZPos (-k)).1.1)) *
            localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) k
              ((masterBorelRestrictionHom X I g
                ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff
                  (d - ⟨(0, ![0, k, 0]), rfl⟩))).2.1) ∧
        (masterBorelRestrictionHom X I g (o.coeff d)).2.2 =
          ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ)) factorXt (-k)).1.1) *
            localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k
              ((masterBorelRestrictionHom X I g
                ((intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff d)).2.2) := by
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  unfold MasterPureCocharacterFixedRestrictionsSpec at ho
  dsimp only at ho
  obtain ⟨_, hcomp⟩ := ho
  let iZ : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion iZ.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  let emb : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ⊤
      (ComplexPoint Z[X,I]) (ComplexPoint X) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map iZ)
      (closedImmersion_complexPoint_isSmoothEmbedding iZ
        (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
  have hdim : Module.finrank ℂ (Fin r → ℂ) =
      Module.finrank ℂ (Fin (TopologicalSpace.dim X.left) → ℂ) -
      Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
    have : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    have hcl : closure (closedPoints I.subscheme) = Set.univ := by
      simpa [Set.image_singleton] using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
    obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
      rw [← closure_nonempty_iff, hcl]
      exact Set.univ_nonempty
    have hzX : IsClosed ({I.subschemeι z} : Set X.left) := by
      simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
    obtain ⟨m, hmZ, hmX⟩ := hcodim z
    have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.hom) z hz
    have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.left :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.hom) (I.subschemeι z) hzX
    have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
    have hmX' : m + r = TopologicalSpace.dim X.left := Nat.cast_injective (hmX.trans hX)
    simp only [Module.finrank_fin_fun]
    omega
  letI : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceFiberBundle WithTop.top_ne_zero hdim
  letI : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    emb.normalSpaceVectorBundle WithTop.top_ne_zero hdim
  let ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ :=
    fun k => masterNormalChernClass (ComplexPoint Z[X,I]) (Fin r → ℂ)
      (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
      (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  refine ⟨fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit,
    fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit,
    fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit,
    fun c => (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit,
    ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · intro c
    have hid : ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit).1.1 =
        masterNormalFactorX X c :=
      congrArg Subtype.val (IsUnit.unit_spec ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec))
    rw [hid]
    exact masterNormalFactorX_mem_degree X c
  · intro c
    have hid : ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit).1.1 =
        masterNormalFactorZNeg (ComplexPoint Z[X,I]) r ch c :=
      congrArg Subtype.val (IsUnit.unit_spec
        ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec))
    rw [hid]
    apply masterNormalFactorZNeg_mem_degree
    intro i
    exact (masterNormalChernClass_spec (ComplexPoint Z[X,I]) (Fin r → ℂ)
      (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ).2.1
      (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  · intro c
    have hid : ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit).1.1 =
        masterNormalFactorZPos X I c :=
      congrArg Subtype.val (IsUnit.unit_spec
        ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec))
    rw [hid]
    exact masterNormalFactorZPos_mem_degree X I c
  · intro c
    have hid : ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit).1.1 =
        masterNormalFactorXt X I g c :=
      congrArg Subtype.val (IsUnit.unit_spec
        ((masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec))
    rw [hid]
    exact masterNormalFactorXt_mem_degree X I g c
  · intro d
    exact hcomp d

end HodgeAtoms
