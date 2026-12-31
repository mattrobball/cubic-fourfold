module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.«def».iritani.master_ordinary_curve_coord_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Kbase[" K "]" => Spec (CommRingCat.of K)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "PlineK[" K "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) Kbase[K])
local notation "Cₖ[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The ordinary numerical curve subgroup `L₀ = {v ∈ N₁(X) × ℤ³ | v₂ = 0}` inside the master
curve coordinate lattice. -/
def masterOrdinaryCoordinateSubgroup (N1 : Type*) [AddCommGroup N1] :
    AddSubgroup (N1 × (Fin 3 → ℤ)) :=
  (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2).comp
    (AddMonoidHom.snd N1 (Fin 3 → ℤ))).ker)

/-- The ample-curve energy homomorphism of the chosen ample real divisor class on the ordinary
numerical curve subgroup of the master blowup, transported through its numerical curve coordinate
isomorphism. Over an arbitrary field this requires surjectivity onto the ordinary subgroup. -/
@[no_expose] def masterOrdinaryEnergy
    {K : Type} [Field K]
    (X : Over Kbase[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over Kbase[K]), ModObj G.X PlineK[K]}
    (g : degenerationGeometry X I model)
    (hcoord_surj : let lat := equivariantCurveLattice (K := K) ℝ X I r hr hcodim model g
      ∀ v : N₁[X] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, lat.1.2.1 δ = v)
    (ω : AmpleRealDivisorClass Cₖ[X,I].blowUp) :
    masterOrdinaryCoordinateSubgroup N₁[X] →+ ℝ := by
  let XP1 : Over Kbase[K] := X ⊗ PlineK[K]
  have hpr1 : IsProper (fst X PlineK[K]).left := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) Kbase[K]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X PlineK[K])]
    infer_instance
  let phiHat := Cₖ[X,I].blowUpπ
  have hphiHat : IsProper phiHat := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let NW := oneCycleGroup Cₖ[X,I].blowUp ⧸
    (⨅ L : InvertibleSheaf Cₖ[X,I].blowUp, (oneCyclePairing w L).ker)
  let lat := equivariantCurveLattice (K := K) ℝ X I r hr hcodim model g
  let coord : NW →+ N₁[X] × (Fin 3 → ℤ) := lat.1.2.1
  have hcoord_inj : Function.Injective coord :=
    blowupCurveCoordinate_injective (K := K) ℝ X I r hr hcodim model g
  let coordL0 : NW →+ masterOrdinaryCoordinateSubgroup N₁[X] :=
    coord.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X]) (fun δ => rfl)
  have hbij : Function.Bijective coordL0 := by
    refine ⟨fun a b hab => hcoord_inj (congrArg Subtype.val hab), fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨δ, hδ⟩ := hcoord_surj v hv
    exact ⟨δ, Subtype.ext hδ⟩
  let e : NW ≃+ masterOrdinaryCoordinateSubgroup N₁[X] := AddEquiv.ofBijective coordL0 hbij
  exact (ampleCurveEnergy w ω).comp e.symm.toAddMonoidHom

/-- The inclusion of the actual effective curve monoid `Q_W` into the ordinary numerical curve
subgroup `L₀`. -/
@[no_expose] def masterEffectiveToOrdinary
    {K : Type} [Field K]
    (X : Over Kbase[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over Kbase[K]), ModObj G.X PlineK[K]}
    (g : degenerationGeometry X I model) :
    (equivariantCurveLattice (K := K) K X I r hr hcodim model g).2.1.1 →+
      masterOrdinaryCoordinateSubgroup N₁[X] :=
  AddSubmonoid.inclusion
    (by
      intro q hq
      rcases hq with ⟨δ, _, hδ⟩
      change q.2 2 = 0
      rw [← hδ]
      rfl :
      (equivariantCurveLattice (K := K) K X I r hr hcodim model g).2.1.1 ≤
        (masterOrdinaryCoordinateSubgroup N₁[X]).toAddSubmonoid)

/-- The ample-curve energy homomorphism of the chosen ample real divisor class restricted to the
actual effective curve monoid `Q_W` of the master blowup `W`. Over an arbitrary field this requires
surjectivity of the numerical curve coordinate homomorphism onto the ordinary subgroup. -/
@[no_expose] def masterEffectiveEnergy
    {K : Type} [Field K]
    (X : Over Kbase[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over Kbase[K]), ModObj G.X PlineK[K]}
    (g : degenerationGeometry X I model)
    (hcoord_surj : let lat := equivariantCurveLattice (K := K) ℝ X I r hr hcodim model g
      ∀ v : N₁[X] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, lat.1.2.1 δ = v)
    (ω : AmpleRealDivisorClass Cₖ[X,I].blowUp) :
    (equivariantCurveLattice (K := K) K X I r hr hcodim model g).2.1.1 →+ ℝ :=
  (masterOrdinaryEnergy X I r hr hcodim g hcoord_surj ω).comp
    (masterEffectiveToOrdinary X I r hr hcodim g)

/-- The master effective energy of an exponent in `QW` is the master ordinary
energy of the same exponent viewed in the ordinary coordinate subgroup. -/
theorem masterEffectiveEnergy_eq_masterOrdinaryEnergy
    {K : Type} [Field K]
    (X : Over Kbase[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over Kbase[K]), ModObj G.X PlineK[K]}
    (g : degenerationGeometry X I model)
    (hcoord_surj : let lat := equivariantCurveLattice (K := K) ℝ X I r hr hcodim model g
      ∀ v : N₁[X] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, lat.1.2.1 δ = v)
    (ω : AmpleRealDivisorClass Cₖ[X,I].blowUp)
    (β : (equivariantCurveLattice (K := K) K X I r hr hcodim model g).2.1.1) :
    masterEffectiveEnergy X I r hr hcodim g hcoord_surj ω β =
      masterOrdinaryEnergy X I r hr hcodim g hcoord_surj ω
        (masterEffectiveToOrdinary X I r hr hcodim g β) := by rfl

/-- The inclusion of `QW` into the ordinary coordinate subgroup is the subtype
inclusion on underlying exponents. -/
theorem masterEffectiveToOrdinary_val
    {K : Type} [Field K]
    (X : Over Kbase[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over Kbase[K]), ModObj G.X PlineK[K]}
    (g : degenerationGeometry X I model)
    (β : (equivariantCurveLattice (K := K) K X I r hr hcodim model g).2.1.1) :
    ((masterEffectiveToOrdinary X I r hr hcodim g β) :
      N₁[X] × (Fin 3 → ℤ)) = β.val := by rfl

/-- The localized rational Givental space `H_W^rat = H^*_{T×ℂˣ}(W)_loc[[Q_W]]` of the master blowup
`W = Bl_{Z × {0}}(X × ℙ¹)` with its lifted `T = ℂˣ`-action, where localization inverts every nonzero
homogeneous polynomial in `λ` and `z`, and `Q_W` is the actual effective numerical Novikov monoid
of `W`. Completion is degreewise for the sum of localized cohomological degree and numerical
curve degree, using the energy of the supplied ample real divisor class `ω` on each
homogeneous piece. -/
@[no_expose, blueprint "def.iritani.localized_rational_givental_space"]
def localizedRationalGiventalSpace
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp) :
    RingCat :=
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let lattice := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let energy := masterEffectiveEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
    ω
  let grading := localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ
  let curveDegree := lattice.1.2.2.2.comp lattice.2.1.1.subtype
  @RingCat.of _ (totalDegreeNovikovCompletionRing energy grading curveDegree)

/-- Sum the homogeneous pieces in the ample-energy completion before any change of
the exponent monoid. -/
@[no_expose] def localizedRationalGiventalToSeries
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp) :=
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let lattice := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let energy := masterEffectiveEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
    ω
  let sum := totalDegreeNovikovToSeries energy (localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ)
    (lattice.1.2.2.2.comp lattice.2.1.1.subtype)
  show localizedRationalGiventalSpace X I r hr hcodim g ω →+*
      TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ)
        lattice.2.1.1 energy from by
    delta localizedRationalGiventalSpace
    with_reducible exact sum


/-- The map from the localized rational Givental space to the ambient Laurent-Novikov space.
Both energies use the supplied ample real divisor class `ω`.
Sum the homogeneous pieces and push the resulting series forward along
`masterEffectiveToOrdinary`, extending by zero outside the effective monoid. -/
@[no_expose] def intoAmbientLocalizedGiventalSpace
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp) :=
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let hcoord := masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g
  let lattice := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let energy := masterEffectiveEnergy X I r hr hcodim g hcoord ω
  let ambientEnergy := masterOrdinaryEnergy X I r hr hcodim g hcoord ω
  let R := LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ
  let push : TauCeti.NovikovSeries R lattice.2.1.1 energy →+*
      TauCeti.NovikovSeries R (masterOrdinaryCoordinateSubgroup N₁[X]) ambientEnergy :=
    TauCeti.NovikovSeries.mapRingHom (RingHom.id R)
      (masterEffectiveToOrdinary X I r hr hcodim g)
      ⟨1, one_pos, fun _ => by rw [one_mul]; rfl⟩
  let restrict := totalDegreeNovikovRestrict
    («S» := TauCeti.NovikovSeries R (masterOrdinaryCoordinateSubgroup N₁[X]) ambientEnergy)
    energy (localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ)
    (lattice.1.2.2.2.comp lattice.2.1.1.subtype) push
  show localizedRationalGiventalSpace X I r hr hcodim g ω →+*
      TauCeti.NovikovSeries R (masterOrdinaryCoordinateSubgroup N₁[X]) ambientEnergy from by
    delta localizedRationalGiventalSpace
    with_reducible exact restrict

end HodgeAtoms
