module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.iritani_chern_multiplier_from_cutoff
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Topology.Instances.ENat
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import TauCeti.CategoryTheory.Comma.Over

@[expose] public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The proposition packaging the four finite cancellations for the normal
factors of the master blowup, specialized to ℂ because the master blowup
data, complex points and localized Borel loop rings here are Iritani's
complex objects (see the node file). For the cutoff `-m` and the signed
shift `q`, under `-m ≤ min 0 q ∧ -m ≤ min 0 (-q)`, the `X` and center
negative-weight factors use shift `q`, while the center positive-weight
and strict-transform factors use shift `-q`. Consumed by
`iritaniShiftPreservation`; proved factorwise by
`masterNormalChernFiniteProductCancellation`. -/
@[no_expose, blueprint "master_normal_chern_finite_cancellation_spec"]
def MasterNormalChernFiniteProductCancellationSpec
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (q m : ℤ) (_hm : -m ≤ min 0 q ∧ -m ≤ min 0 (-q)) : Prop :=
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
    -- For a factor `factor : ℤ → Rˣ` and a signed shift `s`, `cancels factor s`
    -- is the identity `(∏ c ∈ Finset.Icc (-m) 0, factor c) /
    -- (∏ c ∈ Finset.Icc (-m) s, factor c) = iritaniChernMultiplier factor s`
    -- in units of `R`. It is kept abstract over `R` because the four center
    -- rings below carry their `CommMonoid` instance only through it.
    let cancels {R : Type} [CommMonoid R] (factor : ℤ → Rˣ) (s : ℤ) :=
      (∏ c ∈ Finset.Icc (-m) 0, factor c) / (∏ c ∈ Finset.Icc (-m) s, factor c) =
        iritaniChernMultiplier factor s
    -- X (infinity) component, weight -1, shift q, center over X(ℂ).
    cancels (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) factorX q ∧
    -- Center Z, negative weight, shift q, center over Z(ℂ).
    cancels (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZNeg q ∧
    -- Center Z, positive weight, shift -q, center over Z(ℂ).
    cancels (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZPos (-q) ∧
    -- Strict transform X̃, weight +1, shift -q, center over X̃(ℂ).
    cancels (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ)) factorXt (-q)

/-- On the master blowup the common finite cutoff cancels in each of the
four central normal factors for the three fixed components. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.finite_product_cancellation"]
theorem masterNormalChernFiniteProductCancellation
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (q m : ℤ) (hm : -m ≤ min 0 q ∧ -m ≤ min 0 (-q)) :
    MasterNormalChernFiniteProductCancellationSpec X I r hr hcodim g q m hm := by
  unfold MasterNormalChernFiniteProductCancellationSpec
  exact ⟨iritaniChernMultiplierFromCutoff _ q m hm.1,
    iritaniChernMultiplierFromCutoff _ q m hm.1,
    iritaniChernMultiplierFromCutoff _ (-q) m hm.2,
    iritaniChernMultiplierFromCutoff _ (-q) m hm.2⟩

end HodgeAtoms
