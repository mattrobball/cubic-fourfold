module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.Completion
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.Sites.Preadditive

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
/-- A family of rational loops represents `J_W(θ)` when, in every numerical degree and bulk
monomial, its expansion at `z = ∞` is the genus-zero J-function of the geometric
equivariant pairing and descendant integrals of the master blowup. -/
@[blueprint "master_equivariant_j_function"]
def MasterEquivariantJFunction (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {N : ℕ}
    (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    (effectiveNumericalCurveClasses (W[X.over,I]).hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ) → Prop := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let h := masterBlowupStableMapTarget X I
  let Y : SmoothProjectiveComplexVariety := {
    scheme := (W[X.over,I]).left, structureMap := (W[X.over,I]).hom
    isIntegral := h.1, smooth := h.2.1, projective := h.2.2 }
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over :=
    show ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W[X.over,I] from
      Mod.scalarRestriction (character ≫ cocharacter).hom.hom W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    (inferInstance : MulAction ℂˣ (ComplexPoint W[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
    (inferInstance : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]))
  let assemble (V : SmoothProjectiveComplexVariety)
      [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over]
      [MulAction ℂˣ (ComplexPoint V.over)] [ContinuousSMul ℂˣ (ComplexPoint V.over)] :
      let F := ComplexPoint V.over
      let H := BorelCohomologyRing F ℂ
      letI : Module (Polynomial ℂ) H :=
        Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
      Module.Basis (Fin N) (Polynomial ℂ) H → (Fin N → ℕ) →
        (effectiveNumericalCurveClasses V.structureMap → ((Fin N ×ₗ ℕ) →₀ ℕ) →
          LocalizedBorelLoopCohomology F ℂ) → Prop := by
    let F := ComplexPoint V.over
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    exact fun b degree f =>
      ∃ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
          (cor : effectiveNumericalCurveClasses V.structureMap → ℕ → List H →
            Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs V B cor ∧
        let odd (a : Fin N ×ₗ ℕ) := decide (degree (ofLex a).1 % 2 = 1)
        let bulk (a : Fin N ×ₗ ℕ) : H :=
          ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
        ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m) (fun i : ℤ =>
          if i ≤ 0 then equivariantGenusZeroJFunction B 1 bulk odd cor d m (-i).toNat else 0)
  exact assemble Y frame.basis frame.degree

end HodgeAtoms
