module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Data.Int.Range
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


/-- Pullback of ordinary singular cohomology rings along a continuous map, induced degreewise
by `TopCat.singularCohomologyMap`. -/
def ordinaryCohomologyPullback.{u} {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (k : Type u) [CommRing k] (f : C(A, B)) :
    OrdinaryCohomologyRing B k →ₐ[k] OrdinaryCohomologyRing A k :=
  let OA : ℕ → Type u := fun n =>
    ((TopCat.of A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n : Type u)
  let OB : ℕ → Type u := fun n =>
    ((TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n : Type u)
  have hconstUnit : (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom f) 0).hom
        ((((TopCat.of B).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).homologyπ 0)
          ((TopCat.of B).constSingularCocycle k (𝟙 (ModuleCat.of k k)))) =
      (((TopCat.of A).singularCochainComplex (ModuleCat.of k k) k
        (ModuleCat.of k k)).homologyπ 0)
        ((TopCat.of A).constSingularCocycle k (𝟙 (ModuleCat.of k k))) :=
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle (TopCat.ofHom f) k
      (𝟙 (ModuleCat.of k k))
  DirectSum.toAlgebra k OB (fun n =>
    (DirectSum.lof k ℕ OA n).comp
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (TopCat.ofHom f) n).hom)
    (by
      change DirectSum.of OA 0 _ = DirectSum.of OA 0 _
      exact congrArg (DirectSum.of OA 0) hconstUnit)
    (fun {p q} a b => by
      change DirectSum.of OA (p + q) _ = DirectSum.of OA p _ * DirectSum.of OA q _
      rw [DirectSum.of_mul_of]
      congr 1
      exact (TopCat.singularCup_naturality (TopCat.ofHom f) k (λ_ (ModuleCat.of k k)).inv
        (λ_ (ModuleCat.of k k)).hom p q (p + q) rfl a b).symm)




end HodgeAtoms
