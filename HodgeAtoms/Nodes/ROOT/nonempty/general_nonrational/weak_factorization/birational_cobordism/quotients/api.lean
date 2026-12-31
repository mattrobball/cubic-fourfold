module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients

/-!
API for `quotients`: the good-quotient and geometric-quotient predicates are the
conjunctions written in the definition, including `ClosedPointAction.openAction`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The good-quotient predicate of `quotients` is the conjunction in its definition. -/
theorem quotients_good_iff
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    (U : V.Opens)
    (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme} (q : Q ⟶ 𝐒)
    (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q) :
    (quotients v normal).2.1 U stable q pi ↔
      (let act := ClosedPointAction.openAction v U stable;
        letI := act;
        IsIntegral Q ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
          ∃ invariant : γ[𝐆,Over.mk (U.ι ≫ v)] ≫ pi = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ pi,
            IsAffineHom pi.left ∧
              IsIso (invariantFunctions (U.ι ≫ v) q act pi invariant).2.1) :=
  Iff.rfl

/-- The geometric-quotient predicate of `quotients` is the conjunction in its definition. -/
theorem quotients_geometric_iff
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    (U : V.Opens)
    (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme} (q : Q ⟶ 𝐒)
    (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q) :
    (quotients v normal).2.2.1 U stable q pi ↔
      (let act := ClosedPointAction.openAction v U stable;
        letI := act;
        IsIntegral Q ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
          ∃ invariant : γ[𝐆,Over.mk (U.ι ≫ v)] ≫ pi = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ pi,
            Topology.IsQuotientMap pi.left ∧
              (letI := ClosedPointAction.action (U.ι ≫ v);
                ∀ y : closedPoints Q, ∃ x : closedPoints U.toScheme,
                  pi.left x.val = y.val ∧
                    {z : closedPoints U.toScheme | pi.left z.val = y.val} =
                      MulAction.orbit Kˣ x) ∧
              IsIso (invariantFunctions (U.ι ≫ v) q act pi invariant).2.1) :=
  Iff.rfl

end

end HodgeAtoms
