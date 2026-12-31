module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

public noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace HodgeAtoms

/-- Singular cohomology with field coefficients of a totally disconnected space vanishes in
positive degrees: its homology vanishes by Mathlib's total-disconnectedness theorem, and
cohomology over a field is the dual of homology. -/
theorem singularCohomology_isZero_of_totallyDisconnected {k : Type} [Field k]
    (X : TopCat.{0}) [TotallyDisconnectedSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsZero (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  have hHom : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      X) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} k) n (ModuleCat.of k k) X hn
  have hSubH : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj X) :=
    ModuleCat.subsingleton_of_isZero hHom
  have hSubDual : Subsingleton (Module.Dual k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj X)) :=
    ⟨fun f g => LinearMap.ext fun x => by
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      simp [map_zero]⟩
  let e := TopCat.singularCohomologyDualEquiv (k := k) (X := X) n
  letI : Subsingleton (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
    ⟨fun a b => e.injective (Subsingleton.elim (e a) (e b))⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- Singular cohomology with field coefficients of a subsingleton space vanishes in positive
degrees. -/
theorem singularCohomology_isZero_of_subsingleton {k : Type} [Field k]
    (F : Type) [TopologicalSpace F] [Subsingleton F] {n : ℕ} (hn : n ≠ 0) :
    IsZero ((TopCat.of F).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  have hTD : TotallyDisconnectedSpace F :=
    ⟨fun t _ _ a _ b _ => Subsingleton.elim a b⟩
  exact @singularCohomology_isZero_of_totallyDisconnected k _ (TopCat.of F) hTD n hn

end HodgeAtoms
