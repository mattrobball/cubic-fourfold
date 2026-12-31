module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals
import StacksFrontier.AlgebraicGeometry.FormsTrace.RelativeSections
import StacksFrontier.RingTheory.Kaehler.FormsTransport
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.fittingIdeal_stacks_eq_tauCeti

/-! # The Stacks relative singular ideal equals Tau Ceti's singular locus -/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- For a scheme `X` over `Spec R` whose structure morphism is syntomic of relative
dimension one, the Stacks relative singular ideal of the structure morphism equals
Tau Ceti's singular locus `Sing(X/R)`: both are cut out by the first Fitting ideal of
the sheaf of relative differentials, identified over affine opens. -/
@[blueprint "def.stack_layer.users.degree_substack.relativeSingularIdeal_eq_singularLocus"]
theorem relativeSingularIdeal_eq_singularLocus (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    Stacks.AlgebraicGeometry.relativeSingularIdeal (X ↘ Spec (.of R)) =
      X.singularLocus R := by
  classical
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext
  funext U
  have hUle : U.val ≤ (TopologicalSpace.Opens.map (X ↘ Spec (.of R)).base).obj ⊤ := by
    simp
  letI : Algebra Γ(Spec (.of R), ⊤) Γ(X, U.val) :=
    ((X ↘ Spec (.of R)).appLE ⊤ U.val hUle).hom.toAlgebra
  letI : Algebra R Γ(X, U.val) :=
    ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let eStack := Stacks.AlgebraicGeometry.Scheme.relativeDifferentialsSectionsEquiv
    (X ↘ Spec (.of R)) U.property (AlgebraicGeometry.isAffineOpen_top _) hUle
  let eTau := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U
  let b : Γ(Spec (.of R), ⊤) ≃+* R :=
    RingEquiv.ofBijective (AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).hom.hom
      (ConcreteCategory.bijective_of_isIso
        (AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).hom)
  have hb : ∀ l : Γ(Spec (.of R), ⊤),
      algebraMap Γ(Spec (.of R), ⊤) Γ(X, U.val) l =
        algebraMap R Γ(X, U.val) (b l) := by
    intro l
    rw [RingHom.algebraMap_toAlgebra,
      AlgebraicGeometry.Scheme.algebraMap_eq_baseRingToStructurePresheaf_app]
    have h6 := ConcreteCategory.congr_hom
      (AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_eq_appLE (R := R) (X := X)
        U.val) (b l)
    simp only [CommRingCat.comp_apply] at h6
    rw [h6]
    simp [b]
  let eBase := Stacks.Root.KaehlerDifferential.baseEquiv b hb
  let e := eStack.trans (eBase.trans eTau)
  haveI : Module.Finite Γ(X, U.val) Γ(X.relativeDifferentials R, U.val) := inferInstance
  haveI : Module.Finite Γ(X, U.val)
      Γ(Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (X ↘ Spec (.of R)), U.val) :=
    Module.Finite.equiv e.symm
  haveI : Module.Finite Γ(X, U.val) Ω[Γ(X, U.val)⁄R] :=
    Module.Finite.equiv eTau.symm
  have hL : (Stacks.AlgebraicGeometry.relativeSingularIdeal (X ↘ Spec (.of R))).ideal U =
      TauCeti.fittingIdeal Γ(X, U.val)
        Γ(Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (X ↘ Spec (.of R)), U.val) 1 := by
    show (Stacks.AlgebraicGeometry.fittingIdeal
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (X ↘ Spec (.of R))) 1).ideal U = _
    rw [Stacks.AlgebraicGeometry.fittingIdeal_ideal]
    exact HodgeAtoms.Stack.fittingIdeal_stacks_eq_tauCeti 1
  have hR : (X.singularLocus R).ideal U =
      TauCeti.fittingIdeal Γ(X, U.val) Γ(X.relativeDifferentials R, U.val) 1 := by
    rw [AlgebraicGeometry.Scheme.singularLocus_ideal]
    exact TauCeti.fittingIdeal_congr eTau 1
  rw [hL, hR, TauCeti.fittingIdeal_congr e 1]

end HodgeAtoms.Stack
