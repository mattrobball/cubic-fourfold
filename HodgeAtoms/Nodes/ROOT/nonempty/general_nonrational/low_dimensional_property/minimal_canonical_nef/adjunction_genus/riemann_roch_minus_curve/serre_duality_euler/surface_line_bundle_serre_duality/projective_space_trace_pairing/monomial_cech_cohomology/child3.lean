module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_laurent_cech_comparisonChild1
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For `N : ℕ` and `k : ℤ`, let `A = MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ`, let
`F = Proj.twistingSheaf A k` be the twisting sheaf `𝒪(k)` on `ℙ^N_ℂ = Proj A`, let
`U_i = D₊(X_i)` be the standard coordinate open cover of `Proj A`, and let `Calg` be the Čech
cochain complex `(cechComplexFunctor U).obj ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj`
of the underlying abelian sheaf of `F` with respect to `U`. The explicit Čech Laurent-monomial
cochain families in degrees `0` and `N` assign to each nonnegative exponent vector
`a ∈ E₀ = {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ ∑ j, a j = k}` the Čech `0`-cochain morphism
`AddCommGrpCat.of ℂ ⟶ Calg.X 0` whose `1`-tuple component `x` is the homogeneous Laurent monomial
section `projLaurentMonomialSection N k a.1 a.2.2 (∏ᶜ j, U (x j))`, and to each all-negative
exponent vector `a ∈ Eₙ = {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ ∑ j, a j = k}` the alternating
Čech `N`-cochain morphism `AddCommGrpCat.of ℂ ⟶ Calg.X N` assigning to each bijective
`(N + 1)`-tuple `x` the signed Laurent monomial section
`Equiv.Perm.sign (Equiv.ofBijective x hx) • projLaurentMonomialSection N k a.1 a.2.2 (∏ᶜ j, U (x j))`
and `0` to non-bijective tuples. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3"]
def cechMonomialCochains (N : ℕ) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let F := Proj.twistingSheaf A k
    let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let Calg : CochainComplex AddCommGrpCat.{0} ℕ :=
      (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    ({a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k} →
      (AddCommGrpCat.of ℂ ⟶ Calg.X 0)) ×
    ({a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k} →
      (AddCommGrpCat.of ℂ ⟶ Calg.X N)) :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let F := Proj.twistingSheaf A k
  let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
  let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
  let E₀ := {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k}
  let Eₙ := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
  (fun (C : Type) (_ : Category.{0} C) (_ : HasFiniteProducts C)
      (U : Fin (N + 1) → C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{0})
      (mono : ∀ (n : ℕ) (x : Fin (n + 1) → Fin (N + 1)) (e : Fin (N + 1) → ℤ),
        ∑ i, e i = k → (∀ i, e i < 0 → ∃ j, x j = i) →
          (AddCommGrpCat.of ℂ ⟶ P.obj (op (∏ᶜ fun j => U (x j))))) =>
    let lift : ∀ (n : ℕ)
        (f : ∀ x : Fin (n + 1) → Fin (N + 1),
          AddCommGrpCat.of ℂ ⟶ P.obj (op (∏ᶜ fun j => U (x j)))),
        AddCommGrpCat.of ℂ ⟶ ((cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P).X n :=
      fun n f =>
        Pi.lift f ≫
          (Iso.refl (((cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P).X n)).hom
    (fun (a : E₀) =>
      lift 0 fun x =>
        mono 0 x a.1 a.2.2 (fun i hi => absurd (a.2.1 i) (not_le.mpr hi)),
     fun (a : Eₙ) =>
      lift N fun x =>
        @dite _ (Function.Bijective x) (Classical.propDecidable _)
          (fun hx =>
            (((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤˣ) : ℤ) •
              mono N x a.1 a.2.2 (fun i _ => hx.2 i)))
          (fun _ => 0)))
    ((Proj A).Opens)
    inferInstance
    inferInstance
    U
    P
    (fun n x e he hx =>
      AddCommGrpCat.ofHom
        (show ℂ →+ P.obj (op (∏ᶜ fun j => U (x j))) from
          HodgeAtoms.projLaurentMonomialSection N k e he
            (∏ᶜ fun j => U (x j))
            (fun i hi => by
              obtain ⟨j, rfl⟩ := hx i hi
              exact leOfHom (Pi.π (fun j => U (x j)) j))))

end HodgeAtoms
