module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

theorem cechMonomialCochains_zero_component (N : ℕ) (k : ℤ)
    (a : {e : Fin (N + 1) → ℤ // (∀ j, 0 ≤ e j) ∧ (∑ j, e j) = k})
    (x : Fin 1 → Fin (N + 1)) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj (Proj.twistingSheaf A k)).obj
    let C : CochainComplex AddCommGrpCat.{0} ℕ :=
      (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    (cechMonomialCochains N k).1 a ≫ Pi.π _ x =
      AddCommGrpCat.ofHom
        (projLaurentMonomialSection N k a.1 a.2.2 (∏ᶜ fun j => U (x j))
          (fun i hi => absurd (a.2.1 i) (not_le.mpr hi))) := by
  unfold cechMonomialCochains
  change (Pi.lift _ ≫ Pi.π _ x) = _
  exact CategoryTheory.Limits.Pi.lift_comp_π _ _

theorem cechMonomialCochains_top_component (N : ℕ) (k : ℤ)
    (a : {e : Fin (N + 1) → ℤ // (∀ j, e j < 0) ∧ (∑ j, e j) = k})
    (x : Fin (N + 1) → Fin (N + 1)) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj (Proj.twistingSheaf A k)).obj
    let C : CochainComplex AddCommGrpCat.{0} ℕ :=
      (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    (cechMonomialCochains N k).2 a ≫ Pi.π _ x =
      @dite _ (Function.Bijective x) (Classical.propDecidable _)
        (fun hx => (((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤˣ) : ℤ) •
          AddCommGrpCat.ofHom
            (projLaurentMonomialSection N k a.1 a.2.2 (∏ᶜ fun j => U (x j))
              (fun i _ => by
                obtain ⟨j, rfl⟩ := hx.2 i
                exact leOfHom (Pi.π (fun j => U (x j)) j)))))
        (fun _ => 0) := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
  let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj (Proj.twistingSheaf A k)).obj
  let V : (Fin (N + 1) → Fin (N + 1)) → AddCommGrpCat.{0} :=
    fun y => P.obj (op (∏ᶜ fun j => U (y j)))
  unfold cechMonomialCochains
  change (Pi.lift _ ≫ Pi.π V x) = _
  rw [CategoryTheory.Limits.Pi.lift_comp_π]
  rfl

end HodgeAtoms
