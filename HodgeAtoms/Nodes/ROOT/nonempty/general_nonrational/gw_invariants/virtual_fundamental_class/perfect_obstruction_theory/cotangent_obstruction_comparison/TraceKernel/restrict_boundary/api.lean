module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts

public noncomputable section

namespace HodgeAtoms.Stack

universe u

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits CategoryTheory.Abelian Opposite

/-- Restricting a Yoneda boundary to scheme charts and changing
coefficients along a map of extensions gives the boundary of the
restricted section in the target extension. -/
theorem restrictEtaleCohomology_boundary (X : AlgSpace.{u}) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let r := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    let R := r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K
    letI : R.Additive := R.additive_of_preserves_binary_products
    ∀ {E : ShortComplex (Sheaf K AddCommGrpCat.{u + 1})} (hE : E.ShortExact)
      {D : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})} (hD : D.ShortExact)
      (φ : E.map R ⟶ D) (x : Sheaf.H E.X₃ 0),
      Sheaf.H.map φ.τ₁ 1 (restrictEtaleCohomologyToSchemeCharts X E.X₁ 1
        (x.comp hE.extClass (zero_add 1))) =
      (Sheaf.H.map φ.τ₃ 0 (restrictEtaleCohomologyToSchemeCharts X E.X₃ 0 x)).comp
        hD.extClass (zero_add 1) := by
  intro S J K r R E hE D hD φ x
  let _ := schemeChartsDense X
  let A := AddCommGrpCat.{u + 1}
  let _ : R.Additive := R.additive_of_preserves_binary_products
  let Z : A := .of (ULift.{u + 1} ℤ)
  let κ : (constantSheaf J A).obj Z ≅ R.obj ((constantSheaf K A).obj Z) :=
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K r A).app
      ((Functor.const _).obj Z)
  exact Sheaf.H.map_pullback_δ R κ.hom hE hD φ 0 1 (zero_add 1) x

end HodgeAtoms.Stack
