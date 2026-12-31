module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts

public noncomputable section

namespace HodgeAtoms.Stack

universe u

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits CategoryTheory.Abelian Opposite

/-- In degree zero, `restrictEtaleCohomologyToSchemeCharts` acts on morphisms out of the constant
integer sheaf by restricting along the scheme-chart inclusion and precomposing with the dense
subsite sheafification compatibility isomorphism. -/
theorem restrictEtaleCohomologyToSchemeCharts_zero_hom
    (X : AlgSpace.{u}) (F : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let r := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    ∀ x : Sheaf.H F 0,
      Abelian.Ext.addEquiv₀ (restrictEtaleCohomologyToSchemeCharts X F 0 x) =
        ((Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K r
          AddCommGrpCat.{u + 1}).app ((Functor.const _).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).hom ≫
          (r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K).map
            (Abelian.Ext.addEquiv₀ x) := by
  intro S J K r x
  let _ := schemeChartsDense X
  let A := AddCommGrpCat.{u + 1}
  let R := r.sheafPushforwardContinuous A J K
  let _ : R.Additive := R.additive_of_preserves_binary_products
  let Z : A := .of (ULift.{u + 1} ℤ)
  let κ : (constantSheaf J A).obj Z ≅ R.obj ((constantSheaf K A).obj Z) :=
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K r A).app
      ((Functor.const _).obj Z)
  change Abelian.Ext.addEquiv₀ (Sheaf.H.pullback R κ.hom F 0 x) =
    κ.hom ≫ R.map (Abelian.Ext.addEquiv₀ x)
  exact Sheaf.H.addEquiv₀_pullback R κ.hom x

end HodgeAtoms.Stack
