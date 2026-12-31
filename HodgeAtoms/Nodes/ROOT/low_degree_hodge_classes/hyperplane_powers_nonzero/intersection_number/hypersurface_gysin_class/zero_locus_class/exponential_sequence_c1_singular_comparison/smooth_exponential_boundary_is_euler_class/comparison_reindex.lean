module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality

public section

open CategoryTheory AlgebraicTopology.Singular

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The inverse cochain-model comparison is natural in the space, also after
transporting along an equality of degrees: pulling back the comparison of a
Tau Ceti integral cohomology class along `f` agrees with comparing the
pullback of the class. -/
@[blueprint "HodgeAtoms.cochainModelComparison_inv_naturality_degree_reindex"]
theorem cochainModelComparison_inv_naturality_degree_reindex
    {X Y : TopCat.{0}} (f : X ⟶ Y) {d e : ℕ} (h : d = e)
    (a : Y.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d) :
    cohomologyMap ℤ e f
        (cast (congrArg (fun j => (Cohomology ℤ Y j : Type)) h)
          ((cochainModelComparison ℤ Y d).inv a)) =
      cast (congrArg (fun j => (Cohomology ℤ X j : Type)) h)
        ((cochainModelComparison ℤ X d).inv
          (TopCat.singularCohomologyMap f d a)) := by
  cases h
  change cohomologyMap ℤ d f ((cochainModelComparison ℤ Y d).inv a) =
    (cochainModelComparison ℤ X d).inv (TopCat.singularCohomologyMap f d a)
  have hnat := integralCochainModelComparison_naturality d f
    ((cochainModelComparison ℤ Y d).inv a)
  rw [Iso.inv_hom_id_apply] at hnat
  have hinj : Function.Injective (cochainModelComparison ℤ X d).hom :=
    Function.LeftInverse.injective
      (fun x => Iso.hom_inv_id_apply (cochainModelComparison ℤ X d) x)
  apply hinj
  rw [hnat, Iso.inv_hom_id_apply]

end HodgeAtoms
