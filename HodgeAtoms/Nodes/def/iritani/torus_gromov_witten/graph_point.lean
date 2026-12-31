module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.insertion_restriction
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A point class known in a single stable degree at a single finite level
restricts in that degree by ordinary pullback along the graph. -/
theorem torusBorelOneParameterRestriction_stage_point
    (i j : ℤ) (s q : ℕ) (hq : q ≤ s)
    (v : C(TorusVectors Unit s, TorusVectors Bool s))
    (hv : ∀ (t : Unit → ℂˣ) u, v (t • u) = loopCocharacter i j (t ()) • v u)
    (g : borelApproximation PUnit.{1} s ⟶ torusBorelApproximation Bool PUnit.{1} s)
    (hg : ∀ (u : TorusVectors Unit s) (z : PUnit.{1}),
      g.hom (TauCeti.BalancedProduct.mk ℂˣ (u ()) z) =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) (v u) z)
    (z : torusBorelCohomology Bool PUnit.{1})
    (x : Cohomology ℂ (torusBorelApproximation Bool PUnit.{1} s) q)
    (hx : z.val s q = (HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (torusBorelApproximation Bool PUnit.{1} s)).inv q).hom x) :
    (torusBorelOneParameterRestriction i j PUnit.{1} z) q =
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q s hq
        ((HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit s)).inv q).hom
          (cohomologyMap ℂ q g x)) := by
  have hstage := torusBorelOneParameterRestriction_stage PUnit.{1} PUnit.{1} i j i j
    (MonoidHom.id _) continuous_id rfl (ContinuousMap.id _) (fun _ _ => rfl)
    (ContinuousMap.id _) (fun _ _ => rfl) (fun _ => rfl) s v hv z g hg
  rw [torusBorelPullback_id] at hstage
  let y := torusBorelOneParameterRestriction i j PUnit.{1} z
  have hstable : y q = borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q s hq
      (borelStageRestriction PUnit.{1} s y q) := by
    rw [borelStabilityEquiv_apply, ← Stack.ordinaryCohomologyPullback_apply,
      borelStageRestriction_compatible, borelStageRestriction_self_component]
  refine hstable.trans (congrArg _ ?_)
  change ordinaryCohomologyPullback ℂ g.hom (z.val s) = borelStageRestriction PUnit.{1} s y at hstage
  rw [← hstage, Stack.ordinaryCohomologyPullback_apply, hx]
  let comp := (betti_hc_cochain_comparison ℂ).choose
  let cSpec := (betti_hc_cochain_comparison ℂ).choose_spec
  let e : ∀ T : TopCat.{0},
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).obj (Opposite.op T) ≅
        Cohomology ℂ T q :=
    fun T =>
      (Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).mapIso (comp T))
  have hnat := (cSpec.2.2.2.2 q).1 g
  have h1 := LinearMap.congr_fun hnat ((e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom x)
  change cohomologyMap ℂ q g
      ((e (torusBorelApproximation Bool PUnit.{1} s)).hom.hom
        ((e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom x)) =
    (e (borelApproximation PUnit.{1} s)).hom.hom
      ((TopCat.singularCohomologyMap g q).hom
        ((e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom x)) at h1
  have hcancel : (e (torusBorelApproximation Bool PUnit.{1} s)).hom.hom
      ((e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom x) = x :=
    ConcreteCategory.congr_hom (e (torusBorelApproximation Bool PUnit.{1} s)).inv_hom_id x
  rw [hcancel] at h1
  have h2 := congrArg (e (borelApproximation PUnit.{1} s)).inv.hom h1
  have hcancel2 : (e (borelApproximation PUnit.{1} s)).inv.hom
      ((e (borelApproximation PUnit.{1} s)).hom.hom
        ((TopCat.singularCohomologyMap g q).hom
          ((e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom x))) =
      (TopCat.singularCohomologyMap g q).hom
        ((e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom x) :=
    ConcreteCategory.congr_hom (e (borelApproximation PUnit.{1} s)).hom_inv_id _
  rw [hcancel2] at h2
  have heinv : ∀ T : TopCat.{0},
      (e T).inv.hom = (HomologicalComplex.homologyMap (comp T).inv q).hom := by
    intro T
    change (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).map
      (comp T).inv) ≫ 𝟙 _).hom = _
    rw [Category.comp_id]
    rfl
  rw [heinv, heinv] at h2
  exact h2.symm

end HodgeAtoms
