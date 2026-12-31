module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.api
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On the affine chart of the product, each cycle class restricts to the
restriction of a pullback from the base. -/
theorem projProduct_restriction_eq_pullback {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y) (n : ℕ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL Y)
    let hP := twoFibreProduct_dmFiniteType hY (baseStackL_dm K) (projStack_dm K (n + 1))
      (toBaseHomL Y) (toBaseHomL (projStack K (n + 1)))
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K (n + 1))) (toBaseHomL Y)
    let hq := projProductPr_flat_pureL K (n + 1) Y hY
    let H := projProductHyperplane K n Y
    let hU := chowLocalizationOpenGood P H hP
    let hj := representableOpenImmersion_flat_pure_zero
      (H.openComplement P).2.left (chowLocalizationOpenComplementRepresentable P H)
    ∀ (k : ℤ) (x : rationalChowGroup P.X (k + ((n + 1 : ℕ) : ℤ))),
      ∃ a : rationalChowGroup Y.X k,
        rationalChowFlatPullback hU hP (H.openComplement P).2 hj.1 0 hj.2 _ x =
          rationalChowFlatPullback hU hP (H.openComplement P).2 hj.1 0 hj.2 _
            (rationalChowFlatPullback hP hY q hq.1 (n + 1) hq.2 k a) := by
  intro P hP q hq H hU hj k x
  have surj := projProductHyperplanePullbackSurj_holds Y hY n
  rw [projProductHyperplanePullbackSurj_def] at surj
  let j := (H.openComplement P).2
  let y := rationalChowFlatPullback hU hP j hj.1 0 hj.2 _ x
  obtain ⟨a, ha⟩ := surj k (rationalChowReindex (Int.add_zero _) y)
  obtain ⟨_, _, comp⟩ := rationalChowFlatPullback_comp hU hP hY j q hj.1 hq.1
    0 (n + 1) hj.2 hq.2 k
  refine ⟨a, ?_⟩
  refine Eq.trans ?_ (comp a)
  have ht := congrArg (rationalChowReindex (X := (H.openComplement P).1.X)
    (Int.add_zero (k + ((n + 1 : ℕ) : ℤ))).symm) ha
  exact (ht.trans ((rationalChowReindex_trans _ _ y).trans (rationalChowReindex_rfl y))).symm

end HodgeAtoms.Stack
