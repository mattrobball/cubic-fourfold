module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.chern_polynomial_operation_proper_pushforward
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "TotalCH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- Inserting the character on a marked section and projecting back acts by
the character of the restriction, including on inhomogeneous cycles. -/
theorem qrrFlowGRRMarkedPush {M C : StackOver Ground}
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (σ : StackOver.Hom M C) (π : StackOver.Hom C M)
    (hs : IsProperMorphismDMStacks hM hC σ) (hp : IsProperMorphismDMStacks hC hM π)
    (e : Nonempty (((show M.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor from σ.left) ≫
        (show C.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from π.left)) ≅
      (show M.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from (show StackOver.Hom M M from 𝟙 M.toOver).left)))
    (G : StackFiniteLocallyFreeModule C.X) (g : ℕ)
    (hg : ∀ x t, (G.pullback x).rank t = g) (l : ℕ) (z : TotalCH[M]) :
    let push {P Q : StackOver Ground} (hP : IsSeparatedDMFiniteType P)
        (hQ : IsSeparatedDMFiniteType Q) (f : StackOver.Hom P Q)
        (hf : IsProperMorphismDMStacks hP hQ f) : TotalCH[P] →ₗ[ℚ] TotalCH[Q] :=
      DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ m).comp
        (chowProperPushforward ℂ m hP hQ f hf)
    let chC : TotalCH[C] →ₗ[ℚ] TotalCH[C] :=
      DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp
        ((dmStackChernCharacter C hC).1 G g hg l m)
    let chM : TotalCH[M] →ₗ[ℚ] TotalCH[M] :=
      DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp
        ((dmStackChernCharacter M hM).1 (stackFiniteLocallyFree_pullback σ.left G) g
          (fun x t => hg ((Pseudofunctor.CoGrothendieck.map σ.left).obj x) t) l m)
    push hC hM π hp (chC (push hM hC σ hs z)) = chM z := by
  intro push chC chM
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of m x =>
    change push hC hM π hp (chC (push hM hC σ hs (DirectSum.lof ℚ ℤ _ m x))) =
      chM (DirectSum.lof ℚ ℤ _ m x)
    simp only [push, chC, chM, DirectSum.toModule_lof, LinearMap.comp_apply]
    have h := chowProperPushforward_comp_eq_of_iso hM hC hM σ π (𝟙 M.toOver)
      hs hp (dmStackProperIdentity M hM) e (m - (l : ℤ))
    rw [(chowProperPushforward_id ℂ _ hM).2] at h
    rw [(dmStackChernCharacter_def C hC).1, (dmStackChernCharacter_def M hM).1,
      ← chernPolynomialOperation_properPushforward hM hC σ hs G g hg,
      ← LinearMap.comp_apply (chowProperPushforward ℂ _ hC hM π hp), ← h, LinearMap.id_apply]

end HodgeAtoms.Stack
