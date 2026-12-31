module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β}

/-- A projected one-node gluing lifts to the product of the two prestable
bases with compatible gluing and node data for the chosen curve models. -/
theorem bigJFixed_cut_base {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    ∃ (D : StackOver (Spec (.of ℂ))) (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base),
    IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase ∧
    ∃ (q : StackOver.Hom Q D) (γ : StackOver.Hom D T.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)),
    IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c ∧
    ∃ (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q)),
    N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H := by
  obtain ⟨D, a₁, a₂, hD, cart, lift⟩ := exists_stackProduct T₁.theory.hB_dim T₂.theory.hB_dim
  obtain ⟨q, ⟨e₁⟩, ⟨e₂⟩⟩ := lift Q
    (@CategoryStruct.comp _ _ Q.toOver (stableMapDMRealization Y n₁ β₁).toOver T₁.base.toOver x T₁.map)
    (@CategoryStruct.comp _ _ Q.toOver (stableMapDMRealization Y n₂ β₂).toOver T₂.base.toOver y T₂.map)
  obtain ⟨γ, ⟨H⟩⟩ := exists_gluedBase i₁ i₂ e μ μ₁ μ₂ a₁ a₂
  obtain ⟨c, hc⟩ := exists_gluedCell μ μ₁ μ₂ G H e₁ e₂
  obtain ⟨N, hn⟩ := exists_nodeFamily hD.1 ⟨eqToIso ((Over.w a₁).trans (Over.w γ).symm)⟩
    ⟨eqToIso ((Over.w a₂).trans (Over.w γ).symm)⟩ H
  exact ⟨D, a₁, a₂, cart, q, γ, H, e₁, e₂, c, hc, N, hn⟩

end HodgeAtoms.Stack
