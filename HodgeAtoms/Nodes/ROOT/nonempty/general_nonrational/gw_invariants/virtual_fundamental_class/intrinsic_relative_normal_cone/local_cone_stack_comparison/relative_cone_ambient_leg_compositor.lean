module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

section

variable {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor}
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c₀ c₁ c₂ : RelativeConeEmbeddingChart p}
    {P₀ : RelativeConeChartQuotientPresentation c₀}
    {P₁ : RelativeConeChartQuotientPresentation c₁}
    {P₂ : RelativeConeChartQuotientPresentation c₂}
    {T W : Scheme.{0}} (s : W ⟶ T) {h₀ : W ⟶ c₀.U} {h₁ : T ⟶ c₁.U} {h₂ : T ⟶ c₂.U}
    {D₀₁ : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := W)}
    {D₁₂ : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)}
    {D₀₂ : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := W)}
    (E₀₁ : RelativeConeAmbientLegEndpoints D₀₁ P₁ P₀ (s ≫ h₁) h₀)
    (E₁₂ : RelativeConeAmbientLegEndpoints D₁₂ P₂ P₁ h₂ h₁)
    (E₀₂ : RelativeConeAmbientLegEndpoints D₀₂ P₂ P₀ (s ≫ h₂) h₀)

/-- The refinement compositor on actual ambient pushforwards sends the direct
contracted torsor generator to the twice-contracted generator. It is tested
in the underlying translation quotients after the canonical pullback maps. -/
def IsRelativeConeAmbientLegCompositor
    (cell : E₀₂.pushforward ≫ coneQuotientPullbackComparison P₂.quotient h₂ s ≅
      E₀₁.pushforward ≫ coneQuotientPullbackComparison P₁.quotient h₁ s ≫
        (OverMap s).whiskerLeft E₁₂.pushforward) : Prop :=
  ∃ (g₀₁ : E₀₁.SectionMap) (g₁₂ : E₁₂.SectionMap) (g₀₂ : E₀₂.SectionMap),
    E₀₁.IsGeneratorMap g₀₁ ∧ E₁₂.IsGeneratorMap g₁₂ ∧ E₀₂.IsGeneratorMap g₀₂ ∧
    ∀ (U : Over W) (x : ((OverMap h₀).comp P₀.quotient).obj ⟨op U⟩) (V : Over U),
      let K := Over.map s
      let U' := K.obj U
      let V' := (Over.post K).obj V
      let Z := (Over.map h₂).obj U'
      let H := (Over.post (Over.map h₂)).obj V'
      let i := (P₂.inclusion.app ⟨op Z⟩).toFunctor
      let x₀ := (P₀.inclusion.app ⟨op ((Over.map h₀).obj U)⟩).toFunctor.obj x
      let y := (E₀₁.pushforward.app ⟨op U⟩).toFunctor.obj x
      let y' := ((coneQuotientPullbackComparison P₁.quotient h₁ s).app ⟨op U⟩).toFunctor.obj y
      let m := (P₁.inclusion.app ⟨op ((Over.map h₁).obj U')⟩).toFunctor.obj y'
      let ℓ := (E₀₂.pushforward ≫ coneQuotientPullbackComparison P₂.quotient h₂ s).app ⟨op U⟩
      let tgt := i.obj (ℓ.toFunctor.obj x)
      let θ := i.map ((cell.hom.as.app ⟨op U⟩).toNatTrans.app x)
      ∀ z : x₀.torsor.sheaf.obj.obj (op ((Over.post (Over.map h₀)).obj V)),
        ∃ (u : tgt.torsor.sheaf.obj.obj (op H))
          (v : m.torsor.sheaf.obj.obj (op ((Over.post (Over.map h₁)).obj V'))),
          HEq u (g₀₂ U x V z) ∧ HEq v (g₀₁ U x V z) ∧
          θ.toIso.hom.hom.hom.app (op H) u = g₁₂ U' y' V' v

end

end HodgeAtoms.Stack
