module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_leg_generators

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Identify the chain map in a provider's presentation with one of the two
actual maps of the ambient difference. The four equalities transport the
presentation's chosen linear-forms isomorphisms to the homotopy's modules before
the dual linear forms map conditions are imposed. -/
def SmoothAmbientConeQuotientPresentation.RealizesAmbientMap
    {T : Scheme.{0}} {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (P : SmoothAmbientConeQuotientPresentation T F G) (H : RelativeAmbientConeHomotopy T)
    (dq : H.V ⟶ H.V') (di : H.I ⟶ H.I') : Prop :=
  ∃ (eV : P.V = H.V) (eI : P.I = H.I) (eV' : P.V' = H.V') (eI' : P.I' = H.I'),
    let a : P.A.obj ⋙ forget AddCommGrpCat ≅ Forms H.V (𝟙_ (Scheme.Modules T)) := eV ▸ P.formsA
    let b : P.B.obj ⋙ forget AddCommGrpCat ≅ Forms H.I (𝟙_ (Scheme.Modules T)) := eI ▸ P.formsB
    let a' : P.A'.obj ⋙ forget AddCommGrpCat ≅ Forms H.V' (𝟙_ (Scheme.Modules T)) := eV' ▸ P.formsA'
    let b' : P.B'.obj ⋙ forget AddCommGrpCat ≅ Forms H.I' (𝟙_ (Scheme.Modules T)) := eI' ▸ P.formsB'
    IsDualLinearFormsMap H.d a b P.δ ∧ IsDualLinearFormsMap H.d' a' b' P.δ' ∧
    IsDualLinearFormsMap dq a' a P.tangent ∧ IsDualLinearFormsMap di b' b P.conormal

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

/-- The ambient homotopy on the actual chart quotient maps is evaluated on
contracted torsor generators. Each provider can use its own raw presentation. The
witnesses `eSourceTangent`, `eTargetConormal`, and `eSourceTangentPullback` are literal
equalities of module objects; `tangentPullbackComparison` is instead an isomorphism of
sheaves. The chosen section maps are `g₀` and `g₁`. In the final condition, `z` is
first carried through `sourceTransport` and `raw.toB`; the chain homotopy is then
applied to that conormal section before the inverse form and tangent comparisons. -/
def IsRelativeConeGeneratorHomotopy
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    {D₀ D₁ : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)}
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y} {c c' : RelativeConeEmbeddingChart p}
    {P : RelativeConeChartQuotientPresentation c} {P' : RelativeConeChartQuotientPresentation c'}
    {h : T ⟶ c.U} {h' : T ⟶ c'.U}
    (E₀ : RelativeConeAmbientLegEndpoints D₀ P P' h h')
    (E₁ : RelativeConeAmbientLegEndpoints D₁ P P' h h') (H : RelativeAmbientConeHomotopy T)
    (cell : E₀.pushforward ≅ E₁.pushforward) : Prop :=
  let M := E₀.presentation
  M.RealizesAmbientMap H H.dq₀ H.di₀ ∧ E₁.presentation.RealizesAmbientMap H H.dq₁ H.di₁ ∧
  ∃ (eSourceTangent : M.V = H.V) (eTargetConormal : M.I' = H.I')
    (eSourceTangentPullback : M.V = (Scheme.Modules.pullback h).obj P.tangentDual.obj)
    (tangentForms : P.tangent.obj ⋙ forget AddCommGrpCat ≅ Forms P.tangentDual.obj (𝟙_ (Scheme.Modules c.U)))
    (tangentPullbackComparison : (Over.map h).op ⋙ P.tangent.obj ≅ M.A.obj)
    (g₀ : E₀.SectionMap) (g₁ : E₁.SectionMap),
    let aH : M.A.obj ⋙ forget AddCommGrpCat ≅ Forms H.V (𝟙_ (Scheme.Modules T)) :=
      eSourceTangent ▸ M.formsA
    let bH : M.B'.obj ⋙ forget AddCommGrpCat ≅ Forms H.I' (𝟙_ (Scheme.Modules T)) :=
      eTargetConormal ▸ M.formsB'
    IsChartLinearForms P.tangentDual tangentForms ∧
    IsPulledBackLinearForms h P.tangentDual.obj tangentForms
      (eSourceTangentPullback ▸ M.formsA) tangentPullbackComparison ∧
    E₀.IsGeneratorMap g₀ ∧ E₁.IsGeneratorMap g₁ ∧
    ∀ (U : Over T) (x : ((OverMap h').comp P'.quotient).obj ⟨op U⟩) (W : Over U),
      let u := LocallyDiscrete.mk (op U)
      let K := Over.map h
      let v := (Over.post K).obj W
      let raw := (M.sourceInclusion.app u).toFunctor.obj ((E₀.source.hom.app u).toFunctor.obj x)
      let src := (P'.inclusion.app ⟨op ((Over.map h').obj U)⟩).toFunctor.obj x
      let ι := (P.inclusion.app ⟨op (K.obj U)⟩).toFunctor
      let α := ι.map ((cell.hom.as.app u).toNatTrans.app x)
      ∀ z : src.torsor.sheaf.obj.obj (op ((Over.post (Over.map h')).obj W)),
        let rawZ := (E₀.sourceTransport U x).hom.app (op W) z
        let image := raw.toB W rawZ
        let diff := (Scheme.Modules.pullback W.left.hom).map H.chainHomotopy.hom ≫
          bH.hom.app (op W.left) image
        let translation := tangentPullbackComparison.inv.app (op W.left)
          (aH.inv.app (op W.left) diff)
        α.toIso.hom.hom.hom.app (op v) (g₀ U x W z) =
          abelianSheafToGrpSheafObjEquiv (P.tangent.over (K.obj U)) (op v)
            (Multiplicative.ofAdd (-translation)) • g₁ U x W z

end HodgeAtoms.Stack
