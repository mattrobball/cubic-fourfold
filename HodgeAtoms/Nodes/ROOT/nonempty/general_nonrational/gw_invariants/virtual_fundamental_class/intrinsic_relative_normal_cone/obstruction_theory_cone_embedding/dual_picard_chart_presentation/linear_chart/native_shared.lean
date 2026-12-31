module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.shared_comparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open CotangentLocal
set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)



variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y : StackInGroupoids.{0}} {C : Scheme.{0}}
    {ρ : (schemeStack C).toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y (schemeStack C) ρ pY)
    (q : (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, h⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (ca : IntrinsicConeActionComparisonMaps A L E M)

set_option backward.isDefEq.respectTransparency false in
/-- The projection and origin comparisons of a native model supply the base
and unit data for cancellation against a chart over the same Picard stack. -/
theorem chartNativeShared :
    let n := M.functor ⋙ totalStackComparison P
    let R := map (scalarZeroSection L) ⋙ totalStackComparison P
    let hn : ∀ z, (n.obj z).base ≅ E.obj ((map π).obj z) := fun z => ca.projection.symm.app z
    let b := fun w => hn ((map q).obj w) ≪≫ E.mapIso (totalModificationComponent o w)
    let c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩ :=
      fun z => (totalStackComparison P).mapIso (ca.zero.app ((map π).obj z)) ≪≫ R.mapIso (hn z).symm
    ∀ (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
        ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
          (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj).obj
          (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩),
    normalGlobalScalarCoherence A L n s c c₀ →
    normalGlobalScalarUnitMulCoherence A L n s c →
    ChartForwardScalarSource B L E u R (map q ⋙ n) b (fun w => s ((map q).obj w)) →
      ∃ (zeroMod : B.zeroSection ≫ q ≅ u ≫ A.zeroSection)
        (actMod : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), B.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ A.m T s),
        (∀ (T : Scheme.{0}) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((B.unitIso T).hom.app w) ≫ (actMod T 1).hom.app w =
            (A.unitIso T).hom.app (atTest(q, T).obj w)) ∧
        (∀ (T : Scheme.{0}) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((B.zeroIso T).hom.app w) ≫ onTest(zeroMod, T) (atTest(ρ, T).obj w) =
            (actMod T 0).hom.app w ≫ (A.zeroIso T).hom.app (atTest(q, T).obj w) ≫
              atTest(A.zeroSection, T).map (onTest(o, T) w)) ∧
        (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          (actMod T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app (atTest(q, T).obj w) =
            atTest(q, T).map ((B.assocIso T s t).hom.app w) ≫
              (actMod T s).hom.app ((B.m T t).obj w) ≫ (A.m T s).map ((actMod T t).hom.app w)) ∧
        (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
            (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T').map (scalarActionPullbackAt ρ pY B.action f s (B.restrictSection f s) w) ≫
              resNat(q, f) ((B.m T s).obj w) ≫ res(Z, f).map ((actMod T s).hom.app w) =
            (actMod T' (f.appTop s)).hom.app (res((schemeStack C), f).obj w) ≫
              (A.m T' (f.appTop s)).map (resNat(q, f) w) ≫
                scalarActionPullbackAt π pX A.action f s (A.restrictSection f s) (atTest(q, T).obj w)) := by
  intro n R hn b c₀ s c ha hm hb
  let := totalStackComparison_isEquivalence P
  let ζ : map A.zeroSection ⋙ n ≅ E ⋙ R :=
    Functor.isoWhiskerRight ca.zero (totalStackComparison P)
  refine chartSharedComparisons A B q L n s c c₀ E u o hn b R ?_ ζ ?_ (fun _ => rfl) ha hm hb
  · intro w
    exact congrArg (fun f => (hn ((map q).obj w)).hom ≫ E.map f) (totalModificationComponent_hom o w)
  · intro z
    exact HEq.rfl

end HodgeAtoms.Stack
