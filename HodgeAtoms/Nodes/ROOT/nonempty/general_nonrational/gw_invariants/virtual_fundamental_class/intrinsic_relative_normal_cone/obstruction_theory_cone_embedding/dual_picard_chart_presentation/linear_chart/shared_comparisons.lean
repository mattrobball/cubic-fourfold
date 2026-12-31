module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.shared_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.shared_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarMul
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
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) 
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : ∀ z, (n.obj z).base ≅ E.obj ((map π).obj z))
    (b : ∀ w, (n.obj ((map q).obj w)).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
    (R : D ⥤ P.CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
/-- Comparisons with the same linear Picard action over isomorphic
projections give all four chart equations for the fixed map and base cell. -/
theorem chartSharedComparisons
    (hb : ∀ w, (b w).hom = (hn ((map q).obj w)).hom ≫ E.map
      ((ι X.toSchPseudofunctor w.base).map (onTest(o,w.base) w.fiber)))
    (ζ : map A.zeroSection ⋙ n ≅ E ⋙ R)
    (hζ : ∀ z, HEq (c₀ z).hom (ζ.hom.app ((map π).obj z) ≫ R.map ((hn z).inv)))
    (hR : ∀ y : D, letI := L.monoidal y; R.obj y = (⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩ : P.CoGrothendieck))
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (uA : normalGlobalScalarUnitMulCoherence A L n s c)
    (hB : ChartForwardScalarSource B L E u R (map q ⋙ n) b
      (fun w => s ((map q).obj w))) :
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
  obtain ⟨d, d₀, δ, _, _, hδ, hc, hm⟩ := hB.comparisons
  obtain ⟨a, ha⟩ := chartSharedScalarLift A B q L n s c d c₀ d₀ hA hc
  obtain ⟨z, hz⟩ := chartSharedOriginImage A B q L n E u o hn b R c₀ d₀ hb ζ hζ δ hδ hR
  refine ⟨z, a, ?_, ?_, ?_, ?_⟩
  · exact chartActionScalarUnit A B q L n s c d a ha uA hm
  · intro T x
    exact chartActionScalarZero A B q L n s c d a ha c₀ d₀ hA hc T x _ _ (hz T x)
  · exact chartActionScalarMul A B q L n s c d a ha c₀ hA uA hm
  · intro T T' f r x
    exact (chartActionScalarRestrict A B q L n s c d a ha c₀ d₀ hA hc f r x).symm

end HodgeAtoms.Stack
