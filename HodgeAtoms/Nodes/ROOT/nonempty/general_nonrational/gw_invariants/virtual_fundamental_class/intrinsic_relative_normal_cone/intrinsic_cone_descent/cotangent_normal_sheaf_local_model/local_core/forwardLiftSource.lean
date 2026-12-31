module
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLiftScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLiftZero

public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [E.Faithful]
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
    (R : D ⥤ P.CoGrothendieck)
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

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardLiftFromSource
    (hc : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      (c z r).hom.base ≫ (eqToIso hn).hom.app z =
        (eqToIso hn).hom.app ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≫
          E.map ((ι X.toSchPseudofunctor z.base).map
            (scalarOverAt π pX A.action A.action_over z.base r z.fiber)))
    (hz : ∀ z, (c₀ z).hom.base ≫ (eqToIso hn).hom.app z =
      (eqToIso hn).hom.app ((map A.zeroSection).obj ((map π).obj z)) ≫
        E.map ((ι X.toSchPseudofunctor z.base).map
          (onTest(A.zeroSection_over,z.base) ((map π).obj z).fiber)))
    (ζ : map A.zeroSection ⋙ n ≅ E ⋙ R)
    (hζ : ∀ z, HEq (c₀ z).hom (ζ.hom.app ((map π).obj z) ≫ R.map ((eqToIso hn).inv.app z)))
    (hR : ∀ y : D, letI := L.monoidal y; R.obj y = (⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩ : P.CoGrothendieck))
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (uA : normalGlobalScalarUnitMulCoherence A L n s c)
    (hB : ChartForwardScalarSource B L E u R (map q ⋙ n)
      (chartForwardBaseIso q n E u o hn) (fun w => s ((map q).obj w))) :
    ∃ M : ActionMorphismOver A u B, M.q = q ∧ HEq M.over o := by
  obtain ⟨d, d₀, δ, hd, hd₀, hδ, hB, uB⟩ := hB.comparisons
  obtain ⟨a, ao, ha⟩ := chartForwardLiftScalarCells A B q L n E u o hn s c d c₀ d₀ hc hd hA hB
  obtain ⟨z, zo, hzero⟩ := chartForwardLiftZeroCell A B q L n E u o hn R c₀ d₀ hz ζ hζ hd₀ δ hδ hR
  exact chartActionOfSharedScalars A B q L n s c d c₀ d₀ u o hA hB uA uB ⟨z,a,zo,ao,ha,hzero⟩

end HodgeAtoms.Stack.CotangentLocal
