module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarMul
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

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
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Faithful]
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
    (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      let y := n.obj ((map q).obj w)
      n.obj ((map q).obj ⟨w.base, (B.m w.base r).obj w.fiber⟩) ≅
        ⟨y.base, (L.scalar y.base (s ((map q).obj w) r)).obj y.fiber⟩)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)

    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

set_option backward.isDefEq.respectTransparency false in
structure ChartScalarLiftCells where
  zeroMod : B.zeroSection ≫ q ≅ u ≫ A.zeroSection
  /-- Compatibility with every scalar action. -/
  actMod : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), B.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ A.m T s
  /-- The zero comparison lies over `u`. -/
  zeroMod_over : ∀ (T : Scheme.{0}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(π, T).map (onTest(zeroMod, T) y) ≫ onTest(A.zeroSection_over, T) (atTest(u, T).obj y) =
      onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
        atTest(u, T).map (onTest(B.zeroSection_over, T) y)
  /-- The action comparisons lie over `u`. -/
  actMod_over : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(π, T).map ((actMod T s).hom.app w) ≫
        scalarOverAt π pX A.action A.action_over T s (atTest(q, T).obj w) ≫ onTest(o, T) w =
      onTest(o, T) ((B.m T s).obj w) ≫
        atTest(u, T).map (scalarOverAt ρ pY B.action B.action_over T s w)

  scalar : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
    n.map ((ι Z.toSchPseudofunctor w.base).map ((actMod w.base r).hom.app w.fiber)) ≫
      (c ((map q).obj w) r).hom = (d w r).hom
  zero : ∀ (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
    n.map ((ι Z.toSchPseudofunctor T).map (onTest(zeroMod, T) (atTest(ρ, T).obj x))) =
      (d₀ ⟨T,x⟩).hom ≫ (c₀ ((map q).obj ⟨T,x⟩)).inv ≫
        n.map ((ι Z.toSchPseudofunctor T).map
          (atTest(A.zeroSection, T).map (onTest(o, T) x)))

set_option backward.isDefEq.respectTransparency false in
theorem chartActionOfSharedScalars
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (hB : normalGlobalScalarCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d d₀)
    (uA : normalGlobalScalarUnitMulCoherence A L n s c)
    (uB : normalGlobalScalarUnitMulCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d)
    (K : ChartScalarLiftCells A B q L n s c d c₀ d₀ u o) :
    ∃ M : ActionMorphismOver A u B, M.q = q ∧ HEq M.over o := by
  refine ⟨⟨q, o, K.zeroMod, K.actMod, K.zeroMod_over, K.actMod_over, ?_, ?_, ?_, ?_⟩, rfl, HEq.rfl⟩
  · exact chartActionScalarUnit A B q L n s c d K.actMod K.scalar uA uB
  · intro T x
    exact chartActionScalarZero A B q L n s c d K.actMod K.scalar c₀ d₀ hA hB T x _ _ (K.zero T x)
  · exact chartActionScalarMul A B q L n s c d K.actMod K.scalar c₀ hA uA uB
  · intro T T' f r x
    exact (chartActionScalarRestrict A B q L n s c d K.actMod K.scalar c₀ d₀ hA hB f r x).symm

end HodgeAtoms.Stack.CotangentLocal
