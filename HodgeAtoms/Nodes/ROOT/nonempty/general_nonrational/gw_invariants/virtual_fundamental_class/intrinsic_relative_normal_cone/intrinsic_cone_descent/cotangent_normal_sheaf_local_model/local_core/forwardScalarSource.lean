module
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSharedScalars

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
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) 
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
    (R : D ⥤ P.CoGrothendieck)
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
set_option backward.isDefEq.respectTransparency false in
def chartForwardBaseIso (w : W.toSchPseudofunctor.CoGrothendieck) :
    (n.obj ((map q).obj w)).base ≅ E.obj ((map u).obj ((map ρ).obj w)) :=
  (eqToIso hn).app ((map q).obj w) ≪≫ E.mapIso (totalModificationComponent o w)

set_option backward.isDefEq.respectTransparency false in
structure ChartForwardScalarSource
    (V : W.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
    (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) → O.obj.obj (op (V.obj w).base)) :
    Prop where
  comparisons :
    ∃ (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
        let y := V.obj w
        V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
          ⟨y.base, (L.scalar y.base (r w t)).obj y.fiber⟩)
      (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
        let y := V.obj w
        letI := L.monoidal y.base
        V.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
      (δ : map B.zeroSection ⋙ V ≅ map u ⋙ E ⋙ R),
      (∀ w t, (d w t).hom.base ≫ (b w).hom =
        (b ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (scalarOverAt ρ pY B.action B.action_over w.base t w.fiber)))) ∧
      (∀ w, (d₀ w).hom.base ≫ (b w).hom =
        (b ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (onTest(B.zeroSection_over,w.base) ((map ρ).obj w).fiber)))) ∧
      (∀ w, HEq (d₀ w).hom (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv)) ∧
      normalGlobalScalarCoherence B L V r d d₀ ∧ normalGlobalScalarUnitMulCoherence B L V r d

end HodgeAtoms.Stack.CotangentLocal
