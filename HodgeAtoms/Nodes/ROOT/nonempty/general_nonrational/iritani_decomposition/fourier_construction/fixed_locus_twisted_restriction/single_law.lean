module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_loop_cut

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
local notation "transport(" p "," q "," η ")" =>
  pulledCurveBaseMap p I(q) η
local notation "over(" p "," r "," q "," η ")" =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over p I(q) η).symm

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y : SmoothProjectiveComplexVariety} (Z : D[schemeStack Y.scheme])
  {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
  (hW : IsDeligneMumford GP(J,Y))
  (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
  (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
    (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
  {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
  (x₂ : StackOver.Hom Q M(F,m,β)) (P₂ : PrestableTheory F m β) (i : F.over ⟶ Y.over)
  (E₂ : D[Q.X]) (a₂ : E₂ ⟶ E₂)
  (e₂ : E₂ ≅ (dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1).obj
    ((R*(fst(P₂.p,P₂.q),P₂.theory.hM,P₂.theory.hU)).obj
      ((dmStackDerivedPullback (P₂.theory.F.vcomp (schemeStackMap i.left))
        (SDM Y.scheme) P₂.theory.hU).obj Z)))

/-- On every presentation of the fixed curve, its section operator
is induced by the target coefficient for any lift of the identity. -/
def bigJFixed_single_law : Prop :=
  let U := twoFibreProductStack P₂.p P₂.q
  let π : StackInGroupoids.Hom U M(F,m,β).X := fst(P₂.p,P₂.q)
  let F₂ := P₂.theory.F.vcomp (schemeStackMap i.left)
  ∀ {V : StackInGroupoids.{0}} (hV : IsDeligneMumford V) (p : StackInGroupoids.Hom V Q.X)
    (r : StackInGroupoids.Hom V U)
    (sr : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π x₂.left r p)
    (k : StackInGroupoids.Hom V V) (c : Cell(V,Q.X;p,k.vcomp p))
    (h : Cell(V,V;k,I(V))),
    c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h p ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p = Iso.refl _ →
    let G := r.vcomp F₂
    let G' := (k.vcomp r).vcomp F₂
    ∀ (j : StackInGroupoids.Hom V GP(J,Y))
      (u : Cell(V,schemeStack Y.scheme;j.vcomp pr[J,Y],G))
      (v : Cell(V,schemeStack Y.scheme;j.vcomp act,G'))
      (χ : (dmStackDerivedPullback G' (SDM Y.scheme) hV).obj Z ⟶
        (dmStackDerivedPullback G (SDM Y.scheme) hV).obj Z),
      Nonempty Cell(V,schemeStack J.left;j.vcomp (actFst (G := J) YS(Y).toBase),
        p.vcomp (Q.toBase.vcomp (schemeStackMap pt.left))) →
      bigJFixed_target_coefficient (SDM Y.scheme) hW hV pr[J,Y] act j u v Z α χ →
      let y := mapBaseChange P₂.theory.hM P₂.theory.hU hV (SDM Y.scheme) π F₂ r hQ.1
        (ϖ := p) (g := x₂.left) (cartesianSquareCell sr).symm (Iso.refl _) Z
      let w := (Bicategory.associator (B := SchPseudofunctor.{0}) k r F₂).symm
      a₂ ≫ e₂.hom ≫ y = (e₂.hom ≫ y) ≫
        mapRestriction hQ.1 hV hV (SDM Y.scheme) p G k c w Z ≫ (R*(p,hQ.1,hV)).map χ

end HodgeAtoms.Stack
