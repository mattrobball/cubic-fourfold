module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realized_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_rebase

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_rebase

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
  {k : ℕ} {β : H₂(Y)} (g : StackOver.Hom Q M(Y,k,β)) (P : PrestableTheory Y k β)
  (μ : P.CurveModel) (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))
  (A : D[Q.X]) (a : A ⟶ A)
  (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; g.left.vcomp ev(Y,k,β,𝟙 Y.over,l),t) →
      (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
  {G : Over base} (z : Over.mk (𝟙 base) ⟶ G)
  (hT : IsDeligneMumford GP(G,Y))
  (sm : StackInGroupoids.Hom GP(G,Y) (schemeStack Y.scheme))
  (δ : (dmStackDerivedPullback sm (SDM Y.scheme) hT).obj Z ⟶
    (dmStackDerivedPullback pr[G,Y] (SDM Y.scheme) hT).obj Z)
  (l : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
  (b : (dmStackDerivedPullback l (SDM Y.scheme) (SDM Y.scheme)).obj Z ⟶
    (dmStackDerivedPullback I(schemeStack Y.scheme) (SDM Y.scheme) (SDM Y.scheme)).obj Z)

seal stableMapDMRealization in

/-- Agreement of target points transports every curve action on a single
marked model to the common action, preserving the specified model isomorphism. -/
theorem bigJFixed_cartesian_change
    (hz : bigJFixed_target_point (SDM Y.scheme) hT pr[G,Y] sm
      (actFst (G := G) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap z.left)) Z δ l b)
    (hp : bigJFixed_target_point (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) Z α l b) :
    let proj : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(Y,k,β).X := fst(P.p,P.q)
    let model := (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
      ((R*(proj,P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj Z))
    ∀ ew : A ≅ model, bigJFixed_model_marks hQ Z (𝟙 Y.over) g A w P μ P.theory.F ew →
      (∀ {D : StackInGroupoids.{0}} (q : StackInGroupoids.Hom Q.X D) (γ : StackInGroupoids.Hom D P.B)
        (c : Cell(Q.X,P.B;g.left.vcomp P.p,q.vcomp γ)) (η : Cell(Q.X,D;q,q)),
        c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η γ = v ≪≫ c →
        let π := pulledCurves γ P.q
        let U := twoFibreProductStack q π
        let π₀ : StackInGroupoids.Hom U Q.X := fst(q,π)
        let K := pulledFamilyMap P.p P.q q g.left γ c
        let group := actFst (G := G) YS(Y).toBase
        let point := Q.toBase.vcomp (schemeStackMap z.left)
        let ι := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫ η.symm
        ∀ (hU : IsDeligneMumford U)
          (sq : TwoCartesianSquareAt (Y := U.toSchPseudofunctor) proj g.left K π₀),
        bigJFixed_coherent_square P.p P.q q g.left γ c sq →
        bigJFixed_curve_at_square P.theory.hU P.theory.hM hU
          hQ.1 (SDM Y.scheme) hT pr[G,Y] sm group point Z δ proj P.theory.F K π₀ g.left
          transport(π,Q.X,ι) over(π,π₀,Q.X,ι) A ew a sq) →
    bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ v A a w ew := by
  intro proj model ew hm hx
  refine (bigJFixed_cartesian_orbit_iff ..).mpr ⟨hm, ?_⟩
  intro D q γ c η he π U π₀ K group point ι hU sq hs
  exact bigJFixed_square_rebase (Q := Q) (y := YS(Y).toBase) z pt (SDM Y.scheme) hQ.1
    hT hW sm act Z δ α l b hz hp P.theory.hU P.theory.hM hU proj P.theory.F K π₀ g.left
    _ _ A ew a sq (hx q γ c η he hU sq hs)

end HodgeAtoms.Stack
