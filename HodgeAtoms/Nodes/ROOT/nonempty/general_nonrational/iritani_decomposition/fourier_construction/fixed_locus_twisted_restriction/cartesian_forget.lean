module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realized_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api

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
  (ew : A ≅ (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
    ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj Z)))


/-- A compatible cartesian presentation exists at every test object. -/
theorem bigJFixed_cartesian_forget
    (h : bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ v A a w ew) :
    bigJFixed_realized_orbit hQ Z pt hW act α g P μ v A a w ew := by
  obtain ⟨hm,hx⟩ := (bigJFixed_cartesian_orbit_iff ..).mp h
  refine (bigJFixed_realized_orbit_iff ..).mpr ⟨hm, ?_⟩
  intro D q γ c η he π U π₀ K group point ι hU
  obtain ⟨sq,hs⟩ := bigJFixed_coherent_pull P.p P.q q g.left γ c
  exact (bigJFixed_curve_action_iff ..).mpr
    ⟨sq,(bigJFixed_curve_at_square_iff ..).mp (hx q γ c η he hU sq hs)⟩

end HodgeAtoms.Stack
