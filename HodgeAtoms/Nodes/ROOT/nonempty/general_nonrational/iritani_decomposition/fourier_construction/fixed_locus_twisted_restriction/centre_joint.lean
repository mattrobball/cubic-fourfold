module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_spectral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_bidual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_transpose
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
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


local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))
variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y : SmoothProjectiveComplexVariety} (Z : D[schemeStack Y.scheme])
  {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
  (hW : IsDeligneMumford GP(J,Y))
  (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
  (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
    (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
  {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
  (x₂ : StackOver.Hom Q M(F,m,β)) (P₂ : PrestableTheory F m β) (i : F.over ⟶ Y.over)
  (U : StableMapUniversalCurve F m β) (hM : IsDeligneMumford M(F,m,β).X)
  (γ : StackInGroupoids.Hom Q.X M(F,m,β).X) (c : Cell(Q.X, M(F,m,β).X; x₂.left, γ))
  (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
  {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
  (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)

include hWt hχ c in
/-- **The central spectrum of the index complex.** Let `l` be the operator of the point
action on the pullback `K` to the fixed locus `F` of a complex `Z` on `Y`, such that the dual
of the realization of the dual of `V j` is a spectral summand of `l` at the weight of `j`
and the dual of zero is one at every other nonzero weight. Let `L` be the index functor of a
prestable theory `P₂` pulled back to the test stack `Q`. Then `L K` with the operator `L l`
is a central orbit, and at every nonzero weight `v` the operator `L l` has a spectral summand
whose dual is the pullback along `γ` of the padded dual index complex of the universal curve
`U` at `v`. -/
theorem bigJFixed_centre_joint :
  let j : StackInGroupoids.Hom (schemeStack F.scheme) (schemeStack Y.scheme) := schemeStackMap i.left
  let K := (dmStackDerivedPullback j (SDM Y.scheme) (SDM F.scheme)).obj Z
  let point := (schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)
  ∀ l : K ⟶ K,
    bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) point Z α j l →
    (∀ a : Wt, ∃ R : Retract (complexDual ((L(schemeStack F.scheme)).obj
        ((normalChartEtaleModule F.scheme).obj (V a).dual.obj))) K,
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left))
          (idx χ a)) K) R) →
    (∀ v : wt, v ≠ 0 → v ∉ Set.range (fun a : Wt => idx χ a) →
      ∃ R : Retract (complexDual (0 : D[schemeStack F.scheme])) K,
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left))
          v) K) R) →
    let L : D[schemeStack F.scheme] ⥤ D[Q.X] :=
      dmStackDerivedPullback P₂.theory.F (SDM F.scheme) P₂.theory.hU ⋙
      (R*(fst(P₂.p,P₂.q),P₂.theory.hM,P₂.theory.hU) :
        D[twoFibreProductStack P₂.p P₂.q] ⥤ D[M(F,m,β).X]) ⋙
      dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1
    let A : Wt → D[M(F,m,β).X] := fun a =>
      complexDual ((R*(U.proj,hM,U.isDeligneMumford)).obj
        ((dmStackDerivedPullback U.f (SDM F.scheme) U.isDeligneMumford).obj
          ((L(schemeStack F.scheme)).obj ((normalChartEtaleModule F.scheme).obj (V a).obj))))
    let Zp : wt → D[M(F,m,β).X] := Function.extend (fun a : Wt => idx χ a) A (fun _ => 0)
    (∃ v₂, bigJFixed_centre_orbit hQ Z pt hW act α i x₂ (L.obj K) (L.map l) v₂) ∧
    ∀ v : wt, v ≠ 0 → ∃ (D : D[Q.X]) (P' : Retract D (L.obj K)),
      bigJFixed_spectral_retract (L.map l - derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) v) (L.obj K)) P' ∧
      Nonempty (complexDual D ≅ (dmStackDerivedPullback γ hM hQ.1).obj (Zp v)) := by
  intro j K point l hl h1 h0
  obtain ⟨μ₂⟩ := P₂.exists_curveModel
  obtain ⟨hκ, hV, g1, g0⟩ := bigJFixed_centre_transpose (D := F.scheme) hWt V
    (fun a => HodgeAtoms.SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme (V a))
    χ hχ l (fun v => derivedUnitAction (Z := schemeStack F.scheme)
      (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) v) K) h1 h0
  have a := bigJFixed_centre_action hQ Z pt hW act α x₂ P₂ i μ₂ l hl
  have b := bigJFixed_centre_spectral P₂ U hM hQ x₂ γ c z (fun a : Wt => idx χ a) hκ
    (fun a : Wt => (normalChartEtaleModule F.scheme).obj (V a).obj) hV l g1 g0
  exact ⟨a, b⟩

end HodgeAtoms.Stack
