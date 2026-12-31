module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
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


set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism


/-- Projecting a marked evaluation to the fixed target kills the moving
summand of the section complex. -/
theorem bigJFixed_fixed_value (hZ : IsBundleComplex Z)
    (hf : M(Y,k,β).toBase = P.p.vcomp P.theory.b)
    (orb : bigJFixed_marked_orbit hQ Z pt hW act α g P μ v A a w)
    (j : Fin k) {F : Scheme.{0}} (hF : IsDeligneMumford (schemeStack F))
    (y : F ⟶ base)
    (i : StackInGroupoids.Hom (schemeStack F) (schemeStack Y.scheme))
    (t : StackInGroupoids.Hom Q.X (schemeStack F))
    (ht : Cell(Q.X,schemeStack base;t.vcomp (schemeStackMap y),Q.toBase))
    (ζ : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,β,𝟙 Y.over,j),t.vcomp i))
    (b : (dmStackDerivedPullback i (SDM Y.scheme) hF).obj Z ⟶
      (dmStackDerivedPullback i (SDM Y.scheme) hF).obj Z)
    (hb : bigJFixed_node_action hF (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) ((schemeStackMap y).vcomp (schemeStackMap pt.left)) Z α i b)
    {X : D[Q.X]} (S : Retract X A) (hs : bigJFixed_spectral_retract (a - 𝟙 _) S)
    {B : D[schemeStack F]} (R : Retract B ((dmStackDerivedPullback i (SDM Y.scheme) hF).obj Z))
    (hr : bigJFixed_spectral_retract (b - 𝟙 _) R) :
    (𝟙 _ - S.r ≫ S.i) ≫ w j (t.vcomp i) ζ ≫ (dmDerivedPullbackCompIso i t (SDM Y.scheme) hF hQ.1).hom.app Z ≫
      (dmStackDerivedPullback t hF hQ.1).map R.r = 0 := by
  let L := dmStackDerivedPullback t hF hQ.1
  let C := dmDerivedPullbackCompIso i t (SDM Y.scheme) hF hQ.1
  let hp := (Bicategory.associator (B := SchPseudofunctor.{0}) t (schemeStackMap y) (schemeStackMap pt.left)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ht (schemeStackMap pt.left)
  have hu := bigJFixed_node_pull hF (SDM Y.scheme) hW _ _ _ _ Z α i b hb
    hQ.1 t _ hp (t.vcomp i) (Iso.refl _)
  have hid : dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (t.vcomp i)) = Iso.refl _ := by
    apply Iso.ext
    apply NatTrans.ext
    funext D
    exact dmEtaleDerivedTwoMorphism_refl_app _ _ _ D
  erw [hid,Iso.trans_refl] at hu
  let m := w j (t.vcomp i) ζ
  have he : a ≫ m = m ≫ C.hom.app Z ≫ L.map b ≫ C.inv.app Z :=
    bigJFixed_marked_value hQ Z pt hW act α g P μ v A a w hZ hf orb j _ ζ _ hu
  obtain ⟨_,r,_⟩ := (bigJFixed_spectral_retract_iff ..).mp hr
  have r' : b ≫ R.r = R.r := by
    rw [Preadditive.sub_comp,Category.id_comp] at r
    exact sub_eq_zero.mp r
  let f := m ≫ C.hom.app Z ≫ L.map R.r
  have h : (a - 𝟙 _) ≫ f = 0 := by
    unfold f
    rw [Preadditive.sub_comp,Category.id_comp,← Category.assoc a,he]
    simp only [Category.assoc,Iso.inv_hom_id_app_assoc,← Functor.map_comp,r',sub_self]
  obtain ⟨_,r₀,iso⟩ := (bigJFixed_spectral_retract_iff ..).mp hs
  change (𝟙 _ - S.r ≫ S.i) ≫ f = 0
  apply (cancel_epi ((a - 𝟙 _) + S.r ≫ S.i)).mp
  rw [Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub,Preadditive.add_comp,h,zero_add,
    Preadditive.add_comp]
  simp only [Category.assoc, reassoc_of% r₀, zero_comp, zero_add, reassoc_of% S.retract, sub_self, comp_zero]

end HodgeAtoms.Stack
