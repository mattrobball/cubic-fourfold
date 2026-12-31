module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u

set_option backward.isDefEq.respectTransparency false

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)

/-- The three actions at a common point have the prescribed spectral
retracts after pullback along the specified comparison. -/
structure BigJFixedWeightTest {S : Scheme.{0}} {M Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q) (τ : St Q ⟶ St M)
    (N V K₀ : D[M])
    (F : FppfSliceStack S) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M) (w₁ : St Q ⟶ St (OnBase F).X) (c₁ : w₁ ≫ i₀ ≅ τ)
    (g₁ : St Q ⟶ St (schemeStack (Tor S 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj V)))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj K₀)))
    {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (p a : St Z ⟶ St M) (j : St Q ⟶ St Z) (jp : j ≫ p ≅ τ) (ja : j ≫ a ≅ τ)
    (δ₁ : (dmStackDerivedPullback p hM hZ).obj N ≅ (dmStackDerivedPullback a hM hZ).obj N)
    (δ₂ : (dmStackDerivedPullback p hM hZ).obj V ≅ (dmStackDerivedPullback a hM hZ).obj V)
    (δ₃ : (dmStackDerivedPullback p hM hZ).obj K₀ ≅ (dmStackDerivedPullback a hM hZ).obj K₀) : Prop where
  spectral :
    let L := dmStackDerivedPullback j hZ hQ
    let ep' := dmEtaleDerivedTriangleComparison p j τ jp hZ hM hQ
    let ea' := dmEtaleDerivedTriangleComparison a j τ ja hZ hM hQ
    let u₀ := ep'.inv.app N ≫ L.map δ₁.hom ≫ ea'.hom.app N
    let v₀ := ep'.inv.app V ≫ L.map δ₂.hom ≫ ea'.hom.app V
    let k := ep'.inv.app K₀ ≫ L.map δ₃.hom ≫ ea'.hom.app K₀
    let H := dmStackDerivedPullback i₀ hM hF
    let H₀ := dmStackDerivedPullback τ hM hQ
    let U₀ := H₀.obj N
    let V₀ := H₀.obj V
    let cmp := dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hM hQ
    let J := dmStackDerivedPullback w₁ hF hQ
    ∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF (H.obj N) e₁)
      (W₂ : SplitTorusWeightSummandsObjData 1 F hF (H.obj V) e₂)
      (W₃ : SplitTorusWeightSummandsObjData 1 F hF (H.obj K₀) e₃)
      (χ : TauCeti.SplitTorus.characterGroup (Fin 1)),
    let σ := dmMonomialEndo g₁ χ
    let P₁ := ((W₁.split χ).map J).trans (cmp.app N).retract
    let P₂ := ((W₂.split χ).map J).trans (cmp.app V).retract
    let P₃ := ((W₃.split χ).map J).trans (cmp.app K₀).retract
    bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Q) σ U₀) P₁ ∧
    bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Q) σ V₀) P₂ ∧
    bigJFixed_spectral_retract (k - derivedUnitAction (Z := Q) σ (H₀.obj K₀)) P₃

end HodgeAtoms.Stack
