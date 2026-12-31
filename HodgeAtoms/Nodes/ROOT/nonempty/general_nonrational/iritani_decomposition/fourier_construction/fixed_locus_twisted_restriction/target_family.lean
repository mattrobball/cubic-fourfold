module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_target_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fix_scalar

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

open scoped MonObj
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
set_option cleanup.letToHave false


local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)



local notation "IsoT" => (Iso₀).hom.hom.hom
local notation "TV" => (Torus).X
local notation "TZ" => (splitTorusOver SpecC (ULift.{0} (Fin 1))).X
local notation "Rep(" Y ")" => (⟨schemeStack (Over.left Y),schemeStackMap (Over.hom Y)⟩ : StackOver SpecC)
local notation "sd(" Y ")" => schemeStack_isDeligneMumford Y
local notation "bas" => (sd(SpecC)).isAlgebraicStack

/-- Restricting along any factorization gives the same tangent action
at the chosen point, with the same cotangent descent on the target. -/
theorem bigJFixed_target_family (Y : Over SpecC) [ModObj (T₀).X Y]
    (z : Over.mk (𝟙 SpecC) ⟶ TZ) (ρ : Torus ⟶ Torus)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.hom))
    {K : D[schemeStack Y.left]} (φ : K ≅ A.cotangentObject sd(Y.left) bas)
    (hK : IsBundleComplex K)
    (hU : IsDeligneMumford (groupSchemeActionProduct TV Rep(Y)).X)
    (hV : IsAlgebraicStack (groupSchemeActionProduct TV Base(SpecC)).X) :
    let t := z ≫ IsoT
    let pt := t ≫ ρ.hom.hom
    let a := (SemiCartesianMonoidalCategory.toUnit Y ≫ (pt ≫ (chr ≫ cochr).hom.hom)) • (𝟙 Y)
    let u := schemeStackMap a.left
    let y := schemeStackMap Y.hom
    ∀ (eu : u ≫ y ≅ y ≫ 𝟙 (St (schemeStack SpecC))),
    let id₀ := Pseudofunctor.StrongTrans.id (St (schemeStack Y.left))
    let I := dmStackDerivedPullback id₀ sd(Y.left) sd(Y.left)
    let U := dmStackDerivedPullback u sd(Y.left) sd(Y.left)
    let d := (RelativeDmCotangentDescent sd(Y.left) sd(Y.left) bas bas y y u (𝟙 _) eu A A).val
    ∀ [IsIso d],
    letI := bigJFixed_dualPullback_isIso sd(Y.left) sd(Y.left) id₀ hK
    let v := I.map φ.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack Y.left) sd(Y.left)).hom.app
      (A.cotangentObject sd(Y.left) bas) ≫ inv d ≫ U.map φ.inv
    let b := dualPullback sd(Y.left) sd(Y.left) u K ≫ complexDualMap v ≫ inv (dualPullback sd(Y.left) sd(Y.left) id₀ K)
    bigJFixed_target_covers Y z ρ A φ u b := by
  intro t pt a u y eu id₀ I U d _ v b
  apply (bigJFixed_target_covers_iff ..).mpr
  intro M y₀ p original τ δ h
  let : ModObj TV Y := liftedTorusModObj Y
  have chg := bigJFixed_scheme_target_change δ Y
  have w₀ := bigJFixed_lift_section Y z τ δ ρ h
  let : ModObj TV Y := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 Torus : Torus ⟶ Torus).hom.hom Y =
      (inferInstance : ModObj TV Y) := bigJFixed_scalar_id Torus Y
  dsimp only at w₀
  rw [hid] at w₀
  intro act σ
  refine ⟨chg,?_⟩
  obtain ⟨w,ep,hw,⟨ha⟩,_⟩ := w₀
  have r := bigJFixed_target_at act (t ≫ τ.hom.hom) sd(Y.left) bas hU hV A hK φ u eu w ep ha hw
  obtain ⟨s,hs,m,B,_,β,hβ,_,hb⟩ := r
  refine ⟨s,hs,m,B,hU,hV,β,hβ,?_⟩
  have e : (z ≫ σ) ≫ IsoT = t ≫ τ.hom.hom := by
    have e' : (Iso₀).inv.hom.hom ≫ IsoT = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) (Iso₀).inv_hom_id
    change (z ≫ ((IsoT ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom)) ≫ IsoT = (z ≫ IsoT) ≫ τ.hom.hom
    rw [Category.assoc,Category.assoc (IsoT ≫ τ.hom.hom),e',Category.comp_id,Category.assoc]
  have e₁ : (z ≫ σ).left ≫ (IsoT).left = (t ≫ τ.hom.hom).left :=
    congrArg (fun f => f.left) e
  rw [e₁]
  exact hb

end HodgeAtoms.Stack
