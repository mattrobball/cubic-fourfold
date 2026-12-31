module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_at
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

/-- Restrict the two obstruction maps on the source before specializing
the source to the marked action. All three tests use the same point. -/
theorem bigJFixed_source_section {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : St E ⟶ St (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack E)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨E,h⟩)
    {f : St X ⟶ St E} {τ : St Y ⟶ St X}
    {z : St X ⟶ St (schemeStack S)} (hz : z = f.vcomp h)
    (R : RelativePerfectObstructionTheory f hX hB)
    (J : RelativeDmCotangentPresentation z)
    (U : StackCotangentTransitivityForComposite f h hX hB hS R.presentation (hz ▸ J))
    (A : StableMapAbsoluteObstructionTheory f h z hz hX hB hS R J U)
    (ha' : J.base = schemeStackSmoothAtlas S)
    {M : DerivedCategory (DifferentialStackModules X)}
    (hm : PerfectAmplitudeComplex X hX M)
    (e₀ : M ≅ A.homotopyFiber.fiber)
    (r₀ : M ⟶ J.cotangentObject hX hS)
    (hr₀ : HEq r₀ (e₀.hom ≫ A.morphism))
    {g₂ : St X ⟶ St X}
    (u₂ : g₂ ≫ f ≅ f ≫ 𝟙 (St E))
    (b : τ ≫ g₂ ≅ τ) (η : τ ≫ f ≅ τ ≫ f)
    (H : ∀ T x, cellAt u₂.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt (ρ_ (τ ≫ f)).symm.hom T x ≫
        cellAt η.hom T x = (f.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt (ρ_ (τ ≫ f)).symm.hom T x) :
    let q := τ ≫ f
    let c := (ρ_ q).symm
    let H₀ := dmStackDerivedPullback τ hX hY
    let K := J.cotangentObject hX hS
    let U₀ := H₀.obj M
    let V₀ := H₀.obj (DerivedCategory.Q.obj R.resolution)
    let r := H₀.map r₀
    let l := H₀.map R.morphism
    let a := H₀.map (e₀.hom ≫ A.homotopyFiber.inclusion)
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    ∀ (u₀ : U₀ ⟶ U₀) (v₀ : V₀ ⟶ V₀) (k d : H₀.obj K ⟶ H₀.obj K),
    u₀ ≫ a = a ≫ v₀ → u₀ ≫ r = r ≫ k → d ≫ k = 𝟙 _ →
    (∀ u : g₂ ≫ z ≅ z ≫ 𝟙 _,
      (dmEtaleDerivedTriangleComparison g₂ τ τ b hX hX hY).inv.app K ≫
        H₀.map (RelativeDmCotangentDescent hX hX hS hS z z g₂ (𝟙 _) u J J).val = d) →
    (∀ D : RelativeDmCotangentPresentation q,
      let δ := (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c R.presentation D).val
      let v := (dmDerivedPullbackIdentityIso Y hY).inv.app (D.cotangentObject hY hB) ≫
        (RelativeDmCotangentDescent hY hY hB hB q q (𝟙 _) (𝟙 _) t D D).val
      v₀ ≫ l ≫ δ = (l ≫ δ) ≫ v) →
    let V := DerivedCategory.Q.obj R.resolution
    ∀ (F : FppfSliceStack S) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St X) (w₁ : St Y ⟶ St (OnBase F).X) (c₁ : w₁ ≫ i₀ ≅ τ)
    (g₁ : St Y ⟶ St (schemeStack (Tor S 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ hX hF).obj M)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ hX hF).obj V)))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ hX hF).obj K))),
    let H := dmStackDerivedPullback i₀ hX hF
    (let cmp := dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hX hY
    let J₁ := dmStackDerivedPullback w₁ hF hY
    ∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF (H.obj M) e₁)
      (W₂ : SplitTorusWeightSummandsObjData 1 F hF (H.obj V) e₂)
      (W₃ : SplitTorusWeightSummandsObjData 1 F hF (H.obj K) e₃)
      (χ : TauCeti.SplitTorus.characterGroup (Fin 1)),
    let σ := dmMonomialEndo g₁ χ
    let P₁ := ((W₁.split χ).map J₁).trans (cmp.app M).retract
    let P₂ := ((W₂.split χ).map J₁).trans (cmp.app V).retract
    let P₃ := ((W₃.split χ).map J₁).trans (cmp.app K).retract
    bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Y) σ U₀) P₁ ∧
    bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Y) σ V₀) P₂ ∧
    bigJFixed_spectral_retract (k - derivedUnitAction (Z := Y) σ (H₀.obj K)) P₃) →
    BigJFixedMarkedOutput hX hB hS hY h f τ η R.presentation r₀ R.morphism
      (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity
      (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') d F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ := by
  intro q c H₀ K U₀ V₀ r l a t u₀ v₀ k d ha hk hd he hv V F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ J₁ spec
  exact bigJFixed_marked_at (M := X) (B := E) (Q := Y) hX hB hS hY h f τ η R.presentation
    r₀ R.morphism (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity
    (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') d F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ u₀ v₀ k spec
    (bigJFixed_source_all h hX hY hB hS hs hz R J U A ha' hm e₀ r₀ hr₀ u₂ c b η H
      u₀ v₀ k d ha hk hd he hv)

end HodgeAtoms.Stack
