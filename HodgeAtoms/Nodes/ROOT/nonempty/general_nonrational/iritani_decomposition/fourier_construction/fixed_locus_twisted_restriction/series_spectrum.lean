module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_face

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


local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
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


variable {S : Scheme.{0}} {M B Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
    (hQ : IsDeligneMumford Q) (b : St B ⟶ St (schemeStack S))
    (g : St M ⟶ St B) (τ : St Q ⟶ St M) (η : τ ≫ g ≅ τ ≫ g)
    (R : RelativeDmCotangentPresentation g)
    {z : St M ⟶ St (schemeStack S)} (J : RelativeDmCotangentPresentation z)
    {N V L : D[M]} (r' : N ⟶ (J.cotangentObject hM hS)) (l' : V ⟶ R.cotangentObject hM hB)
    (a' : N ⟶ V) (tr : R.cotangentObject hM hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (d : (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS) ⟶ (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS))
    (u₀ : (dmStackDerivedPullback τ hM hQ).obj N ⟶ (dmStackDerivedPullback τ hM hQ).obj N)
    (v₀ : (dmStackDerivedPullback τ hM hQ).obj V ⟶ (dmStackDerivedPullback τ hM hQ).obj V)
    (k : (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS) ⟶
      (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS))

/-- A marked profile gives, on one transitivity triangle, the equivariance and absolute squares of
the obstruction arrow on dual sections, and the weight summand of the domain at every scalar. -/
theorem bigJFixed_series_spectrum
    (h : bigJFixed_series_profile hM hB hS hQ b g τ η R J r' l' a' tr out d u₀ v₀ k)
    {W₀ : D[Q]} (Θ : (dmStackDerivedPullback τ hM hQ).obj V ≅ W₀) :
  let f := τ ≫ g
  let c := (ρ_ f).symm
  let H₀ := dmStackDerivedPullback τ hM hQ
  let U₀ := H₀.obj N
  let V₀ := H₀.obj V
  let r := H₀.map r'
  let a₀ := H₀.map a'
  let t₀ := (λ_ f) ≪≫ η ≪≫ (ρ_ f).symm
  let p' := inducedEtaleRingedToposMorphism τ hM hQ
  letI := unboundedTotalDirectImageCommShift p'
  letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p').derivedAdj.leftAdjointCommShift ℤ
  let S₀ := H₀.obj (L⟦(1 : ℤ)⟧)
  let j₀ := H₀.map (out) ≫ (H₀.commShiftIso 1).hom.app N
  ∃ (F₀ : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ b))
    (Z : StackCotangentTransitivityForComposite f b hQ hB hS F₀ F')
    (_hd : F'.base = schemeStackSmoothAtlas S)
    (y : Z.pullback⟦(1 : ℤ)⟧ ⟶ Z.pullback⟦(1 : ℤ)⟧) (j : S₀ ≅ Z.pullback⟦(1 : ℤ)⟧)
    (w : τ ≫ z ≅ (f ≫ b) ≫ 𝟙 _),
  let v := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F₀.cotangentObject hQ hB) ≫
    (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _) t₀ F₀ F₀).val
  let g₀ := relativeDmCotangentChangeBaseMap b _ Z.chartComparison hQ hB hS
  let δ := (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c R F₀).val
  let φ := r ≫ (RelativeDmCotangentDescent hM hQ hS hS z (f ≫ b) τ (𝟙 _) w J F').val
  let ψ := Θ.inv ≫ H₀.map l' ≫ δ
  (𝟙 _ ≫ g₀ = g₀ ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y ∧
    y ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧') ∧
  a₀ ≫ Θ.hom ≫ ψ = φ ≫ g₀ ∧ j₀ ≫ φ⟦(1 : ℤ)⟧' = j.hom ≫ Z.middle ∧
  bigJFixed_series_moving u₀ v₀ k y a₀ ∧
  ∀ (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))) ⟶
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))))
  {X₁ X₂ X₃ : D[Q]}
  (P₁ : Retract X₁ U₀) (P₂ : Retract X₂ V₀) (P₃ : Retract X₃ (H₀.obj (J.cotangentObject hM hS))),
  bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Q) σ U₀) P₁ →
  bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Q) σ V₀) P₂ →
  bigJFixed_spectral_retract (k - derivedUnitAction (Z := Q) σ (H₀.obj (J.cotangentObject hM hS))) P₃ →
  ∃ (W : D[Q]) (P₄ : Retract W (Z.pullback⟦(1 : ℤ)⟧)),
    bigJFixed_series_summand P₁ P₂ P₄ a₀ j₀ j Θ ψ Z.transitivity
      (v₀ - derivedUnitAction (Z := Q) σ V₀)
      (y - derivedUnitAction (Z := Q) σ (Z.pullback⟦(1 : ℤ)⟧)) := by
  intro f c H₀ U₀ V₀ r a₀ t₀ p' S₀ j₀
  let b₀ := H₀.map l' ≫ H₀.map tr
  let := unboundedTotalDirectImageCommShift p'
  let : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p').derivedAdj.leftAdjointCommShift ℤ
  obtain ⟨full,F₀,F',Z,hd,y,e,⟨h1,h2,h3,-⟩,ht,⟨w,ha,hj⟩,H⟩ := (bigJFixed_series_profile_iff ..).mp h
  refine ⟨F₀,F',Z,hd,y.hom⟦(1 : ℤ)⟧',
    (H₀.commShiftIso 1).app L ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e,w,?_⟩
  intro v g₀ δ φ ψ
  refine ⟨⟨h1,h2,h3⟩,?_,hj,?_,?_⟩
  · refine Eq.trans ?_ ha
    unfold ψ
    rw [Iso.hom_inv_id_assoc]
  · refine (bigJFixed_series_moving_iff ..).mpr ?_
    intro σ X₁ X₂ X₃ X₄ P₁ P₂ P₃ Q₄ q₁ q₂ q₃ q₄ N₁ N₂ N₄ k₁ k₂ k₄ h₁ h₁' h₂ h₂' h₄'
    obtain ⟨W,P,P₄,hb,hc,hs,-,hi,h12,-,-,-⟩ := H σ P₁ P₂ P₃ q₁ q₂ q₃
    obtain ⟨g,hg,-,-⟩ := bigJFixed_spectral_vertex hs q₄ (𝟙 _)
    have proj := bigJFixed_spectral_retract_unique hs q₄
    let e' := (H₀.commShiftIso 1).app L ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    refine bigJFixed_moving_triangle P₁ P₂ P Q₄ e' full h12 hb hc ?_ k₁ h₁ h₁' k₂ h₂ h₂' k₄ h₄'
    have eq : (P.i ≫ e'.hom ≫ P₄.r) ≫ g.hom = P.i ≫ e'.hom ≫ Q₄.r := by
      rw [hg,Category.assoc,Category.assoc,← Category.assoc P₄.r,proj,Category.assoc,Q₄.retract,
        Category.comp_id]
    rw [← eq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi inferInstance
  intro σ X₁ X₂ X₃ P₁ P₂ P₃ q₁ q₂ q₃
  obtain ⟨W,P,P₄,hb,hc,hs,he,hi,h12,-,tri,-⟩ := H σ P₁ P₂ P₃ q₁ q₂ q₃
  have hf := (bigJFixed_series_face Θ (H₀.map l') (H₀.map tr) _ δ Z.transitivity (𝟙 _) (𝟙 _) (𝟙 _) ht
    ((Category.id_comp _).trans (Category.comp_id _).symm)).1
  exact ⟨W,P₄,(bigJFixed_series_summand_iff ..).mpr ⟨q₂,hs,
    bigJFixed_series_restrict P₁ P₂ P P₄ a₀ b₀ j₀ _ Θ ψ Z.transitivity hf hb hc he hi h12 tri⟩⟩

end HodgeAtoms.Stack
