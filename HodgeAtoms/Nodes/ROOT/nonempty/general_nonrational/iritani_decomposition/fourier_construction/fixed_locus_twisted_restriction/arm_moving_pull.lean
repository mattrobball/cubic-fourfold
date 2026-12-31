module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adj_triangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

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



open CategoryTheory.Limits
variable {S : Scheme.{0}} {M Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q)
    (F : FppfSliceStack S) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M) (τ : St Q ⟶ St M) (w₁ : St Q ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ τ) (g₀ : St (OnBase F).X ⟶ St (schemeStack (Tor S 1).X.left))
    (g₁ : St Q ⟶ St (schemeStack (Tor S 1).X.left)) {N V K : D[M]}
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj V)))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj K)))
    (a : N ⟶ V)

/-- The moving part of the domain of an arm commutes with pullback. On the fixed stack and on a
test stack over it let the three weights be the torus weights and let the moving part of the
domain be the cone of the moving parts of the absolute and the relative theory. Then a complement
of the fixed domain summand on the fixed stack pulls back to every complement of the fixed domain
summand on the test stack. -/
theorem bigJFixed_arm_moving_pull {T₀ : D[(OnBase F).X]} {T : D[Q]}
    (u₀ : (dmStackDerivedPullback i₀ hM hF).obj N ⟶ (dmStackDerivedPullback i₀ hM hF).obj N)
    (d₀ : (dmStackDerivedPullback i₀ hM hF).obj V ⟶ (dmStackDerivedPullback i₀ hM hF).obj V)
    (t₀ : (dmStackDerivedPullback i₀ hM hF).obj K ⟶ (dmStackDerivedPullback i₀ hM hF).obj K)
    (y₀ : T₀ ⟶ T₀)
    (h₁ : bigJFixed_series_torus hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₁ u₀)
    (h₂ : bigJFixed_series_torus hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₂ d₀)
    (h₃ : bigJFixed_series_torus hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₃ t₀)
    (mov₀ : bigJFixed_series_moving u₀ d₀ t₀ y₀ ((dmStackDerivedPullback i₀ hM hF).map a))
    {X₀ B : D[(OnBase F).X]} (P₀ : Retract X₀ T₀) (k₀ : X₀ ⊞ B ≅ T₀)
    (s₀ : let x := y₀ -
          derivedUnitAction (Z := (OnBase F).X)
            (dmMonomialEndo g₀ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) T₀
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P₀)
    (r₀ : k₀.inv ≫ biprod.fst = P₀.r)
    (u : (dmStackDerivedPullback τ hM hQ).obj N ⟶ (dmStackDerivedPullback τ hM hQ).obj N)
    (d : (dmStackDerivedPullback τ hM hQ).obj V ⟶ (dmStackDerivedPullback τ hM hQ).obj V)
    (t : (dmStackDerivedPullback τ hM hQ).obj K ⟶ (dmStackDerivedPullback τ hM hQ).obj K)
    (y : T ⟶ T)
    (l₁ : bigJFixed_series_torus hM hQ F hF i₀ τ w₁ c₁ g₁ e₁ u)
    (l₂ : bigJFixed_series_torus hM hQ F hF i₀ τ w₁ c₁ g₁ e₂ d)
    (l₃ : bigJFixed_series_torus hM hQ F hF i₀ τ w₁ c₁ g₁ e₃ t)
    (mov : bigJFixed_series_moving u d t y ((dmStackDerivedPullback τ hM hQ).map a))
    {X₄ N₄ : D[Q]} (P₄ : Retract X₄ T) (k₄ : X₄ ⊞ N₄ ≅ T)
    (s₄ : let x := y -
          derivedUnitAction (Z := Q)
            (dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) T
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P₄)
    (r₄ : k₄.inv ≫ biprod.fst = P₄.r) :
    Nonempty ((dmStackDerivedPullback w₁ hF hQ).obj B ≅ N₄) := by
  let H := dmStackDerivedPullback i₀ hM hF
  let W₁ := mkSplitTorusWeightSummandsObjData 1 F hF (H.obj N) e₁
  let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF (H.obj V) e₂
  let W₃ := mkSplitTorusWeightSummandsObjData 1 F hF (H.obj K) e₃
  have q₁ := bigJFixed_spectral_projector ((bigJFixed_series_torus_iff ..).mp h₁ 1 W₁)
    (bigJFixed_unit_projector hM hF i₀ N (W₁.split 1))
  have q₂ := bigJFixed_spectral_projector ((bigJFixed_series_torus_iff ..).mp h₂ 1 W₂)
    (bigJFixed_unit_projector hM hF i₀ V (W₂.split 1))
  have q₃ := bigJFixed_spectral_projector ((bigJFixed_series_torus_iff ..).mp h₃ 1 W₃)
    (bigJFixed_unit_projector hM hF i₀ K (W₃.split 1))
  have p₁ := (bigJFixed_series_torus_iff ..).mp l₁ 1 W₁
  have p₂ := (bigJFixed_series_torus_iff ..).mp l₂ 1 W₂
  have p₃ := (bigJFixed_series_torus_iff ..).mp l₃ 1 W₃
  obtain ⟨v₁,v₁',v₁''⟩ := (bigJFixed_spectral_retract_iff ..).mp q₁
  obtain ⟨v₂,v₂',v₂''⟩ := (bigJFixed_spectral_retract_iff ..).mp q₂
  obtain ⟨N₁,k₁,m₁,m₁',-⟩ := bigJFixed_domain_complement (W₁.split 1) _ v₁ v₁' v₁''
  obtain ⟨N₂,k₂,m₂,m₂',-⟩ := bigJFixed_domain_complement (W₂.split 1) _ v₂ v₂' v₂''
  obtain ⟨β,γ,tri⟩ := (bigJFixed_series_moving_iff ..).mp mov₀ _ (W₁.split 1) (W₂.split 1)
    (W₃.split 1) P₀ q₁ q₂ q₃ s₀ k₁ k₂ k₀ m₁ m₁' m₂ m₂' r₀
  let η := inducedEtaleRingedToposMorphism w₁ hF hQ
  let J := dmStackDerivedPullback w₁ hF hQ
  let cs := unboundedTotalDirectImageCommShift η
  let ch : J.CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj.leftAdjointCommShift ℤ
  have htri : J.IsTriangulated := bigJFixed_adj_triangulated w₁ hF hQ
  exact bigJFixed_moving_pull H J (dmStackDerivedPullback τ hM hQ)
    (dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hM hQ) a (W₁.split 1) (W₂.split 1)
    k₁ m₁ m₁' k₂ m₂ m₂' tri (fun l l' b b' c c' =>
      (bigJFixed_series_moving_iff ..).mp mov _ _ _ _ P₄ p₁ p₂ p₃ s₄ l l' k₄ b b' c c' r₄)

end HodgeAtoms.Stack
