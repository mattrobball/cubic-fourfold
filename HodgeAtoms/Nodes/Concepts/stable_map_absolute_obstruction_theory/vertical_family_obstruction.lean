module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_family_low_degree
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_family_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_resolution

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Pretriangulated CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local infixr:70 " ⊗ " => MonoidalCategoryStruct.tensorObj
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Obs(" F "," π "," hY "," hU "," hM "," p "," hB ")" => relativeMapObstructionComplex F π hY hU hM
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap p) hB hY).structureMap).1

/-- The obstruction complex of a family over the curves of the base has a resolution by finite locally
free sheaves in degrees minus one and zero, and the obstruction morphism has the two properties of an
obstruction theory. -/
theorem verticalFamilyObstruction
    {Y B S : Scheme.{0}} (f : Y ⟶ S) (p : Y ⟶ B) (b : B ⟶ S)
    [Smooth f] [Smooth p] [Smooth b] (hf : p ≫ b = f)
    {M U B₁ B₂ C₁ C₂ : StackInGroupoids.{0}} (s : St[M] ⟶ St[schemeStack S])
    (v : St[M] ⟶ St[schemeStack B]) (π : St[U] ⟶ St[M])
    {n₁ : ℤ} {p₁ : St[M] ⟶ St[B₁]} {p₂ : St[M] ⟶ St[B₂]}
    {q₁ : St[C₁] ⟶ St[B₁]} {q₂ : St[C₂] ⟶ St[B₂]}
    {ρ₁ : St[U] ⟶ St[C₁]} {ρ₂ : St[U] ⟶ St[C₂]}
    (e₁ : π ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π ≫ p₂ ≅ ρ₂ ≫ q₂)
    {is₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D₁ : StableMapRelativePOTData (U := U) f n₁ ⟨M,s⟩ p₁ q₁ π ρ₁ e₁ is₁)
    (hB₂ : IsAlgebraicStack B₂) (hC₂ : IsAlgebraicStack C₂)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (h₂ : St[C₂] ⟶ St[schemeStack B]) (eF₂ : D₁.F ≫ schemeStackMap p ≅ ρ₂ ≫ h₂)
    (ev : D₁.F ≫ schemeStackMap p ≅ π ≫ v)
    (i : St[B₂] ⟶ St[B₁]) (j : St[C₂] ⟶ St[C₁])
    (e : 𝟙 St[M] ≫ p₁ ≅ p₂ ≫ i) (d : 𝟙 St[U] ≫ ρ₁ ≅ ρ₂ ≫ j)
    (β : q₂ ≫ i ≅ j ≫ q₁) (δ : h₂ ≫ schemeStackMap b ≅ j ≫ D₁.h)
    (coh : Bicategory.whiskerRightIso (ρ_ π ≪≫ (λ_ π).symm) p₁ ≪≫
        ((α_ (𝟙 St[U]) π p₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) e₁ ≪≫
          (α_ (𝟙 St[U]) ρ₁ q₁).symm ≪≫ Bicategory.whiskerRightIso d q₁ ≪≫ α_ ρ₂ j q₁) =
      ((α_ π (𝟙 St[M]) p₁) ≪≫ Bicategory.whiskerLeftIso π e ≪≫
        (α_ π p₂ i).symm ≪≫ Bicategory.whiskerRightIso e₂ i ≪≫ α_ ρ₂ q₂ i) ≪≫
        Bicategory.whiskerLeftIso ρ₂ β)
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hsch : ∀ (V : Scheme.{0}) (w : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π w) (Z : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj Z))
    (hr : IsRepresentableWith (fun _ _ _ => True) π)
    (htr : IsIso (D₁.system.descent π D₁.hU D₁.hM D₁.hc).data.trace)
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ k, StackInGroupoids.Hom (schemeStack (T k)) M)
    (htC : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (t k))
    (hcov : (etaleTopology M.toSchPseudofunctor).CoversTop
      (fun k => ⟨AlgSpace.ofScheme.obj (T k), t k, htC k⟩))
    (ct : ∀ k, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T k))))
    (dt : ∀ k, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T k)))
    {X : Scheme.{0}} (g : X ⟶ S)
    (chart : ∀ k, ∃ (Z : Scheme.{0}) (a : Z ⟶ B) (_ : Etale a)
      (l : StackInGroupoids.Hom (schemeStack (T k)) (schemeStack Z)),
      Nonempty (t k ≫ v ≅ l ≫ schemeStackMap a) ∧
      ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _)
    (hi : IsRepresentableWith (HoldsViaSome @Smooth) i)
    (r₂ : St[B₂] ⟶ St[schemeStack B]) (r₁ : St[B₁] ⟶ St[schemeStack S])
    (cart : IsTwoCartesian i r₂ r₁ (schemeStackMap b)) (hv : Nonempty (v ≅ p₂ ≫ r₂))
    (flat : IsRepresentableWith (HoldsViaSome @Flat) q₂)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison ((π.app ⟨op Z⟩).toFunctor) ((ρ₂.app ⟨op Z⟩).toFunctor)
        ((p₂.app ⟨op Z⟩).toFunctor) ((q₂.app ⟨op Z⟩).toFunctor)
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ ⟨op Z⟩))).IsEquivalence)
    (sM : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ)))) :
    (∃ (R₀ : CochainComplex (DifferentialStackModules M) ℤ) (_ : R₀.IsStrictlyGE (-1))
      (_ : R₀.IsStrictlyLE 0)
      (_ : ∀ k : ℤ, k = -1 ∨ k = 0 → SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing St[M])) (R₀.X k)),
      Nonempty (DerivedCategory.Q.obj R₀ ≅ Obs(D₁.F, π, (SDM Y), D₁.hU, D₁.hM, p, (SDM B)))) ∧
    (StableMapObstructionComplexWith p p₂ q₂ π ρ₂ e₂ D₁.hM D₁.hU hB₂ hC₂ hρ₂ h₂ D₁.F eF₂
        D₁.system D₁.hc (fun condition => ∀ a a' aS, condition a a' aS) (fun _ _ _ _ => True) →
      StableMapObstructionComplexWith p p₂ q₂ π ρ₂ e₂ D₁.hM D₁.hU hB₂ hC₂ hρ₂ h₂ D₁.F eF₂
        D₁.system D₁.hc (fun condition => ∀ a a' aS, condition a a' aS)
        (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules M) 0).map φ) ∧
          Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules M) (-1)).map φ))) := by
  constructor
  · have hd := cotangentMorphismDescentOnSquare_of_cartesian p D₁.hM D₁.hU hB₂ hC₂ p₂ q₂ π ρ₂ e₂
      flat hcart (SDM Y) (SDM B) hρ₂ h₂ D₁.F eF₂ D₁.system D₁.hc D₁.valid.2.2.2.1 sM
    have h1 := (cotangentMorphismDescentOnSquare_iff p p₂ q₂ π ρ₂ e₂ D₁.hM D₁.hU hB₂ hC₂ (SDM Y)
      (SDM B) hρ₂ h₂ D₁.F eF₂ D₁.system D₁.hc).mp hd
    have hiso := EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex _ _ _ _ _ _ _ _
      h1.1
    let a₂ := hB₂.nonempty_smoothAtlas.some
    let a₂' := hC₂.nonempty_smoothAtlas.some
    let aS₂ := schemeStackSmoothAtlas B
    refine h1.2.elim fun hbc h2 => h2.elim fun hproj _ => ?_
    have tri := verticalFamilyTriangle f p b hf s v π e₁ e₂ D₁ hB₂ hC₂ hρ₂ h₂ eF₂ a₂ a₂' aS₂ ev i j e d β δ coh cx cs dx ds hsch hr htr T t htC hcov ct dt g chart (hbc a₂ a₂') (hproj a₂)
    refine tri.elim fun V h => h.elim fun hV h => h.elim fun iK h => h.elim fun k h =>
      h.elim fun u h => h.elim fun w h => ?_
    have res := verticalFamilyResolution D₁.pot.boundedBelow D₁.pot.boundedAbove
      D₁.pot.finiteLocallyFreeMinusOne D₁.pot.finiteLocallyFreeZero hV h.1
    exact res.elim fun R₀ h => h.elim fun g₀ h => h.elim fun l₀ h => h.elim fun f₀ h =>
      ⟨R₀, g₀, l₀, f₀, h.elim fun x => hiso.elim fun y => ⟨x ≪≫ y⟩⟩
  · intro h
    have h1 := (stableMapObstructionComplexWith_iff p p₂ q₂ π ρ₂ e₂ D₁.hM D₁.hU hB₂ hC₂ hρ₂ h₂ D₁.F
      eF₂ D₁.system D₁.hc _ _).mp h
    refine (stableMapObstructionComplexWith_iff p p₂ q₂ π ρ₂ e₂ D₁.hM D₁.hU hB₂ hC₂ hρ₂ h₂ D₁.F
      eF₂ D₁.system D₁.hc _ _).mpr ⟨h1.1, h1.2.1, h1.2.2.1, fun a₂ a₂' aS₂ => ?_⟩
    exact (h1.2.2.2 a₂ a₂' aS₂).elim fun hbc h2 => h2.elim fun hproj _ => ⟨hbc, hproj,
      verticalFamilyLowDegree f p b hf s v π e₁ e₂ D₁ hB₂ hC₂ hρ₂ h₂ eF₂ a₂ a₂' aS₂ ev i j e d β δ coh cx cs dx ds hsch hr htr T t htC hcov ct dt g chart hi r₂ r₁ cart hv hbc hproj⟩

end HodgeAtoms.Stack
