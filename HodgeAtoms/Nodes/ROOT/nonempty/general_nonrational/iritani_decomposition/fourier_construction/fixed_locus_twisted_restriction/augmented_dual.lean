module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_dual_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_dual
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
local notation "dtri(" hY "," hM "," hN "," t "," g "," ε ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε

/-- The module of `Y` on `Q` is the dual of the pullback of its dual. -/
theorem bigJFixed_augmented_single {Q : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hQ : IsDeligneMumford Q) (u : StackInGroupoids.Hom Q (schemeStack Y))
    {Ω : DifferentialStackModules (schemeStack Y)}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω) :
    ∃ (j : (dmStackDerivedPullback u (SDM Y) hQ).obj ((deg(schemeStack Y,0)).obj Ω) ≅
        (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))
      (b : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶ complexDual
        ((dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))),
      j.hom = single(u,(SDM Y),hQ,0,Ω) ∧ IsIso b ∧ b = j.inv ≫ pullbackToDual hQ (SDM Y) u _ := by
  let j := @asIso _ _ _ _ single(u,(SDM Y),hQ,0,Ω) (singlePullbackIsIsoOfFiniteLocallyFree _ _ _ _ hΩ)
  have hu := pullbackToDual_isIso hQ (SDM Y) u (A := (deg(schemeStack Y,0)).obj Ω)
    ⟨Ω, hΩ, ⟨Iso.refl _⟩⟩
  exact ⟨j, _, rfl, inferInstance, rfl⟩

/-- The second lift lands in the original summand. -/
theorem bigJFixed_augmented_lifts {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ M : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : (E₁ ⊞ E₂) ⊞ M ≅ DerivedCategory.Q.obj E.resolution) (hi : biprod.inl ≫ i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    (u : StackInGroupoids.Hom Q (schemeStack Y))
    (ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)) (ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u))
    (d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)) (d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d))
    (A : RelativeDmCotangentPresentation y) {Ω : DifferentialStackModules (schemeStack Y)}
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) {Y₀ Y₁ Y₂ G : D[Q]}
    {w₁ : Y₁ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    {w₂ : Y₂ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    (l₁ : DualLift hQ hS E.presentation y d g ε₁ d₁ A φ φ₁ w₁)
    (l₂ : DualLift hQ hS E.presentation y d g ε₂ d₂ A φ φ₂ w₂)
    (Θ : G ≅ complexDual Y₀) (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂)
    (h₀ : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _)
    (j : (dmStackDerivedPullback u (SDM Y) hQ).obj ((deg(schemeStack Y,0)).obj Ω) ≅
        (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))
    (b : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶ complexDual
        ((dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))))
    (hj : j.hom = single(u,(SDM Y),hQ,0,Ω)) (hb : IsIso b)
    (hbj : b = j.inv ≫ pullbackToDual hQ (SDM Y) u _) :
    ∃ T : CoincidenceTriangle hQ hS E (G ⊞ (dmStackDerivedPullback g hW hQ).obj M) t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ,
      T.ω₂ ≫ T.j = (b ≫ complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv) ≫ biprod.inl := by

  have k₁ : (biprod.inl ≫ biprod.inl ≫ i.hom) ≫ E.morphism = φ₁ := by
    rw [Category.assoc, Category.assoc, hi, biprod.inl_desc]
  have k₂ : (biprod.inr ≫ biprod.inl ≫ i.hom) ≫ E.morphism = φ₂ := by
    rw [Category.assoc, Category.assoc, hi, biprod.inr_desc]
  refine (l₁.exists_lift j hj hbj _ _ k₁).elim fun σ₁ a => a.elim fun ω₁ a => ?_
  refine (l₂.exists_lift j hj hbj _ _ k₂).elim fun σ₂ c => c.elim fun ω₂ c => ?_
  refine (bigJFixed_augmented_dual_difference hW hQ g i l₁.dual l₂.dual Θ
    r₁ r₂ w₁ w₂ h₀ hb a.2.2 c.2.2).elim fun z h => h.elim fun δ h => ?_
  exact ⟨⟨σ₁,σ₂,a.1,c.1,ω₁,ω₂,a.2.1,c.2.1,z,δ,h.1⟩,h.2⟩

/-- Project a factored composite onto the two summands and cancel a comparison. -/
theorem bigJFixed_augmented_cancel {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {A B D E W M : C} (j : A ≅ B) (f : A ⟶ B) (v : A ⟶ D) (b : B ⟶ D)
    (k : D ⟶ E) (w : B ⟶ W) (z : W ⟶ E ⊞ M)
    (hf : j.hom = f) (hb : b = j.inv ≫ v) (hz : w ≫ z = (b ≫ k) ≫ biprod.inl) :
    w ≫ z ≫ biprod.snd = 0 ∧ f ≫ w ≫ z ≫ biprod.fst = v ≫ k := by
  constructor
  · rw [← Category.assoc,hz,Category.assoc _ biprod.inl,biprod.inl_snd,comp_zero]
  · apply single_pullback_cancel j f v b k _ hf hb
    rw [← Category.assoc,hz,Category.assoc _ biprod.inl,biprod.inl_fst,Category.comp_id]

/-- The pulled back extra summand contributes nothing to the second lift. -/
theorem bigJFixed_augmented_dual {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ M : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : (E₁ ⊞ E₂) ⊞ M ≅ DerivedCategory.Q.obj E.resolution) (hi : biprod.inl ≫ i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    (u : StackInGroupoids.Hom Q (schemeStack Y))
    (ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)) (ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u))
    (d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)) (d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d))
    (A : RelativeDmCotangentPresentation y) {Ω : DifferentialStackModules (schemeStack Y)}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) {Y₀ Y₁ Y₂ G : D[Q]}
    {w₁ : Y₁ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    {w₂ : Y₂ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    (l₁ : DualLift hQ hS E.presentation y d g ε₁ d₁ A φ φ₁ w₁)
    (l₂ : DualLift hQ hS E.presentation y d g ε₂ d₂ A φ φ₂ w₂)
    (Θ : G ≅ complexDual Y₀) (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂)
    (h₀ : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _) :
    ∃ T : CoincidenceTriangle hQ hS E (G ⊞ (dmStackDerivedPullback g hW hQ).obj M) t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ,
      T.ω₂ ≫ T.j ≫ biprod.snd = 0 ∧
      single(u,(SDM Y),hQ,0,Ω) ≫ T.ω₂ ≫ T.j ≫ biprod.fst =
        pullbackToDual hQ (SDM Y) u _ ≫ complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv := by
  refine (bigJFixed_augmented_single hQ u hΩ).elim fun j h => h.elim fun b h => ?_
  refine (bigJFixed_augmented_lifts hQ hS E i hi y d g u ε₁ ε₂ d₁ d₂ A φ l₁ l₂ Θ r₁ r₂ h₀
    j b h.1 h.2.1 h.2.2).elim fun T hz => ⟨T, ?_⟩
  exact bigJFixed_augmented_cancel j _ (pullbackToDual hQ (SDM Y) u _) b
    (complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv) T.ω₂ T.j h.1 h.2.2 hz
end HodgeAtoms.Stack
