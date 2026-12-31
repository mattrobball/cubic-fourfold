module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_dual
public import StacksFrontier.CategoryTheory.Triangulated.Elementary

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms
open HodgeAtoms.Stack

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

/-- Split a distinguished triangle along three compatible projectors. -/
theorem Stack.bigJFixed_retract_triangle
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {U V Z A B D : C} {a : U ⟶ V} {b : V ⟶ Z} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a b δ ∈ distTriang C)
    (P : Retract A U) (R : Retract B V) (N : Retract D Z)
    (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (hb : b ≫ N.r ≫ N.i = R.r ≫ R.i ≫ b)
    (hc : δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ) :
    Triangle.mk (P.i ≫ a ≫ R.r) (R.i ≫ b ≫ N.r) (N.i ≫ δ ≫ P.r⟦(1 : ℤ)⟧') ∈ distTriang C := by
  refine Stacks.retract_distinguished norm
    ⟨Triangle.homMk _ _ P.i R.i N.i ?_ ?_ ?_, Triangle.homMk _ _ P.r R.r N.r ?_ ?_ ?_, ?_⟩
  · change (P.i ≫ a ≫ R.r) ≫ R.i = P.i ≫ a
    simp only [Category.assoc, ha, P.retract_assoc]
  · change (R.i ≫ b ≫ N.r) ≫ N.i = R.i ≫ b
    simp only [Category.assoc, hb, R.retract_assoc]
  · change (N.i ≫ δ ≫ P.r⟦(1 : ℤ)⟧') ≫ P.i⟦(1 : ℤ)⟧' = N.i ≫ δ
    simp only [Category.assoc, hc, N.retract_assoc]
  · change a ≫ R.r = P.r ≫ P.i ≫ a ≫ R.r
    rw [← Category.assoc P.i, ← Category.assoc, ← ha, Category.assoc, Category.assoc, R.retract,
      Category.comp_id]
  · change b ≫ N.r = R.r ≫ R.i ≫ b ≫ N.r
    rw [← Category.assoc R.i, ← Category.assoc, ← hb, Category.assoc, Category.assoc, N.retract,
      Category.comp_id]
  · change δ ≫ P.r⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ ≫ P.r⟦(1 : ℤ)⟧'
    rw [← Category.assoc N.i, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
      ← Functor.map_comp, P.retract, CategoryTheory.Functor.map_id, Category.comp_id]
  · exact Triangle.hom_ext _ _ P.retract R.retract N.retract

/-- The fixed coincidence triangle retains the second evaluation after restriction to the fixed summand of the normalization triangle. -/
theorem bigJFixed_fixed_comparison_inr {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : E₁ ⊞ E₂ ≅ DerivedCategory.Q.obj E.resolution) (hi : i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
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
    {X₁ : D[W]} (Θ₁ : E₁ ≅ complexDual X₁)
    (v₁ : X₁ ⟶ (dmStackDerivedPullback t₁ (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ₁ : pullbackToDual hW (SDM Y) t₁ _ ≫ complexDualMap v₁ ≫ Θ₁.inv ≫ φ₁ =
      (dmStackDerivedPullback t₁ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₁ d d₁ A E.presentation).val)
    (i₁ : (dmStackDerivedPullback g hW hQ).obj (complexDual X₁) ≅ complexDual Y₁)
    (hw₁ : (dmStackDerivedPullback g hW hQ).map (complexDualMap v₁) ≫ i₁.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t₁,g,ε₁)).inv.app _) ≫
        complexDualMap w₁)
    {X₂ : D[W]} (Θ₂ : E₂ ≅ complexDual X₂)
    (v₂ : X₂ ⟶ (dmStackDerivedPullback t₂ (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ₂ : pullbackToDual hW (SDM Y) t₂ _ ≫ complexDualMap v₂ ≫ Θ₂.inv ≫ φ₂ =
      (dmStackDerivedPullback t₂ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₂ d d₂ A E.presentation).val)
    (i₂ : (dmStackDerivedPullback g hW hQ).obj (complexDual X₂) ≅ complexDual Y₂)
    (hw₂ : (dmStackDerivedPullback g hW hQ).map (complexDualMap v₂) ≫ i₂.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t₂,g,ε₂)).inv.app _) ≫
        complexDualMap w₂)
    (Θ : G ≅ complexDual Y₀)
    {U V Z : D[Q]} {a : U ⟶ V} {b : V ⟶ Z} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a b δ ∈ distTriang _)
    (P : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) V)
    (N : Retract ((dmStackDerivedPullback u (SDM Y) hQ).obj
      (complexDual ((deg(schemeStack Y,0)).obj Ω))) Z)
    (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (hb : b ≫ N.r ≫ N.i = R.r ≫ R.i ≫ b)
    (hc : δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ)
    (val : R.i ≫ b ≫ N.r = biprod.desc w₁ (-w₂)) :
    ∃ T : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ,
      single(u,(SDM Y),hQ,0,Ω) ≫ T.ω₂ ≫ T.j =
        pullbackToDual hQ (SDM Y) u _ ≫ complexDualMap w₂ ≫ complexDualMap ((P.i ≫ a ≫ R.r) ≫ biprod.snd) ≫ Θ.inv := by
  obtain ⟨l₁⟩ := exists_dualLift hQ hS E.presentation y d g ε₁ d₁ A hΩ φ φ₁ Θ₁ v₁ hΘ₁ i₁ w₁ hw₁
  obtain ⟨l₂⟩ := exists_dualLift hQ hS E.presentation y d g ε₂ d₂ A hΩ φ φ₂ Θ₂ v₂ hΘ₂ i₂ w₂ hw₂
  let m := P.i ≫ a ≫ R.r
  refine coincidenceTriangle_of_dual_inr hQ hS E i hi y d g u ε₁ ε₂ d₁ d₂ A hΩ φ l₁ l₂ Θ
    (m ≫ biprod.fst) (m ≫ biprod.snd) ⟨N.i ≫ δ ≫ P.r⟦(1 : ℤ)⟧', ?_⟩
  have hm : biprod.lift (m ≫ biprod.fst) (m ≫ biprod.snd) = m := by ext <;> simp
  rw [hm, ← val]
  exact bigJFixed_retract_triangle norm P R N ha hb hc

/-- The fixed part of a normalization triangle gives the coincidence triangle for
the two evaluations when the dual evaluation maps lift their differentials. -/
theorem bigJFixed_fixed_comparison {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : E₁ ⊞ E₂ ≅ DerivedCategory.Q.obj E.resolution) (hi : i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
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
    {X₁ : D[W]} (Θ₁ : E₁ ≅ complexDual X₁)
    (v₁ : X₁ ⟶ (dmStackDerivedPullback t₁ (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ₁ : pullbackToDual hW (SDM Y) t₁ _ ≫ complexDualMap v₁ ≫ Θ₁.inv ≫ φ₁ =
      (dmStackDerivedPullback t₁ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₁ d d₁ A E.presentation).val)
    (i₁ : (dmStackDerivedPullback g hW hQ).obj (complexDual X₁) ≅ complexDual Y₁)
    (hw₁ : (dmStackDerivedPullback g hW hQ).map (complexDualMap v₁) ≫ i₁.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t₁,g,ε₁)).inv.app _) ≫
        complexDualMap w₁)
    {X₂ : D[W]} (Θ₂ : E₂ ≅ complexDual X₂)
    (v₂ : X₂ ⟶ (dmStackDerivedPullback t₂ (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ₂ : pullbackToDual hW (SDM Y) t₂ _ ≫ complexDualMap v₂ ≫ Θ₂.inv ≫ φ₂ =
      (dmStackDerivedPullback t₂ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₂ d d₂ A E.presentation).val)
    (i₂ : (dmStackDerivedPullback g hW hQ).obj (complexDual X₂) ≅ complexDual Y₂)
    (hw₂ : (dmStackDerivedPullback g hW hQ).map (complexDualMap v₂) ≫ i₂.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t₂,g,ε₂)).inv.app _) ≫
        complexDualMap w₂)
    (Θ : G ≅ complexDual Y₀)
    {U V Z : D[Q]} {a : U ⟶ V} {b : V ⟶ Z} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a b δ ∈ distTriang _)
    (P : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) V)
    (N : Retract ((dmStackDerivedPullback u (SDM Y) hQ).obj
      (complexDual ((deg(schemeStack Y,0)).obj Ω))) Z)
    (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (hb : b ≫ N.r ≫ N.i = R.r ≫ R.i ≫ b)
    (hc : δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ)
    (val : R.i ≫ b ≫ N.r = biprod.desc w₁ (-w₂)) :
    Nonempty (CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ) := by
  obtain ⟨T, -⟩ := bigJFixed_fixed_comparison_inr hQ hS E i hi y d g u ε₁ ε₂ d₁ d₂ A hΩ φ
    Θ₁ v₁ hΘ₁ i₁ hw₁ Θ₂ v₂ hΘ₂ i₂ hw₂ Θ norm P R N ha hb hc val
  exact ⟨T⟩

end HodgeAtoms
