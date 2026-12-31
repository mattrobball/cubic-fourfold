module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))

/-- The distinguished triangle of the descended Čech tower has the prescribed
connecting arrow with the canonical shift convention. -/
theorem cechTowerDistinguished {U : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (t : representedSmoothCech B hB pG.base ⟶ U) :
    let d := presentationCechMap hX hB pG
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
    let row := cotangentTowerRow.{u+1} a b
    Triangle.mk (W.map (DerivedCategory.Q.map row.f)) (W.map (DerivedCategory.Q.map row.g))
      (cechTowerConnecting hX hB pG t) ∈ distTriang _ := by
  intro d a b W row
  exact towerDirectImage_distinguished (relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
    (cotangentTowerRow_shortExact a b)

/-- Pack canonical arrows and a rotated distinguished triangle using the
corrected complex itself as the first term. -/
theorem stackCotangentTransitivity_mk
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm)
    (α : smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift ⟶
      pF.cotangentObject hX hS)
    (δ : pG.cotangentObject hX hB ⟶
      (smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift)⟦(1 : ℤ)⟧)
    (hc : IsCanonicalCotangentTransitivity hX hB hS pG pF P hlift α δ)
    (hd : Triangle.mk δ (-(α⟦(1 : ℤ)⟧'))
      (-((relativeDmCotangentChangeBaseMap h _ P hX hB hS)⟦(1 : ℤ)⟧')) ∈ distTriang _) :
    Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF) := by
  refine ⟨⟨P, hlift, _, rfl, α, δ, _, rfl, _, rfl, ?_, hd⟩⟩
  rw [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  exact hc

/-- The two comparison equations for the tower identify the canonical arrows. -/
theorem canonicalCotangentTransitivity_of_transport
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB pG
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    let ρ := smoothPullbackToCotangentPullback hX hB hS pG pF P hlift
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      ∀ (α : smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift ⟶
          pF.cotangentObject hX hS)
        (δ : pG.cotangentObject hX hB ⟶
          (smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift)⟦(1 : ℤ)⟧),
      α ≫ dmCotangentToCechComposite hX hB hS pG pF P =
        ρ ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap t d) →
      (descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r) ≫ δ) ≫
          (ρ ≫ descendFromCechPullback hX hB pG ζ)⟦(1 : ℤ)⟧' =
        cechTowerConnecting hX hB pG t →
      IsCanonicalCotangentTransitivity hX hB hS pG pF P hlift α δ := by
  intro t d a b ρ r ζ hr hζ α δ hα hδ
  exact ⟨hα, r, ζ, hr, hζ, hδ⟩

/-- Use comparison equations to eliminate the choice of the two transported
arrows, with all three terms of the original triangle written explicitly. -/
theorem cotangentTowerTransport_exists {C : Type*} [Category* C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A B D X Y Z W : C} {f : A ⟶ B} {g : B ⟶ D} {l : D ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g l ∈ distTriang C)
    (i : X ⟶ A) (k : D ⟶ Z) (b : Y ⟶ Z) (m : Y ⟶ W) (n : X ⟶ W)
    {goal : Prop}
    (finish : ∀ (a : X ⟶ Y) (c : Z ⟶ X⟦(1 : ℤ)⟧),
      a ≫ m = n → (k ≫ c) ≫ i⟦(1 : ℤ)⟧' = l →
      Triangle.mk c (-(a⟦(1 : ℤ)⟧')) (-(b⟦(1 : ℤ)⟧')) ∈ distTriang C → goal)
    (j : Y ⟶ B) (v : B ⟶ W) (hi : IsIso i) (hj : IsIso j) (hk : IsIso k)
    (hv : j ≫ v = m) (ha : i ≫ f ≫ v = n) (hb : j ≫ g ≫ k = b) : goal := by
  obtain ⟨a,c,ha,hc,hd⟩ := cotangentTowerTransport hT i j k b m n v hv ha hb
  exact finish a c ha hc hd

end HodgeAtoms.Stack
