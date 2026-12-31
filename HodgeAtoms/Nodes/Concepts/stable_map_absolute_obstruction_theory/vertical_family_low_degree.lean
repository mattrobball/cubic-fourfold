module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_family_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cotangent_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cover_triangle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_low_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_bound

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Pretriangulated CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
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

/-- The obstruction morphism of a family over the curves of the base `B` is an isomorphism in degree zero and
surjective in degree minus one, when the ordinary obstruction theory is given and the target is a
product étale locally on `B`. -/
theorem verticalFamilyLowDegree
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
    (a₂ : SmoothAtlas St[B₂]) (a₂' : SmoothAtlas St[C₂]) (aS₂ : SmoothAtlas St[schemeStack B])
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
    (cart : IsTwoCartesian i r₂ r₁ (schemeStackMap b)) (hv : Nonempty (v ≅ p₂ ≫ r₂)) :
    let td := (D₁.system.descent π D₁.hU D₁.hM D₁.hc).data
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj td.line
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D₁.hM D₁.hU)
    let A₂ := (DerivedCategory.singleFunctor (Modules U) 0).obj
      (dmModulePullbackObj (SDM Y) D₁.hU D₁.F (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap p) (SDM B) (SDM Y)).structureMap).1)
    let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) D₁.hM hB₂ a₂
    let J := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) D₁.hU hC₂ a₂'
    let c₂ := (RelativeDmCotangentDescent D₁.hM D₁.hU hB₂ hC₂ p₂ ρ₂ π q₂ e₂ I₂ J).val
    ∀ (hbc : IsIso c₂)
      (hproj : IsIso ((canonicalProjectionMorphism (structureSheafCommRing St[M])
        (structureSheafCommRing St[U])
        (inducedEtaleRingedToposMorphism π D₁.hM D₁.hU)).1 H (I₂.cotangentObject D₁.hM hB₂))),
    let φ₂ := @universalCotangentMorphismComposite U M π D₁.hU D₁.hM A₂ H
      (J.cotangentObject D₁.hU hC₂) (I₂.cotangentObject D₁.hM hB₂)
      (smoothTargetRelativeDifferential p (SDM Y) (SDM B) aS₂ D₁.hU hC₂ ρ₂ hρ₂ a₂' h₂ D₁.F eF₂).val
      c₂ hbc (td.trace ≫ (etaleDerivedTensorUnitIso M).inv) hproj
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules M) 0).map φ₂) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules M) (-1)).map φ₂) := by
  intro td H R A₂ I₂ J c₂ hbc hproj φ₂
  have tri := verticalFamilyTriangle f p b hf s v π e₁ e₂ D₁ hB₂ hC₂ hρ₂ h₂ eF₂ a₂ a₂' aS₂ ev i j e d β δ coh cx cs dx ds hsch hr htr T t htC hcov ct dt g chart hbc hproj
  refine tri.elim fun V h => h.elim fun hV h => h.elim fun iK h => h.elim fun k h =>
    h.elim fun u h => h.elim fun w h => ?_
  have cot := verticalRelativeCotangentTriangle D₁.hM D₁.hB hB₂ i e D₁.pot.presentation I₂ hi
  refine cot.elim fun Z h' => h'.elim fun _ h' => h'.elim fun za h' => h'.elim fun zb hT => ?_
  have cov := exists_smoothCover_cotangentFibre b D₁.hM D₁.hB hB₂ i e r₂ r₁ cart v hv
    D₁.pot.presentation I₂ hT
  refine cov.elim fun N h' => h'.elim fun hN h' => h'.elim fun n h' => ?_
  have hL := D₁.pot.boundedAbove
  exact lowDegree_of_chart_split_triangle D₁.hM hN n h'.1 h'.2.1 V hV h.1 hT D₁.pot.morphism φ₂
    h.2.2.2 inferInstance (relativeDmCotangentDescentBound _ D₁.hM D₁.hB)
    (relativeDmCotangentDescentBound I₂ D₁.hM hB₂) D₁.pot.isoH0 D₁.pot.epiHMinus1
    (h'.2.2.elim fun x => iK.elim fun y =>
      ⟨x ≪≫ (dmStackDerivedPullback n D₁.hM hN).mapIso y.symm⟩)
    T t htC hcov h.2.2.1

end HodgeAtoms.Stack
