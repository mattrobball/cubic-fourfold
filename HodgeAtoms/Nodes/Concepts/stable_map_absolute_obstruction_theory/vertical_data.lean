module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_realization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_resolution
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_smooth_integration
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_evaluation
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_same
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres

import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.cotangent_descent_atlas_change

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

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Compare the chosen ordinary and mixed relative obstruction theories on
one universal curve. The two trace systems and presentations may differ. -/
theorem verticalPOTDataTriangle
    {Y B S : Scheme.{0}} (f : Y ⟶ S) (p : Y ⟶ B) (b : B ⟶ S)
    [Smooth f] [Smooth p] [Smooth b] (hf : p ≫ b = f)
    {M U B₁ B₂ C₁ C₂ : StackInGroupoids.{0}} (s : St[M] ⟶ St[schemeStack S])
    (v : St[M] ⟶ St[schemeStack B]) (π : St[U] ⟶ St[M])
    {n₁ n₂ : ℤ} {p₁ : St[M] ⟶ St[B₁]} {p₂ : St[M] ⟶ St[B₂]}
    {q₁ : St[C₁] ⟶ St[B₁]} {q₂ : St[C₂] ⟶ St[B₂]}
    {ρ₁ : St[U] ⟶ St[C₁]} {ρ₂ : St[U] ⟶ St[C₂]}
    (e₁ : π ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π ≫ p₂ ≅ ρ₂ ≫ q₂)
    {is₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    {is₂ : StackInGroupoids.Hom C₂ (schemeStack B) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D₁ : StableMapRelativePOTData (U := U) f n₁ ⟨M,s⟩ p₁ q₁ π ρ₁ e₁ is₁)
    (D₂ : StableMapRelativePOTData (U := U) p n₂ ⟨M,v⟩ p₂ q₂ π ρ₂ e₂ is₂)
    (hF : D₂.F = D₁.F)
    (ev : D₁.F ≫ schemeStackMap p ≅ π ≫ v)
    (i : St[B₂] ⟶ St[B₁]) (j : St[C₂] ⟶ St[C₁])
    (e : 𝟙 St[M] ≫ p₁ ≅ p₂ ≫ i) (d : 𝟙 St[U] ≫ ρ₁ ≅ ρ₂ ≫ j)
    (β : q₂ ≫ i ≅ j ≫ q₁) (δ : D₂.h ≫ schemeStackMap b ≅ j ≫ D₁.h)
    (coh : Bicategory.whiskerRightIso (ρ_ π ≪≫ (λ_ π).symm) p₁ ≪≫
        ((α_ (𝟙 St[U]) π p₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) e₁ ≪≫
          (α_ (𝟙 St[U]) ρ₁ q₁).symm ≪≫ Bicategory.whiskerRightIso d q₁ ≪≫ α_ ρ₂ j q₁) =
      ((α_ π (𝟙 St[M]) p₁) ≪≫ Bicategory.whiskerLeftIso π e ≪≫
        (α_ π p₂ i).symm ≪≫ Bicategory.whiskerRightIso e₂ i ≪≫ α_ ρ₂ q₂ i) ≪≫
        Bicategory.whiskerLeftIso ρ₂ β)
    (sM : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hsch : ∀ (V : Scheme.{0}) (w : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π w) (Z : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj Z))
    (hfib : HasPrestableGeometricFibres π)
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
      ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _) :
    ∃ V : DifferentialStackModules M,
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing St[M])) V ∧
      let K := (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V
      Nonempty (K ≅ (dmStackDerivedPullback v (SDM B) D₁.hM).obj
        (dmEtaleCotangentComplex (schemeStackMap b) (SDM B) (SDM S))) ∧
      ∃ (k : K ⟶ DerivedCategory.Q.obj D₁.pot.resolution)
        (u : DerivedCategory.Q.obj D₁.pot.resolution ⟶ DerivedCategory.Q.obj D₂.pot.resolution)
        (w : DerivedCategory.Q.obj D₂.pot.resolution ⟶ K⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk k u w ∈ distTriang _ ∧
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map u) ∧
      u ≫ D₂.pot.morphism = D₁.pot.morphism ≫
        (dmDerivedPullbackIdentityIso M D₁.hM).inv.app
          (D₁.pot.presentation.cotangentObject D₁.hM D₁.hB) ≫
        (RelativeDmCotangentDescent D₁.hM D₁.hM D₁.hB D₂.hB p₁ p₂ (𝟙 _) i e
          D₁.pot.presentation D₂.pot.presentation).val := by
  let hU := D₁.hU
  let hM := D₁.hM
  let hY := SDM Y
  let hB := SDM B
  let hS := SDM S
  let td := (D₁.system.descent π hU hM D₁.hc).data
  let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj td.line
  let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  let tr : R.obj H ⟶ MonoidalCategoryStruct.tensorUnit (DerivedCategory (Modules M)) :=
    td.trace ≫ (etaleDerivedTensorUnitIso M).inv
  have htr' : IsIso tr := by unfold tr; infer_instance
  have hrt : R.map (Iso.refl H).hom ≫ tr = tr := by
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  have hinv := td.invertible
  have hadd : (CategoryTheory.Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).Additive := inferInstance
  obtain ⟨btr, hbtr, _⟩ := tracePairIso_of_two_traces_same π sM hU hM cx cs dx ds hsch hfib
    D₂.hc D₁.hc D₂.valid.2.2.2.1 D₂.system D₁.valid.2.2.2.1 D₁.system hadd
  refine Exists.elim (verticalPOTRealization f n₁ ⟨M,s⟩ p₁ q₁ π ρ₁ e₁ D₁
    D₁.F rfl D₁.aS rfl H tr (Iso.refl H) hrt) fun ef₁ h => ?_
  refine h.elim fun d₁ h => ?_
  refine h.elim fun hi h => ?_
  refine h.elim fun bc₁ h => ?_
  refine h.elim fun proj₁ h => ?_
  refine h.elim fun hp₁ h => ?_
  refine h.elim fun x hx => ?_
  refine Exists.elim (verticalPOTRealization p n₂ ⟨M,v⟩ p₂ q₂ π ρ₂ e₂ D₂
    D₁.F hF D₂.aS rfl H tr btr hbtr) fun ef₂ h => ?_
  refine h.elim fun d₂ h => ?_
  refine h.elim fun hz h => ?_
  refine h.elim fun bc₂ h => ?_
  refine h.elim fun proj₂ h => ?_
  refine h.elim fun hp₂ h => ?_
  refine h.elim fun y hy => ?_
  let I₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₁) hM D₁.hB D₁.a
  let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM D₂.hB D₂.a
  let G := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU D₁.hC D₁.a'
  let J := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU D₂.hC D₂.a'
  have hc := verticalCotangentCube hM hU D₁.hB D₂.hB D₁.hC D₂.hC e e₂ e₁ d β coh I₁ I₂ G J
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap f)
    hY hS.isAlgebraicStack D₁.aS
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p)
    hY hB.isAlgebraicStack (schemeStackSmoothAtlas B)
  let ey := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap f) ≪≫
    (schemeStackMapCompIso p b f hf).symm
  refine Exists.elim (verticalSmoothDifferentialSquare hY hU hS.isAlgebraicStack
      hB.isAlgebraicStack D₁.hC D₂.hC ey ef₂ ef₁ d δ A P G J d₁ d₂ hi ?_) fun u₁ h => ?_
  ·
    obtain ⟨z, hz'⟩ := hz
    let P' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p)
      hY hB.isAlgebraicStack D₂.aS
    refine ⟨z ≪≫ (dmStackDerivedPullback D₁.F hY hU).mapIso
      (dmCotangentIdentitySquareIso hY hB.isAlgebraicStack (schemeStackMap p) P' P), ?_⟩
    have ha := relativeDmCotangentDescent_atlas_change hY hU hB.isAlgebraicStack
      D₂.hC D₁.F D₂.h ef₂ P' P J J
    rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at ha
    rw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc, ← ha]
    exact hz'
  refine h.elim fun u₂ hd => ?_
  let l := (dmDerivedPullbackIdentityIso U hU).inv.app (G.cotangentObject hU D₁.hC) ≫
    (RelativeDmCotangentDescent hU hU D₁.hC D₂.hC ρ₁ ρ₂ (𝟙 _) j d G J).val
  let m := (dmDerivedPullbackIdentityIso M hM).inv.app (I₁.cotangentObject hM D₁.hB) ≫
    (RelativeDmCotangentDescent hM hM D₁.hB D₂.hB p₁ p₂ (𝟙 _) i e I₁ I₂).val
  let c₁ := (RelativeDmCotangentDescent hM hU D₁.hB D₁.hC p₁ ρ₁ π q₁ e₁ I₁ G).val
  let c₂ := (RelativeDmCotangentDescent hM hU D₂.hB D₂.hC p₂ ρ₂ π q₂ e₂ I₂ J).val
  refine Exists.elim (@verticalSmoothIntegrationBundle Y B S f p b _ _ _ hf
    hY hB hS U M π hU hM hr D₁.hc v D₁.F ev A ey td.line hinv u₁ u₂
      (G.cotangentObject hU D₁.hC) (J.cotangentObject hU D₂.hC)
      (I₁.cotangentObject hM D₁.hB) (I₂.cotangentObject hM D₂.hB)
      l m d₁ d₂ c₁ c₂ bc₁ bc₂ proj₁ proj₂ hd hc tr htr' cx cs dx ds hsch I T t htC hcov ct dt X g chart) fun V h => ?_
  refine h.elim fun hv h => ?_
  refine h.elim fun iK h => ?_
  refine ⟨V, hv, iK, ?_⟩
  refine h.elim fun u h => ?_
  refine h.elim fun a h => ?_
  refine h.elim fun w h => ?_
  refine h.elim fun rel h => ?_
  refine h.elim fun edge h => ?_
  refine h.elim fun _ comp => ?_
  have ic₁ : IsIso c₁ := bc₁
  have ic₂ : IsIso c₂ := bc₂
  refine verticalPOTResolutionTriangle hM D₁.hB D₂.hB i e D₁.pot D₂.pot hp₁ hp₂
    (@universalCotangentMorphismComposite U M π hU hM _ H _ _ d₁ c₁ ic₁ tr proj₁)
    (@universalCotangentMorphismComposite U M π hU hM _ H _ _ d₂ c₂ ic₂ tr proj₂)
    x y hx hy rel edge comp

/-- Compare the chosen ordinary and mixed relative obstruction theories on
one universal curve. The two trace systems and presentations may differ. -/
theorem verticalPOTDataComparison
    {Y B S : Scheme.{0}} (f : Y ⟶ S) (p : Y ⟶ B) (b : B ⟶ S)
    [Smooth f] [Smooth p] [Smooth b] (hf : p ≫ b = f)
    {M U B₁ B₂ C₁ C₂ : StackInGroupoids.{0}} (s : St[M] ⟶ St[schemeStack S])
    (v : St[M] ⟶ St[schemeStack B]) (π : St[U] ⟶ St[M])
    {n₁ n₂ : ℤ} {p₁ : St[M] ⟶ St[B₁]} {p₂ : St[M] ⟶ St[B₂]}
    {q₁ : St[C₁] ⟶ St[B₁]} {q₂ : St[C₂] ⟶ St[B₂]}
    {ρ₁ : St[U] ⟶ St[C₁]} {ρ₂ : St[U] ⟶ St[C₂]}
    (e₁ : π ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π ≫ p₂ ≅ ρ₂ ≫ q₂)
    {is₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    {is₂ : StackInGroupoids.Hom C₂ (schemeStack B) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D₁ : StableMapRelativePOTData (U := U) f n₁ ⟨M,s⟩ p₁ q₁ π ρ₁ e₁ is₁)
    (D₂ : StableMapRelativePOTData (U := U) p n₂ ⟨M,v⟩ p₂ q₂ π ρ₂ e₂ is₂)
    (hF : D₂.F = D₁.F)
    (ev : D₁.F ≫ schemeStackMap p ≅ π ≫ v)
    (i : St[B₂] ⟶ St[B₁]) (j : St[C₂] ⟶ St[C₁])
    (e : 𝟙 St[M] ≫ p₁ ≅ p₂ ≫ i) (d : 𝟙 St[U] ≫ ρ₁ ≅ ρ₂ ≫ j)
    (β : q₂ ≫ i ≅ j ≫ q₁) (δ : D₂.h ≫ schemeStackMap b ≅ j ≫ D₁.h)
    (coh : Bicategory.whiskerRightIso (ρ_ π ≪≫ (λ_ π).symm) p₁ ≪≫
        ((α_ (𝟙 St[U]) π p₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) e₁ ≪≫
          (α_ (𝟙 St[U]) ρ₁ q₁).symm ≪≫ Bicategory.whiskerRightIso d q₁ ≪≫ α_ ρ₂ j q₁) =
      ((α_ π (𝟙 St[M]) p₁) ≪≫ Bicategory.whiskerLeftIso π e ≪≫
        (α_ π p₂ i).symm ≪≫ Bicategory.whiskerRightIso e₂ i ≪≫ α_ ρ₂ q₂ i) ≪≫
        Bicategory.whiskerLeftIso ρ₂ β)
    (sM : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hsch : ∀ (V : Scheme.{0}) (w : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π w) (Z : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj Z))
    (hfib : HasPrestableGeometricFibres π)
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
      ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _) :
    ∃ u : DerivedCategory.Q.obj D₁.pot.resolution ⟶ DerivedCategory.Q.obj D₂.pot.resolution,
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map u) ∧
      u ≫ D₂.pot.morphism = D₁.pot.morphism ≫
        (dmDerivedPullbackIdentityIso M D₁.hM).inv.app
          (D₁.pot.presentation.cotangentObject D₁.hM D₁.hB) ≫
        (RelativeDmCotangentDescent D₁.hM D₁.hM D₁.hB D₂.hB p₁ p₂ (𝟙 _) i e
          D₁.pot.presentation D₂.pot.presentation).val := by
  obtain ⟨_,_,_,_,u,_,_,hu,hs⟩ := verticalPOTDataTriangle f p b hf s v π e₁ e₂ D₁ D₂ hF ev
    i j e d β δ coh sM cx cs dx ds hsch hfib hr htr T t htC hcov ct dt g chart
  exact ⟨u,hu,hs⟩

end HodgeAtoms.Stack
