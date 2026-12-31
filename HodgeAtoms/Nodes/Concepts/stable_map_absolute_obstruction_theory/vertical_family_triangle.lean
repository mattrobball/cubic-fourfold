module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_realization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_resolution
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_smooth_integration
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_evaluation

import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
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

local infixr:70 " ⊗ " => MonoidalCategoryStruct.tensorObj
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Mod[" X "]" => DifferentialStackModules X

/-- Replace the first term of an integrated obstruction triangle by the resolution of an obstruction
theory. The second and third maps keep their target and the connecting map is unchanged. -/
theorem verticalPOTSourceTriangle
    {M B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St[M] ⟶ St[B]} {q : St[M] ⟶ St[C]} (i : St[C] ⟶ St[B])
    (e : 𝟙 St[M] ≫ p ≅ q ≫ i)
    (R : RelativePerfectObstructionTheory p hM hB)
    {I : RelativeDmCotangentPresentation p} (J : RelativeDmCotangentPresentation q)
    (hI : R.presentation = I)
    {E D : DerivedCategory Mod[M]} (φ : E ⟶ I.cotangentObject hM hB)
    (ψ : D ⟶ J.cotangentObject hM hC)
    (x : DerivedCategory.Q.obj R.resolution ≅ E)
    (hx : x.hom ≫ φ = R.morphism ≫ eqToHom (congrArg (fun A => A.cotangentObject hM hB) hI))
    {V : Mod[M]} {a : (DerivedCategory.singleFunctor Mod[M] 0).obj V ⟶ E}
    {u : E ⟶ D} {w : D ⟶ ((DerivedCategory.singleFunctor Mod[M] 0).obj V)⟦(1 : ℤ)⟧}
    (rel : Triangle.mk a u w ∈ distTriang _)
    (edge : (DerivedCategory.homologyFunctor _ (-1)).map w = 0)
    (comp : u ≫ ψ = φ ≫ (dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hB) ≫
      (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e I J).val) :
    let K := (DerivedCategory.singleFunctor Mod[M] 0).obj V
    ∃ (k : K ⟶ DerivedCategory.Q.obj R.resolution)
      (l : DerivedCategory.Q.obj R.resolution ⟶ D),
      Triangle.mk k l w ∈ distTriang _ ∧
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map l) ∧
      l ≫ ψ = R.morphism ≫
        (dmDerivedPullbackIdentityIso M hM).inv.app (R.presentation.cotangentObject hM hB) ≫
        (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e R.presentation J).val := by
  subst I
  simp only [eqToHom_refl, Category.comp_id] at hx
  intro K
  refine ⟨a ≫ x.inv, x.hom ≫ u, ?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ rel _
      (Triangle.isoMk _ _ (Iso.refl _) x (Iso.refl _) ?_ ?_ ?_)
    · simp
    · simp
    · simp
  · have hu := verticalBundleHomologyIso rel edge
    rw [Functor.map_comp]
    infer_instance
  · rw [Category.assoc, comp, ← Category.assoc, hx]

/-- Compare the ordinary relative obstruction theory of a family with the obstruction morphism over the
curves of the base `B`, for the same trace. The fibre is the pulled back cotangent bundle of `B`, and
the triangle splits on every chart over which the target is a product. -/
theorem verticalFamilyTriangle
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
      ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _) :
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
    ∃ V : DifferentialStackModules M,
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing St[M])) V ∧
      Nonempty (((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V) ≅ (dmStackDerivedPullback v (SDM B) D₁.hM).obj
        (dmEtaleCotangentComplex (schemeStackMap b) (SDM B) (SDM S))) ∧
      ∃ (k : ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V) ⟶ DerivedCategory.Q.obj D₁.pot.resolution)
        (u : DerivedCategory.Q.obj D₁.pot.resolution ⟶ R.obj (A₂ ⊗ H))
        (w : R.obj (A₂ ⊗ H) ⟶ ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V)⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk k u w ∈ distTriang _ ∧
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map u) ∧
      (∀ k, (dmStackDerivedPullback (t k) D₁.hM (SDM (T k))).map w = 0) ∧
      u ≫ φ₂ = D₁.pot.morphism ≫
        (dmDerivedPullbackIdentityIso M D₁.hM).inv.app
          (D₁.pot.presentation.cotangentObject D₁.hM D₁.hB) ≫
        (RelativeDmCotangentDescent D₁.hM D₁.hM D₁.hB hB₂ p₁ p₂ (𝟙 _) i e
          D₁.pot.presentation I₂).val := by
  intro td H R A₂ I₂ J c₂ bc₂ proj₂ φ₂
  let hU := D₁.hU
  let hM := D₁.hM
  let hY := SDM Y
  let hB := SDM B
  let hS := SDM S
  let tr : R.obj H ⟶ MonoidalCategoryStruct.tensorUnit (DerivedCategory (Modules M)) :=
    td.trace ≫ (etaleDerivedTensorUnitIso M).inv
  have htr' : IsIso tr := by unfold tr; infer_instance
  have hrt : R.map (Iso.refl H).hom ≫ tr = tr := by
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  have hinv := td.invertible
  refine Exists.elim (verticalPOTRealization f n₁ ⟨M,s⟩ p₁ q₁ π ρ₁ e₁ D₁
    D₁.F rfl D₁.aS rfl H tr (Iso.refl H) hrt) fun ef₁ h => ?_
  refine h.elim fun d₁ h => ?_
  refine h.elim fun hi h => ?_
  refine h.elim fun bc₁ h => ?_
  refine h.elim fun proj₁ h => ?_
  refine h.elim fun hp₁ h => ?_
  refine h.elim fun x hx => ?_
  let d₂ := (smoothTargetRelativeDifferential p (SDM Y) (SDM B) aS₂ hU hC₂ ρ₂ hρ₂ a₂' h₂ D₁.F eF₂).val
  have hz := smoothTargetRelativeDifferential_factor p (SDM Y) (SDM B) aS₂ hU hC₂ ρ₂ hρ₂ a₂' h₂ D₁.F eF₂
  let I₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₁) hM D₁.hB D₁.a
  let G := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU D₁.hC D₁.a'
  have hc := verticalCotangentCube hM hU D₁.hB hB₂ D₁.hC hC₂ e e₂ e₁ d β coh I₁ I₂ G J
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap f)
    hY hS.isAlgebraicStack D₁.aS
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p)
    hY hB.isAlgebraicStack (schemeStackSmoothAtlas B)
  let ey := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap f) ≪≫
    (schemeStackMapCompIso p b f hf).symm
  refine Exists.elim (verticalSmoothDifferentialSquare hY hU hS.isAlgebraicStack
      hB.isAlgebraicStack D₁.hC hC₂ ey eF₂ ef₁ d δ A P G J d₁ d₂ hi ?_) fun u₁ h => ?_
  ·
    obtain ⟨z, hz'⟩ := hz
    let P' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p)
      hY hB.isAlgebraicStack aS₂
    refine ⟨z ≪≫ (dmStackDerivedPullback D₁.F hY hU).mapIso
      (dmCotangentIdentitySquareIso hY hB.isAlgebraicStack (schemeStackMap p) P' P), ?_⟩
    have ha := relativeDmCotangentDescent_atlas_change hY hU hB.isAlgebraicStack
      hC₂ D₁.F h₂ eF₂ P' P J J
    rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at ha
    rw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc, ← ha]
    exact hz'
  refine h.elim fun u₂ hd => ?_
  let l := (dmDerivedPullbackIdentityIso U hU).inv.app (G.cotangentObject hU D₁.hC) ≫
    (RelativeDmCotangentDescent hU hU D₁.hC hC₂ ρ₁ ρ₂ (𝟙 _) j d G J).val
  let m := (dmDerivedPullbackIdentityIso M hM).inv.app (I₁.cotangentObject hM D₁.hB) ≫
    (RelativeDmCotangentDescent hM hM D₁.hB hB₂ p₁ p₂ (𝟙 _) i e I₁ I₂).val
  let c₁ := (RelativeDmCotangentDescent hM hU D₁.hB D₁.hC p₁ ρ₁ π q₁ e₁ I₁ G).val
  refine Exists.elim (@verticalSmoothIntegrationBundle Y B S f p b _ _ _ hf
    hY hB hS U M π hU hM hr D₁.hc v D₁.F ev A ey td.line hinv u₁ u₂
      (G.cotangentObject hU D₁.hC) (J.cotangentObject hU hC₂)
      (I₁.cotangentObject hM D₁.hB) (I₂.cotangentObject hM hB₂)
      l m d₁ d₂ c₁ c₂ bc₁ bc₂ proj₁ proj₂ hd hc tr htr' cx cs dx ds hsch I T t htC hcov ct dt X g chart) fun V h => ?_
  refine h.elim fun hv h => ?_
  refine h.elim fun iK h => ?_
  refine ⟨V, hv, iK, ?_⟩
  refine h.elim fun u h => ?_
  refine h.elim fun a h => ?_
  refine h.elim fun w h => ?_
  refine h.elim fun rel h => ?_
  refine h.elim fun edge h => ?_
  refine h.elim fun hchart comp => ?_
  have ic₁ : IsIso c₁ := bc₁
  obtain ⟨k, l, h₁, h₂', h₃⟩ := verticalPOTSourceTriangle hM D₁.hB hB₂ i e D₁.pot I₂ hp₁
    (@universalCotangentMorphismComposite U M π hU hM _ H _ _ d₁ c₁ ic₁ tr proj₁) φ₂
    x hx rel edge comp
  exact ⟨k, l, w, h₁, h₂', hchart, h₃⟩

end HodgeAtoms.Stack
