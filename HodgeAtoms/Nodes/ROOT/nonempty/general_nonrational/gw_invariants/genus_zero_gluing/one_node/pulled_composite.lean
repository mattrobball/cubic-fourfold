module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.composite_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent

import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.projection_iso

import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

set_option cleanup.letToHave false in
/-- Two stable-map squares, for smooth targets over possibly different schemes, are compared by a
Cartesian square of their universal curves. If the target differentials correspond, then the pullback of the first obstruction
morphism is the second one, up to an isomorphism of the obstruction complexes. -/
theorem cotangentComposite_pullback_map
    {Y₁ S₁ Y₂ S₂ : Scheme.{0}} (y₁ : Y₁ ⟶ S₁) (y₂ : Y₂ ⟶ S₂) [Smooth y₁] [Smooth y₂]
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ M₁) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ M₂) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    (τ : StackInGroupoids.Hom M₂ M₁) (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁) (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hY₁ : IsDeligneMumford (schemeStack Y₁)) (hS₁ : IsDeligneMumford (schemeStack S₁))
    (hY₂ : IsDeligneMumford (schemeStack Y₂)) (hS₂ : IsDeligneMumford (schemeStack S₂))
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (h₁ : StackInGroupoids.Hom C₁ (schemeStack S₁)) (F₁ : StackInGroupoids.Hom U₁ (schemeStack Y₁))
    (eF₁ : Cell(U₁, schemeStack S₁; F₁.vcomp (schemeStackMap y₁), ρ₁.vcomp h₁))
    (h₂ : StackInGroupoids.Hom C₂ (schemeStack S₂)) (F₂ : StackInGroupoids.Hom U₂ (schemeStack Y₂))
    (eF₂ : Cell(U₂, schemeStack S₂; F₂.vcomp (schemeStackMap y₂), ρ₂.vcomp h₂))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc₁ : hasAffineNodalSchemeCharts π₁) (hc₂ : hasAffineNodalSchemeCharts π₂)
    (hDesc₁ : CotangentMorphismDescentOnSquare y₁ p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hY₁ hS₁ hρ₁
      h₁ F₁ eF₁ system hc₁)
    (a₁ : SmoothAtlas B₁.toSchPseudofunctor) (a₁' : SmoothAtlas C₁.toSchPseudofunctor)
    (aS₁ : SmoothAtlas (schemeStack S₁).toSchPseudofunctor)
    (a₂ : SmoothAtlas B₂.toSchPseudofunctor) (a₂' : SmoothAtlas C₂.toSchPseudofunctor)
    (aS₂ : SmoothAtlas (schemeStack S₂).toSchPseudofunctor) :
    let I₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₁) hM₁ hB₁ a₁
    let I₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ a₁'
    let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ a₂
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ a₂'
    let G := dmStackDerivedPullback τ hM₁ hM₂
    let J := dmStackDerivedPullback θ hU₁ hU₂
    let m := (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c I₁ I₂).val
    let l := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ I₁' I₂').val
    let c₁ := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ I₁ I₁').val
    let c₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ I₂ I₂').val
    let K₁ := I₁.cotangentObject hM₁ hB₁
    let K₂ := I₂.cotangentObject hM₂ hB₂
    let L₁ := I₁'.cotangentObject hU₁ hC₁
    let L₂ := I₂'.cotangentObject hU₂ hC₂
    let Ω₁ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y₁) hS₁ hY₁).structureMap).1
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y₂) hS₂ hY₂).structureMap).1
    let A₁ := (DerivedCategory.singleFunctor (Mod[U₁]) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F₁ hY₁ hU₁)).obj Ω₁)
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F₂ hY₂ hU₂)).obj Ω₂)
    let H₁ := (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj
      (system.descent π₁ hU₁ hM₁ hc₁).data.line
    let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
      (system.descent π₂ hU₂ hM₂ hc₂).data.line
    let tr₁ := @NodalTraceData.trace U₁ M₁ π₁ hU₁ hM₁ tr (system.descent π₁ hU₁ hM₁ hc₁).data ≫
      (etaleDerivedTensorUnitIso M₁).inv
    let tr₂ := @NodalTraceData.trace U₂ M₂ π₂ hU₂ hM₂ tr (system.descent π₂ hU₂ hM₂ hc₂).data ≫
      (etaleDerivedTensorUnitIso M₂).inv
    let d₁ := (smoothTargetRelativeDifferential y₁ hY₁ hS₁ aS₁ hU₁ hC₁ ρ₁ hρ₁ a₁' h₁ F₁ eF₁).val
    let d₂ := (smoothTargetRelativeDifferential y₂ hY₂ hS₂ aS₂ hU₂ hC₂ ρ₂ hρ₂ a₂' h₂ F₂ eF₂).val
    ∀ (hbc₁ : IsIso c₁) (hbc₂ : IsIso c₂)
      (hproj₁ : IsIso ((canonicalProjectionMorphism (Ring[M₁]) (Ring[U₁])
        (inducedEtaleRingedToposMorphism π₁ hM₁ hU₁)).1 H₁ K₁))
      (hproj₂ : IsIso ((canonicalProjectionMorphism (Ring[M₂]) (Ring[U₂])
        (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).1 H₂ K₂)),
      (∃ α : J.obj A₁ ≅ A₂, α.hom ≫ d₂ = J.map d₁ ≫ l) →
      let φ₁ := @universalCotangentMorphismComposite U₁ M₁ π₁ hU₁ hM₁ A₁ H₁ L₁ K₁ d₁ c₁ hbc₁
        tr₁ hproj₁
      let φ₂ := @universalCotangentMorphismComposite U₂ M₂ π₂ hU₂ hM₂ A₂ H₂ L₂ K₂ d₂ c₂ hbc₂
        tr₂ hproj₂
      ∃ ε : G.obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ hM₁ hU₁)).obj
            (A₁ ⊗ H₁)) ≅
          (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).obj (A₂ ⊗ H₂),
        ε.hom ≫ φ₂ = G.map φ₁ ≫ m := by
  intro I₁ I₁' I₂ I₂' G J m l c₁ c₂ K₁ K₂ L₁ L₂ Ω₁ Ω₂ A₁ A₂ H₁ H₂ tr₁ tr₂ d₁ d₂
    hbc₁ hbc₂ hproj₁ hproj₂ hdifferential φ₁ φ₂
  obtain ⟨α, hα⟩ := hdifferential
  rcases (cotangentMorphismDescentOnSquare_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hDesc₁
    with ⟨_, _, _, _, hBC₁, _⟩
  refine Exists.elim ((universalCotangentMorphismBaseChange_iff ..).mp (hBC₁ a₁ a₁' aS₁)
      τ θ π₂ sq hM₂ hU₂) fun hc' hA => ?_
  refine Exists.elim hA fun hbc' hA => ?_
  refine Exists.elim hA fun hproj' hA => ?_
  have hbIso := hA.1
  have htIso := hA.2.1
  have hBCeq := hA.2.2.1
  let R₂ := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)
  let ψ := (dmDerivedPullbackCompIso τ π₂ hM₁ hM₂ hU₂).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM₁ hU₂ (cartesianSquareCell sq)).symm ≪≫
      dmDerivedPullbackCompIso π₁ θ hM₁ hU₁ hU₂
  let c' := ψ.hom.app K₁ ≫ J.map c₁
  have hcc : (dmStackDerivedPullback π₂ hM₂ hU₂).map m ≫ c₂ = c' ≫ l :=
    relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ p₂ q₁ q₂
      π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC (cartesianSquareCell sq) eρ hpt I₁ I₂ I₁' I₂'
  have hfactor : (J.map d₁ ≫ inv c') ≫ (dmStackDerivedPullback π₂ hM₂ hU₂).map m =
      (α.hom ≫ d₂) ≫ inv c₂ := by
    apply (cancel_mono c₂).mp
    rw [Category.assoc, Category.assoc, hcc, IsIso.inv_hom_id_assoc,
      Category.assoc (α.hom ≫ d₂), IsIso.inv_hom_id, Category.comp_id, hα]
  have hpost := @sqCompositePostcomp U₂ M₂ π₂ hU₂ hM₂ (J.obj A₁) H₂ (J.obj L₁) L₂
    (G.obj K₁) K₂ (J.map d₁) (α.hom ≫ d₂) c' c₂ m hbc' hbc₂ hproj' hproj₂ tr₂ hfactor
  have hd : d₂ = α.inv ≫ (α.hom ≫ d₂) ≫ (Iso.refl L₂).hom := by
    rw [Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc]
  have htrace : R₂.map (Iso.refl H₂).hom ≫ tr₂ = tr₂ := by
    rw [Iso.refl_hom, R₂.map_id, Category.id_comp]
  have comparison := @universalCotangentMorphismComposite_iso U₂ M₂ π₂ hU₂ hM₂
    (J.obj A₁) A₂ H₂ H₂ L₂ L₂ K₂ K₂
    α (Iso.refl H₂) (Iso.refl L₂) (Iso.refl K₂) (α.hom ≫ d₂) d₂ c₂ c₂ hbc₂ hbc₂ tr₂ tr₂
    hproj₂ hproj₂ hproj₂ hd (by simp) htrace
  obtain ⟨ε₀, hε₀⟩ := comparison
  rw [Iso.refl_hom, Category.comp_id, ← hpost] at hε₀
  refine ⟨@asIso _ _ _ _ _ hbIso ≪≫ R₂.mapIso (@asIso _ _ _ _ _ htIso) ≪≫ ε₀, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hε₀, hBCeq]
  simp only [asIso_hom, Functor.mapIso_hom, Category.assoc]
  rfl

end HodgeAtoms.Stack
