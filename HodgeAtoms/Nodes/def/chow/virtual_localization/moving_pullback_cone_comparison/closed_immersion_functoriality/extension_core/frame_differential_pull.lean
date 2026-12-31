module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.top_pullback
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

/-- Restrict the target scalars of a map specified by its values and linearity laws. -/
theorem coneSpecialization_restrictFrame {R A : Type} {B : Type 1}
    [CommRing R] [CommRing A] [Ring B] {L : Type} [AddCommGroup L] [Module R L]
    (a : R →+* A) (τ : A →+* B) (M : ModuleCat.{1} B) {n : ℕ}
    (x : Fin n → L) (y : Fin n → M) (v : L → M)
    (ha : ∀ x z, v (x + z) = v x + v z) (hs : ∀ r x, v (r • x) = τ (a r) • v x)
    (he : ∀ i, v (x i) = y i) :
    letI : Module A M := Module.compHom M τ
    ∃ f : L →ₛₗ[a] M, ∀ i, f (x i) = y i := by
  let : Module A M := Module.compHom M τ
  exact ⟨{ toFun := v, map_add' := ha, map_smul' := hs }, he⟩

set_option backward.isDefEq.respectTransparency false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- Transport the chart differential through the two section pairs of the
lifted representative. The prescribed values use the pulled differential. -/
theorem coneSpecialization_frameDifferentialPull {k A : Type} [CommRing k] [CommRing A]
    {X S X' S' : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {p' : StackInGroupoids.Hom X' S'} (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
    (g : StackInGroupoids.Hom X' X) (l : W'.U ⟶ W.U)
    {N E : DifferentialStackModules X} (d : N ⟶ E)
    [Algebra k Γ(W.P, ⊤)] (a : Γ(W.P, ⊤) →+* A) (ρ : A →+* Γ(W'.U, ⊤))
    (ha : ∀ r, ρ (a r) = l.appTop (W.i.appTop r)) {n : ℕ} (γ : Fin n → Γ(W.P, ⊤))
    (M : W.U.Modules) (ω : KaehlerDifferential k Γ(W.P, ⊤) →ₛₗ[W.i.appTop.hom] Γ(M, ⊤)) :
    let Z := (normalSheafChartEtaleObject W).object
    let Z' := (normalSheafChartEtaleObject W').object
    let T : AlgebraicSpaceEtaleObject (schemeStack W'.U).toSchPseudofunctor := TopChart W'.U
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
    let F : DifferentialStackModules X ⥤ DifferentialStackModules X' :=
      Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hX')
    let P : DifferentialStackModules X' ⥤ DifferentialStackModules (schemeStack W'.U) :=
      Sheaf.modulePullback (structureSheafCommRing X'.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor) (inducedEtaleRingedToposMorphism W'.toSource hX' hU)
    let τ : A →+* (ringCatSheaf (structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor)).obj.obj (op T) :=
      ((toSheafify (etaleTopology (schemeStack W'.U).toSchPseudofunctor)
        (structurePresheaf (schemeStack W'.U).toSchPseudofunctor)).app (op T)).hom.comp
          ((representedGlobalSectionsEvaluation (⊤ : W'.U.Opens).toScheme).symm.toRingHom.comp
            ((⊤ : W'.U.Opens).ι.appTop.hom.comp ρ))
    ∀ (u : (sectionPairPresheaf g Z hX hX').obj (op Z'))
      (_ : u.1 = AlgSpace.ofScheme.map l)
      (pt : (sectionPairPresheaf W'.toSource Z' hX' hU).obj (op T))
      (_ : pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX' Z').obj T).hom)
      (e : Γ(M, ⊤) ≃+ E.val.obj (op Z))
      (_ : ∀ (r : Γ(W.U, ⊤)) x, e (r • x) =
        chartRingSection X Z ((representedGlobalSectionsEvaluation W.U).symm r) • e x)
      (y : Fin n → N.val.obj (op Z)),
      (∀ j, e (ω (KaehlerDifferential.D k Γ(W.P, ⊤) (γ j))) = d.val.app (op Z) (y j)) →
    let y' := fun j => etaleSectionPullbackPub g hX hX' N Z Z' u (y j)
    let s : Fin n → (P.obj (F.obj N)).val.obj (op T) := fun j => etaleSectionPullbackPub W'.toSource hX' hU (F.obj N) Z' T pt (y' j)
    let d₂ : P.obj (F.obj N) ⟶ P.obj (F.obj E) :=
      P.map (X := F.obj N) (Y := F.obj E) (F.map (X := N) (Y := E) d)
    let B := (P.obj (F.obj E)).val.obj (op T)
    let value := fun j => (d₂.val.app (op T)).hom (s j)
    letI : Module A B := Module.compHom B τ
    ∃ v : KaehlerDifferential k Γ(W.P, ⊤) →ₛₗ[a] B, ∀ j,
      v (KaehlerDifferential.D k Γ(W.P, ⊤) (γ j)) =
        value j := by
  intro Z Z' T hU F P τ u hu pt hp e he y hy y' s d₂ B value
  have ht : pt.1 = AlgSpace.ofScheme.map (⊤ : W'.U.Opens).ι := by
    rw [hp]
    ext V x
    change (x ≫ (⊤ : W'.U.Opens).ι) ≫ 𝟙 W'.U = x ≫ (⊤ : W'.U.Opens).ι
    rw [Category.comp_id]
  let v := fun x => etaleSectionPullbackPub W'.toSource hX' hU (F.obj E) Z' T pt
    (etaleSectionPullbackPub g hX hX' E Z Z' u (e (ω x)))
  refine coneSpecialization_restrictFrame a τ B
    (fun i => KaehlerDifferential.D k Γ(W.P, ⊤) (γ i)) value v ?_ ?_ ?_
  · intro x z
    simp only [v, map_add, etaleSectionPullbackPub_add]
  · intro r x
    dsimp only [v]
    rw [ω.map_smulₛₗ, he, etaleSectionPullbackPub_smul, etaleSectionPullbackPub_smul,
      hu, ht, chartRingSection_eq]
    have h₁ := representedGlobalSectionsEvaluation_transport W.U W'.U l (W.i.appTop r)
    have h₂ := representedGlobalSectionsEvaluation_transport W'.U _ (⊤ : W'.U.Opens).ι (l.appTop (W.i.appTop r))
    rw [← ha] at h₂
    rw [← ha] at h₁
    exact congrArg (fun z => (toSheafify (etaleTopology (schemeStack W'.U).toSchPseudofunctor)
      (structurePresheaf (schemeStack W'.U).toSchPseudofunctor)).app (op T) z • v x)
        ((congrArg (globalFunctionsMap (yoneda.map (⊤ : W'.U.Opens).ι)) h₁).trans h₂)
  · intro j
    change v _ = _
    dsimp only [v]
    rw [hy, etaleSectionPullbackPub_naturality_pub]
    exact etaleSectionPullbackPub_naturality_pub W'.toSource hX' hU (F.map d) Z' T pt (y' j)

end HodgeAtoms.Stack
