module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.chart_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.tensor_chart
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.section_adjunction
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency true

/-- If the projection comparison is invertible on a class of objects, a natural
representation of sections by the direct image gives a natural representation of
pullback sections by tensoring with the direct image of the unit. -/
theorem sectionEquivOfProjectionIso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (P : C ⥤ D) (F : D ⥤ C)
    [F.LaxMonoidal] (adj : P ⊣ F) (Q : C → Prop)
    (S : D → Type*) (map : ∀ {B Z : D}, (B ⟶ Z) → S B → S Z)
    (e : ∀ N, ((𝟙_ C ⟶ F.obj N) ≃ S N))
    (he : ∀ N M (f : N ⟶ M) t, map f (e N t) = e M (t ≫ F.map f)) :
    let A := F.obj (𝟙_ D)
    let m := fun H : C => (A ◁ adj.unit.app H) ≫
      Functor.LaxMonoidal.μ F (𝟙_ D) (P.obj H) ≫ F.map (λ_ (P.obj H)).hom
    (∀ Z, Q Z → IsIso (m Z)) →
    ∃ i : ∀ Z, Q Z → ((𝟙_ C ⟶ A ⊗ Z) ≃ S (P.obj Z)),
      ∀ B Z (hB : Q B) (hZ : Q Z) (u : B ⟶ Z) t,
        map (P.map u) (i B hB t) = i Z hZ (t ≫ A ◁ u) := by
  intro A m hi
  let i := fun Z (hZ : Q Z) => @asIso _ _ _ _ (m Z) (hi Z hZ)
  refine ⟨fun Z hZ => (i Z hZ).homToEquiv.trans (e (P.obj Z)), ?_⟩
  intro B Z hB hZ u t
  have hnat : A ◁ u ≫ m Z = m B ≫ F.map (P.map u) :=
    affineModuleProjectionNatural P F adj u
  refine (he _ _ (P.map u) (t ≫ m B)).trans (congrArg (e (P.obj Z)) ?_)
  change (t ≫ m B) ≫ F.map (P.map u) = (t ≫ A ◁ u) ≫ m Z
  rw [Category.assoc, ← hnat, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The section formula for a morphism of ringed topoi follows from the
sectionwise projection comparison on a covering class of objects. -/
theorem projectionEquivOnSite
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {T : Sheaf K CommRingCat.{1}}
    (φ : Sheaf.RingedToposMorphism R T) {W : C → Prop} (hw : Stacks.Sites.CoversByProperty W J) :
    let P := Sheaf.modulePullback R T φ
    let F := Sheaf.moduleDirectImage φ
    letI := Sheaf.moduleDirectImageLaxMonoidal R T φ
    let adj := Sheaf.modulePullbackDirectImageAdjunction R T φ
    let L := 𝟙_ (SheafOfModules.{1} (ringCatSheaf T))
    let A := F.obj L
    let Q := SheafOfModules.isQuasicoherent (ringCatSheaf R)
    (∃ e : ∀ N : SheafOfModules.{1} (ringCatSheaf T),
      ((𝟙_ (SheafOfModules.{1} (ringCatSheaf R)) ⟶ F.obj N) ≃ N.sections),
      ∀ N M (f : N ⟶ M) t, SheafOfModules.sectionsMap f (e N t) = e M (t ≫ F.map f)) →
    (∀ (M : SheafOfModules.{1} (ringCatSheaf R)), Q M → ∀ V, W V →
      let m := (A ◁ adj.unit.app M) ≫ Functor.LaxMonoidal.μ F L (P.obj M) ≫ F.map (λ_ (P.obj M)).hom
      IsIso (((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A M ≫ m.val)).app (op V))) →
    ∃ e : ∀ Z, Q Z → ((𝟙_ (SheafOfModules.{1} (ringCatSheaf R)) ⟶ A ⊗ Z) ≃ (P.obj Z).sections),
      ∀ B Z (hB : Q B) (hZ : Q Z) (u : B ⟶ Z) t,
        SheafOfModules.sectionsMap (P.map u) (e B hB t) = e Z hZ (t ≫ A ◁ u) := by
  intro P F adj L A Q h hchart
  let _ := Sheaf.moduleDirectImageLaxMonoidal R T φ
  obtain ⟨e,he⟩ := h
  refine sectionEquivOfProjectionIso P F adj Q (fun M => M.sections)
    (fun u => SheafOfModules.sectionsMap u) e he ?_
  intro M hM
  let m := (A ◁ adj.unit.app M) ≫ Functor.LaxMonoidal.μ F L (P.obj M) ≫ F.map (λ_ (P.obj M)).hom
  exact isIsoOfTensorChart R A M (F.obj (P.obj M)) m hw (hchart M hM)

set_option backward.isDefEq.respectTransparency false in
/-- For an affine morphism from a scheme to a Deligne–Mumford stack, sections of a pulled-back quasi-coherent module are naturally identified with sections of its tensor product with the direct image of the structure sheaf. -/
theorem sectionOfAffineProjection
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith affineOverTest p) :
    let hU := schemeStack_isDeligneMumford U
    let P := dmModulePullback p hX hU
    let F := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hU)
    let A := F.obj (𝟙_ (DifferentialStackModules (schemeStack U)))
    let Q := SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    ∃ e : ∀ (Z : DifferentialStackModules X), Q Z →
        ((𝟙_ (DifferentialStackModules X) ⟶ A ⊗ Z) ≃ (P.obj Z).sections),
      ∀ (B Z : DifferentialStackModules X) (hB : Q B) (hZ : Q Z) (u : B ⟶ Z) t,
        SheafOfModules.sectionsMap (P.map u) (e B hB t) = e Z hZ (t ≫ A ◁ u) := by
  intro hU
  rw [dmModulePullback_def]
  exact projectionEquivOnSite (inducedEtaleRingedToposMorphism p hX hU)
    (affineEtale_coversByProperty X.toSchPseudofunctor)
    (sectionsOfPullbackNatural p hX hU) (fun M hM V hV => by
      obtain ⟨W,s,hW,hc⟩ := exists_affine_cartesian_chart p hX hU hp V hV
      exact projectionTensorChartIso p hX hU V W s hc hV hW M hM)

end HodgeAtoms
