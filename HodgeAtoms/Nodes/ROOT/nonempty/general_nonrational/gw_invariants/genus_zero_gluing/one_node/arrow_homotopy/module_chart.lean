module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_coproduct_noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import StacksFrontier.Algebra.Homology.StrictlyPerfectApproximationLocal
import Mathlib.AlgebraicGeometry.Noetherian

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A module which is finite over `A` is finite over `B` when `A` acts through a map to `B`. -/
theorem moduleFinite_of_action {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N] [Module A N] [Module B N]
    (e : A → B) (h : ∀ (a : A) (n : N), a • n = e a • n) (hf : Module.Finite A N) : Module.Finite B N := by
  obtain ⟨t, ht⟩ := hf
  refine ⟨t, top_le_iff.1 fun x _ => ?_⟩
  have hx : x ∈ Submodule.span A (t : Set N) := by rw [ht]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | smul r x _ hx => rw [h]; exact Submodule.smul_mem _ (e r) (hx trivial)

/-- A module which is finite over `A` is finite over `B` when `B` acts through a surjective map to `A`. -/
theorem moduleFinite_of_surjective_action {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N] [Module A N]
    [Module B N] (e : B → A) (he : Function.Surjective e) (h : ∀ (b : B) (n : N), b • n = e b • n)
    (hf : Module.Finite A N) : Module.Finite B N :=
  moduleFinite_of_action (Function.surjInv he)
    (fun a n => by rw [h, Function.surjInv_eq he]) hf

/-- If the objects with a property cover every object, they form a covering family of the site. -/
theorem coversTop_of_coversByProperty {C : Type*} [Category* C] {J : GrothendieckTopology C} {P : C → Prop}
    (h : Stacks.Sites.CoversByProperty P J) : J.CoversTop (fun W : {W : C // P W} => W.1) := by
  intro Y
  refine J.superset_covering ?_ (h Y)
  rintro V v ⟨W, s, w, hW, rfl⟩
  exact ⟨⟨W, hW⟩, ⟨s⟩⟩

/-- Restriction of scalars along an isomorphism of sheaves of rings preserves finite type. -/
theorem isFiniteType_restrictScalars_iso {C : Type (u + 1)} [SmallCategory C] [HasPullbacks C]
    {J : GrothendieckTopology C} [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u + 1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R R' : Sheaf J RingCat.{u + 1}} (e : R ≅ R') (M : SheafOfModules.{u + 1} R')
    (hM : M.IsFiniteType) : ((SheafOfModules.restrictScalars.{u + 1} e.hom).obj M).IsFiniteType := by
  let φ : R ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{u + 1} J J).obj R' := e.hom
  have : IsIso φ := inferInstanceAs (IsIso e.hom)
  have := Stacks.SheafOfModules.isIso_unitToPushforwardObjUnit φ
  have := hM
  exact SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint (𝟭 C) φ
    (asIso (SheafOfModules.unitToPushforwardObjUnit φ)).symm

variable {X : StackInGroupoids.{u}}

/-- A quasi-coherent module over the commutative structure sheaf is quasi-coherent over the ring-valued one. -/
theorem isQuasicoherent_restrictComparison (hX : IsDeligneMumford X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : M.IsQuasicoherent) :
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj M).IsQuasicoherent := by
  let γ := structureSheafComparison X
  have h : ((SheafOfModules.restrictScalars γ.hom).obj
      ((SheafOfModules.restrictScalars γ.inv).obj M)).IsQuasicoherent := by
    obtain ⟨⟨q⟩⟩ := hM
    exact (q.ofIsIso ((sheafRestrictEquiv γ).counitIso.app M).inv).isQuasicoherent
  exact (quasicoherent_restrict_of_isIso X hX).2 h

/-- An epimorphism of quasi-coherent modules is surjective on sections over an affine étale object. -/
theorem affineSections_surjective_of_epi (hX : IsDeligneMumford X)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) (f : M ⟶ N) [Epi f]
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hW : IsAffineEtaleObject W) :
    Function.Surjective (f.val.app (op W)).hom := by
  let γ := structureSheafComparison X
  have : (SheafOfModules.restrictScalars.{u + 1} γ.inv).IsEquivalence :=
    (sheafRestrictEquiv γ.symm).isEquivalence_functor
  have := etaleSite_hasBinaryProducts X hX
  let g := (SheafOfModules.restrictScalars.{u + 1} γ.inv).map f
  have : Epi g := inferInstance
  have : Epi (g.over W) := inferInstance
  exact affineSlice_sections_surjective hX W hW (g.over W)
    (sliceRestriction_isQuasicoherent _ (isQuasicoherent_restrictComparison hX hM) W)
    (sliceRestriction_isQuasicoherent _ (isQuasicoherent_restrictComparison hX hN) W)

/-- If a quasi-coherent module is generated by finitely many sections over `Y`, its sections over an affine étale
object mapping to `Y` form a finite module. -/
theorem affineSections_finite_of_generatingSections (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) (hF : F.IsQuasicoherent)
    {Y W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (G : (F.over Y).GeneratingSections) [G.IsFiniteType] (g : W ⟶ Y) (hW : IsAffineEtaleObject W) :
    Module.Finite ((structureSheaf X.toSchPseudofunctor).obj.obj (op W)) (F.val.obj (op W)) := by
  classical
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  let H := G.restrict g
  have : Finite H.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  have := Fintype.ofFinite H.I
  have : Epi H.π := H.epi
  have : HasBinaryProducts (Over W) := Over.ConstructProducts.over_binaryProduct_of_pullback
  have hfree : (SheafOfModules.free (R := (structureSheaf X.toSchPseudofunctor).over W) H.I).IsQuasicoherent :=
    (Stacks.SheafOfModules.Site.freePresentation H.I).isQuasicoherent
  have hs := affineSlice_sections_surjective hX W hW H.π hfree
    (sliceRestriction_isQuasicoherent F hF W)
  let T : (Over W)ᵒᵖ := op (Over.mk (𝟙 W))
  let e := SheafOfModules.freeEvalEquiv (R := (structureSheaf X.toSchPseudofunctor).over W) (I := H.I) T
  have h : Module.Finite (((structureSheaf X.toSchPseudofunctor).over W).obj.obj T) ((F.over W).val.obj T) :=
    Module.Finite.of_surjective ((H.π.val.app T).hom ∘ₗ e.symm.toLinearMap) (hs.comp e.symm.surjective)
  exact h

/-- For a quasi-coherent module of finite type, the affine étale objects over which its sections form a finite
module cover every object. -/
theorem coversByProperty_affineSections_finite (hX : IsDeligneMumford X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : M.IsQuasicoherent) (hf : M.IsFiniteType) :
    Stacks.Sites.CoversByProperty (fun W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      IsAffineEtaleObject W ∧ Module.Finite
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W)) (M.val.obj (op W)))
      (etaleTopology X.toSchPseudofunctor) := by
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  let γ := structureSheafComparison X
  let F := (SheafOfModules.restrictScalars.{u + 1} γ.inv).obj M
  have hF : F.IsQuasicoherent := isQuasicoherent_restrictComparison hX hM
  have hFf : F.IsFiniteType := isFiniteType_restrictScalars_iso γ.symm M hf
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  intro Y
  refine (etaleTopology X.toSchPseudofunctor).transitive (q.coversTop Y) _ ?_
  rintro Z a ⟨i, ⟨b⟩⟩
  refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_
    (affineEtale_coversByProperty X.toSchPseudofunctor Z)
  rintro V v ⟨W, s, w, hW, rfl⟩
  have := hq.isFiniteType i
  have hfin := affineSections_finite_of_generatingSections hX F hF (q.generators i) (w ≫ b) hW
  let e : ((structureSheaf X.toSchPseudofunctor).obj.obj (op W)) ≃+*
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W)) :=
    ringEquivAt ((sheafToPresheaf _ _).mapIso γ.symm) (op W)
  letI : Module ((structureSheaf X.toSchPseudofunctor).obj.obj (op W)) (M.val.obj (op W)) :=
    Module.compHom _ e.toRingHom
  have hfin' : Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
      (M.val.obj (op W)) := moduleFinite_of_action e (fun _ _ => rfl) hfin
  exact ⟨W, s, w ≫ a, ⟨hW, hfin'⟩, (Category.assoc _ _ _).symm⟩

/-- A quasi-coherent module of finite type has finite sections over the members of a covering family of affine
étale objects. -/
theorem coversTop_affineSections_finite (hX : IsDeligneMumford X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : M.IsQuasicoherent) (hf : M.IsFiniteType) :
    (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun W : {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor // IsAffineEtaleObject W ∧
        Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
          (M.val.obj (op W))} => W.1) :=
  coversTop_of_coversByProperty (coversByProperty_affineSections_finite hX hM hf)

/-- A quasi-coherent module whose sections over a covering family of affine étale objects are finite modules is of
finite type. -/
theorem isFiniteType_of_affineSections (hX : IsDeligneMumford X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : M.IsQuasicoherent) {ι : Type (u + 1)} (U : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : ∀ i, IsAffineEtaleObject (U i)) (hc : (etaleTopology X.toSchPseudofunctor).CoversTop U)
    (hf : ∀ i, Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (U i)))
      (M.val.obj (op (U i)))) : M.IsFiniteType := by
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  let γ := structureSheafComparison X
  let F := (SheafOfModules.restrictScalars.{u + 1} γ.inv).obj M
  have hF : F.IsQuasicoherent := isQuasicoherent_restrictComparison hX hM
  have hi : ∀ i, (F.over (U i)).IsFiniteType := by
    intro i
    have := affineSlice_associatedSheaf_unit_isIso X hX (U i) (hU i)
    have hP : Nonempty (F.over (U i)).Presentation := affineSlice_qcoh_presentation X hX (U i) (hU i) _
      (sliceRestriction_isQuasicoherent F hF (U i))
    have hc' := associatedSheafAdjunction_counit_app_isIso_of_presentation
      ((structureSheaf X.toSchPseudofunctor).over (U i)) Over.mkIdTerminal.{u + 1, u + 1} hP
    refine isFiniteType_of_counit_isIso_associatedSheaf ((structureSheaf X.toSchPseudofunctor).over (U i))
      Over.mkIdTerminal.{u + 1, u + 1} (F.over (U i)) hc' ?_
    let e : ((structureSheaf X.toSchPseudofunctor).obj.obj (op (U i))) ≃+*
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (U i))) :=
      ringEquivAt ((sheafToPresheaf _ _).mapIso γ.symm) (op (U i))
    letI : Module ((structureSheaf X.toSchPseudofunctor).obj.obj (op (U i))) (M.val.obj (op (U i))) :=
      Module.compHom _ e.toRingHom
    have h : Module.Finite ((structureSheaf X.toSchPseudofunctor).obj.obj (op (U i))) (M.val.obj (op (U i))) :=
      moduleFinite_of_surjective_action e e.surjective (fun _ _ => rfl) (hf i)
    exact h
  have := hi
  have hFf : F.IsFiniteType := SheafOfModules.IsFiniteType.oka_of_coversTop F U hc
  have := isFiniteType_restrictScalars_iso γ F hFf
  exact SheafOfModules.IsFiniteType.of_iso (M := (SheafOfModules.restrictScalars.{u + 1} γ.hom).obj F)
    ((sheafRestrictEquiv γ).counitIso.app M)

/-- The ring of an affine étale object of a stack locally of finite type over a locally Noetherian scheme is
Noetherian. -/
theorem affineSections_isNoetherianRing {B : Scheme.{u}} [IsLocallyNoetherian B] {Z : StackOver B}
    (hZ : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Z)
    (W : AlgebraicSpaceEtaleObject Z.X.toSchPseudofunctor) (hW : IsAffineEtaleObject W) :
    IsNoetherianRing ((structureSheafCommRing Z.X.toSchPseudofunctor).obj.obj (op W)) := by
  obtain ⟨A, hA, ⟨e⟩⟩ := (isAffineEtaleObject_iff W).1 hW
  let v : (schemeStack A).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
    (ofPresheafHom e.inv.hom).vcomp W.v
  have hv : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale (ofPresheafHom e.inv.hom) W.v
      ((isEtaleSpaceHom_iff e.inv).1 (iso_isEtaleSpaceHom e.symm)) W.isEtale
  have hv' : IsRepresentableWith (HoldsViaSome @Smooth) v := by
    refine ⟨hv.1, hv.2.1, fun T s => ?_⟩
    obtain ⟨R, π, hπ⟩ := hv.2.2 T s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have : IsLocallyNoetherian A := HodgeAtoms.isLocallyNoetherian_chartScheme hZ v hv' _
    (eqToIso (schemeStackMap_preimage_homOfStrongTrans (v.vcomp Z.toBase)).symm)
  have : IsNoetherianRing Γ(A, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top A⟩
  let e₁ := assocSecS_structureSheafEquivOfIso Z.X.toSchPseudofunctor W e
  let e₂ : ((structureSheafCommRing Z.X.toSchPseudofunctor).obj.obj (op W)) ≃+*
      ((structureSheaf Z.X.toSchPseudofunctor).obj.obj (op W)) :=
    ringEquivAt ((sheafToPresheaf _ _).mapIso (structureSheafComparison Z.X)) (op W)
  exact isNoetherianRing_of_ringEquiv Γ(A, ⊤) (e₂.trans e₁).symm

end HodgeAtoms.Stack
