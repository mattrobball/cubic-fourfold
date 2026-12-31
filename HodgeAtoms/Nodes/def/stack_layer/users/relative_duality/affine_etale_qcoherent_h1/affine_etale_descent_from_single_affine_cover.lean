module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_associated_sheaf_unit_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.counit_over_iso_of_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_presentation_over_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
import TauCeti.RingTheory.Flat.EffectiveDescent
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_cover_sections_faithfully_flat.commring_comap_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_cover_sections_faithfully_flat.commring_flat
import Mathlib.RingTheory.Flat.IsBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.points_lift_of_jointly_surjective
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.ring_pushout
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.pushout_base_change

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For any pseudofunctor `X` on schemes, the structure sheaf on any object of `X_et` is
commutative. -/
private theorem affineEtaleQcohStructureSectionsCommutative (X : SchPseudofunctor.{u})
    (W : AlgebraicSpaceEtaleObject X) :
    IsMulCommutative ((structureSheaf X).obj.obj (op W)) := by
  let i := (sheafToPresheaf _ _).mapIso (structureSheafComparison_gen X)
  let e : ((structureSheaf X).obj.obj (op W)) ≃+*
      ((structureSheafCommRing X).obj.obj (op W)) :=
    (i.app (op W)).symm.ringCatIsoToRingEquiv
  exact ⟨⟨fun a b => e.injective
    ((e.map_mul a b).trans ((mul_comm (e a) (e b)).trans (e.map_mul b a).symm))⟩⟩

/-- For a pseudofunctor `X` on schemes, a morphism `f : V ⟶ U` of its small étale site between
objects whose underlying algebraic spaces are isomorphic to affine schemes is étale on underlying
algebraic spaces. -/
private theorem affineEtaleQcohEtaleSpaceHom (X : SchPseudofunctor.{u})
    {V U : AlgebraicSpaceEtaleObject X} {A' A : Scheme.{u}}
    (e' : V.V ≅ AlgSpace.ofScheme.obj A') (e : U.V ≅ AlgSpace.ofScheme.obj A) (f : V ⟶ U) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
  let pU : U.V.obj ≅ yoneda.obj A :=
    { hom := e.hom.hom, inv := e.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e.hom_inv_id
      inv_hom_id := by
        change e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
        exact congrArg InducedCategory.Hom.hom e.inv_hom_id }
  let pV : V.V.obj ≅ yoneda.obj A' :=
    { hom := e'.hom.hom, inv := e'.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e'.hom_inv_id
      inv_hom_id := by
        change e'.inv.hom ≫ e'.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A').obj
        exact congrArg InducedCategory.Hom.hom e'.inv_hom_id }
  have hEt : IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
    rw [isEtaleSpaceHom_iff]
    refine ⟨fun T => (ofAlgSpace V.V).isGroupoid T, fun T => (ofAlgSpace U.V).isGroupoid T,
      fun T t => ?_⟩
    let tX : (schemeStack T).toSchPseudofunctor ⟶ X :=
      t ≫ (U.v : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X)
    obtain ⟨RU, hU⟩ := V.isEtale.2.2 T tX
    obtain ⟨RV, hV⟩ := U.isEtale.2.2 T tX
    obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
      (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X)
      (U.v : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X)
      (EtaleSiteHom.φ f) (EtaleSiteHom.α f) (fun k x => EtaleSiteHom.α_naturality f k x) t RU RV
    have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
      ψ σ _ eP h₁ h₂ h₃ hU hV
    obtain ⟨R, er, hb⟩ := exists_spaceRep_toBase_eq (X := V.V) (Y := U.V)
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ f).hom) (t := t)
      (isAlgebraicSpace_pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)
        V.V.property (IsAlgebraicSpace.yoneda_obj T) U.V.property)
      (IsPullback.of_hasPullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t))
    refine ⟨R, ?_⟩
    have key : ∀ {S : SchemePresheaf.{u}}
        (es : S = pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)),
        HoldsViaSome @Etale (eqToHom es ≫ pullback.snd (EtaleSiteHom.φ f).hom
          (homOfStrongTrans t)) := by
      rintro S rfl
      rw [eqToHom_refl, Category.id_comp]
      exact hq
    rw [hb]
    exact key er
  -- conclude that `EtaleSiteHom (EtaleSiteHom.φ f)` holds by pulling back along the scheme map `g`
  -- attached to `f`, and using that `Etale` is stable under pullback
  let g : A' ⟶ A := yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom)
  have hg : yoneda.map g = e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom :=
    yoneda.map_preimage _
  have hEg : Etale g := affineEtaleObject_hom_etale X e' e f
  obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).1 hEt).2.2 A
    (CategoryTheory.Pseudofunctor.ofPresheafMap e.inv.hom)
  obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ f).hom) R
  have hk' : IsPullback k R.toBase (EtaleSiteHom.φ f).hom e.inv.hom := hk
  let e_inv : yoneda.obj A ⟶ U.V.obj := e.inv.hom
  let e_hom : U.V.obj ⟶ yoneda.obj A := e.hom.hom
  let e'_inv : yoneda.obj A' ⟶ V.V.obj := e'.inv.hom
  let e'_hom : V.V.obj ⟶ yoneda.obj A' := e'.hom.hom
  have hpb_f : IsPullback e'_inv (yoneda.map g) (EtaleSiteHom.φ f).hom e_inv := by
    have he_hi : e_hom ≫ e_inv = 𝟙 U.V.obj := congrArg InducedCategory.Hom.hom e.hom_inv_id
    have he_ih : e_inv ≫ e_hom = 𝟙 (yoneda.obj A) := by
      change e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
      exact congrArg InducedCategory.Hom.hom e.inv_hom_id
    have he'_hi : e'_hom ≫ e'_inv = 𝟙 V.V.obj := congrArg InducedCategory.Hom.hom e'.hom_inv_id
    have he'_ih : e'_inv ≫ e'_hom = 𝟙 (yoneda.obj A') := by
      change e'.inv.hom ≫ e'.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A').obj
      exact congrArg InducedCategory.Hom.hom e'.inv_hom_id
    have hcomm : e'_inv ≫ (EtaleSiteHom.φ f).hom = yoneda.map g ≫ e_inv := by
      rw [hg]
      calc e'_inv ≫ (EtaleSiteHom.φ f).hom
          = e'_inv ≫ (EtaleSiteHom.φ f).hom ≫ 𝟙 U.V.obj := by simp
        _ = e'_inv ≫ (EtaleSiteHom.φ f).hom ≫ (e_hom ≫ e_inv) := by rw [he_hi]
        _ = (e'_inv ≫ (EtaleSiteHom.φ f).hom ≫ e_hom) ≫ e_inv := by
            simp only [Category.assoc]
    have : IsIso e_inv := ⟨e_hom, he_ih, he_hi⟩
    have : IsIso e'_inv := ⟨e'_hom, he'_ih, he'_hi⟩
    exact IsPullback.of_horiz_isIso ⟨hcomm⟩
  let isoR : R.space ≅ yoneda.obj A' := hk'.isoIsPullback _ _ hpb_f
  have hfac : isoR.inv ≫ R.toBase = yoneda.map g := hk'.isoIsPullback_inv_snd _ _ hpb_f
  have hHVS : HoldsViaSome @Etale (yoneda.map g) := by
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
    refine (holdsViaSome_iff_exists (yoneda.map g)).2
      ⟨⟨π.U, π.a ≫ isoR.hom, π.isEtaleAtlas.comp_iso isoR⟩, ?_⟩
    have heq : (π.a ≫ isoR.hom) ≫ yoneda.map g = π.a ≫ R.toBase := by
      rw [Category.assoc, ← hfac, Iso.hom_inv_id_assoc]
    show Etale (yoneda.preimage ((π.a ≫ isoR.hom) ≫ yoneda.map g))
    rw [heq]
    exact hπ
  have he2 : Etale g := (holdsViaSome_etale_iff_scheme_etale_component g).1 hHVS
  -- both proofs of `Etale g` agree (`Etale` is a `Prop`), so `hEt` holds
  -- and since `IsEtaleSpaceHom φf := IsRepresentableWith ... (ofPresheafMap φf)` and
  -- `hEt` is exactly that statement for `V = V.V`, `U = U.V`, we are done.
  exact hEt

/-- For any pseudofunctor `X` on schemes and a morphism `f : V ⟶ U` of its small étale site whose
source and target are identified with schemes `A'` and `A`, the global functions of each are the
global sections of its scheme, and restriction along `f` is the map on global sections of the
étale morphism `A' ⟶ A` corresponding to `f`. -/
private theorem affineEtaleQcohStructurePresheafSections (X : SchPseudofunctor.{u})
    {V U : AlgebraicSpaceEtaleObject X} {A' A : Scheme.{u}}
    (e' : V.V ≅ AlgSpace.ofScheme.obj A') (e : U.V ≅ AlgSpace.ofScheme.obj A) (f : V ⟶ U) :
    ∃ (σU : (structurePresheaf X).obj (op U) ≃+* Γ(A, ⊤))
      (σV : (structurePresheaf X).obj (op V) ≃+* Γ(A', ⊤))
      (g : A' ⟶ A),
      Etale g ∧ yoneda.map g = e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom ∧
      ∀ s, σV (((structurePresheaf X).map f.op).hom s) = g.appTop.hom (σU s) := by
  let pU : U.V.obj ≅ yoneda.obj A :=
    { hom := e.hom.hom, inv := e.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e.hom_inv_id
      inv_hom_id := by
        change e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
        exact congrArg InducedCategory.Hom.hom e.inv_hom_id }
  let pV : V.V.obj ≅ yoneda.obj A' :=
    { hom := e'.hom.hom, inv := e'.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e'.hom_inv_id
      inv_hom_id := by
        change e'.inv.hom ≫ e'.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A').obj
        exact congrArg InducedCategory.Hom.hom e'.inv_hom_id }
  let g : A' ⟶ A := yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom)
  have hg : yoneda.map g = e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom :=
    yoneda.map_preimage _
  refine ⟨globalFunctionsEquivOfIso pU, globalFunctionsEquivOfIso pV, g,
    affineEtaleObject_hom_etale X e' e f, hg, fun s => ?_⟩
  have key : U.V.obj.map g.op (e.inv.hom.app (op A) (𝟙 A)) =
      (EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A')) := by
    have h1 : U.V.obj.map g.op (e.inv.hom.app (op A) (𝟙 A)) =
        e.inv.hom.app (op A') ((yoneda.obj A).map g.op (𝟙 A)) :=
      (NatTrans.naturality_apply (F := yoneda.obj A) (G := U.V.obj) e.inv.hom g.op (𝟙 A)).symm
    rw [h1]
    have h2 : (yoneda.map g).app (op A') (𝟙 A') =
        e.hom.hom.app (op A') ((EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A'))) := by
      rw [hg]; rfl
    have h3 : ∀ y, e.inv.hom.app (op A') (e.hom.hom.app (op A') y) = y := fun y => by
      have := congrArg InducedCategory.Hom.hom e.hom_inv_id
      change e.hom.hom ≫ e.inv.hom = 𝟙 _ at this
      exact congrArg (fun t => t.app (op A') y) this
    have h4 : (yoneda.obj A).map g.op (𝟙 A) = (yoneda.map g).app (op A') (𝟙 A') := by
      simp
    rw [h4, h2, h3]
  have hs := s.2 (j := Functor.elementsMk U.V.obj (op A) (e.inv.hom.app (op A) (𝟙 A)))
    (j' := Functor.elementsMk U.V.obj (op A')
      ((EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A'))))
    { hom := g.op, map_val := key }
  erw [globalFunctionsEquivOfIso_apply, globalFunctionsEquivOfIso_apply]
  change (globalFunctionsMap pV.inv (globalFunctionsMap (EtaleSiteHom.φ f).hom s)).1
      (Functor.elementsMk (yoneda.obj A') (op A') (𝟙 A')) =
    g.appTop.hom ((globalFunctionsMap pU.inv s).1
      (Functor.elementsMk (yoneda.obj A) (op A) (𝟙 A)))
  erw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
  change s.1 (Functor.elementsMk U.V.obj (op A')
      ((EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A')))) =
    g.appTop.hom (s.1 (Functor.elementsMk U.V.obj (op A) (e.inv.hom.app (op A) (𝟙 A))))
  rw [← hs]
  simp
  rfl

/-- For any pseudofunctor `X` on schemes, the restriction map of the commutative-ring-valued
structure sheaf along a morphism between affine objects of `X_et` is flat. -/
private theorem affineEtaleQcohStructureSheafFlat (X : SchPseudofunctor.{u})
    {U V : AlgebraicSpaceEtaleObject X} (hU : IsAffineEtaleObject U) (hV : IsAffineEtaleObject V)
    (f : V ⟶ U) :
    ((structureSheafCommRing X).obj.map f.op).hom.Flat := by
  obtain ⟨A, hA, ⟨eU⟩⟩ := hU
  obtain ⟨A', hA', ⟨eV⟩⟩ := hV
  obtain ⟨σU, σV, g, hg, -, hnat⟩ := affineEtaleQcohStructurePresheafSections X eV eU f
  have hFlat : Flat g := by
    have := hg
    infer_instance
  have hPres : ((structurePresheaf X).map f.op).hom.Flat := by
    have heq : ((structurePresheaf X).map f.op).hom =
        σV.symm.toRingHom.comp (g.appTop.hom.comp σU.toRingHom) := by
      ext s
      apply σV.injective
      simp [hnat s]
    rw [heq]
    exact ((RingHom.Flat.of_bijective σU.bijective).comp
      (HasRingHomProperty.appTop (P := @Flat) g hFlat)).comp
        (RingHom.Flat.of_bijective σV.symm.bijective)
  have hc : Presheaf.IsSheaf (etaleTopology X) (structurePresheaf X) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (structurePresheaf_isSheaf_gen X)
  let ic := CategoryTheory.isoSheafify (etaleTopology X) hc
  have hn : (structureSheafCommRing X).obj.map f.op =
      ic.inv.app (op U) ≫ (structurePresheaf X).map f.op ≫ ic.hom.app (op V) := by
    exact (Iso.eq_inv_comp (ic.app (op U))).2 (ic.hom.naturality f.op).symm
  rw [hn]
  exact ((RingHom.Flat.respectsIso.cancel_left_isIso (ic.inv.app (op U))
    ((structurePresheaf X).map f.op ≫ ic.hom.app (op V))).trans
      (RingHom.Flat.respectsIso.cancel_right_isIso
        ((structurePresheaf X).map f.op) (ic.hom.app (op V)))).2 hPres

/-- For any pseudofunctor `X` on schemes, the restriction map of the commutative-ring-valued
structure sheaf along a singleton affine étale cover of an affine object is faithfully flat. -/
private theorem affineEtaleQcohCoverSectionsFaithfullyFlat (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) (hU : IsAffineEtaleObject U)
    (V : Over U) (hV : IsAffineEtaleObject V.left)
    (hcov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
      ((etaleTopology X).over U) (Over.mk (𝟙 U))) :
    ((structureSheafCommRing X).obj.map
      (Over.mkIdTerminal.{u + 1, u + 1}.from V).left.op).hom.FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨?_, ?_⟩
  · exact affineEtaleQcohStructureSheafFlat X hU hV
      (Over.mkIdTerminal.{u + 1, u + 1}.from V).left
  · exact affineSlice_coverSections_commRing_comap_surjective X U hU V hcov
/-- Slice version: the restriction map of the slice structure sheaf along a singleton affine
étale cover of an affine object is faithfully flat. -/
private theorem affineEtaleQcohCoverSectionsFaithfullyFlatSlice (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) (hU : IsAffineEtaleObject U)
    (V : Over U) (hVaff : IsAffineEtaleObject V.left)
    (hcov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
      ((etaleTopology X).over U) (Over.mk (𝟙 U))) :
    let T : Over U := Over.mk (𝟙 U)
    let O := (structureSheaf X).over U
    letI := assocSec_sectionsCommutative X T
    letI := assocSec_sectionsCommutative X V
    (O.obj.map (Over.mkIdTerminal.from V).op).hom.FaithfullyFlat := by
  intro T O
  letI := assocSec_sectionsCommutative X T
  letI := assocSec_sectionsCommutative X V
  let g := (Over.mkIdTerminal.{u + 1, u + 1}.from V).left
  have hCR : ((structureSheafCommRing X).obj.map g.op).hom.FaithfullyFlat :=
    affineEtaleQcohCoverSectionsFaithfullyFlat X U hU V hVaff hcov
  let i := (sheafToPresheaf _ _).mapIso (structureSheafComparison_gen X)
  let eT : (O.obj.obj (op T)) ≃+* ((structureSheafCommRing X).obj.obj (op U)) :=
    (i.app (op U)).symm.ringCatIsoToRingEquiv
  let eV : ((structureSheafCommRing X).obj.obj (op V.left)) ≃+* (O.obj.obj (op V)) :=
    (i.app (op V.left)).ringCatIsoToRingEquiv
  have hn : ((sheafToPresheaf _ _).obj (structureSheaf X)).map g.op =
      i.inv.app (op U) ≫ ((sheafToPresheaf _ _).obj ((sheafCompose _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
          (structureSheafCommRing X))).map g.op ≫ i.hom.app (op V.left) := by
    rw [i.hom.naturality, Iso.inv_hom_id_app_assoc]
  have h : (O.obj.map (Over.mkIdTerminal.from V).op).hom =
      eV.toRingHom.comp
        (((structureSheafCommRing X).obj.map g.op).hom.comp eT.toRingHom) := by
    ext a
    change (((sheafToPresheaf _ _).obj (structureSheaf X)).map g.op).hom a = _
    rw [hn]
    rfl
  rw [h]
  have h2 := @RingHom.FaithfullyFlat.respectsIso.2 (O.obj.obj (op T))
    ((structureSheafCommRing X).obj.obj (op U))
    ((structureSheafCommRing X).obj.obj (op V.left)) _ _ _ _ eT hCR
  exact @RingHom.FaithfullyFlat.respectsIso.1 (O.obj.obj (op T))
    ((structureSheafCommRing X).obj.obj (op V.left)) (O.obj.obj (op V))
    _ _ _ _ eV h2

/-- For any pseudofunctor `X` on schemes, the restriction of a sheaf presented over an affine
object along a morphism between affine objects has a presentation. -/
private theorem affineEtaleQcohNonemptyPresentationOverOfHom {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{v}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (M : SheafOfModules.{v} R) {Z Y : C} (g : Z ⟶ Y) (P : (M.over Y).Presentation) :
    Nonempty (M.over Z).Presentation :=
  affineEtalePresentationOverOfHom M g P

/-- The base change isomorphism of sections in a cartesian square of affine charts. -/
private theorem affineEtaleQcohPresentedSectionsCartesianBaseChange (X : SchPseudofunctor.{u})
    {U : AlgebraicSpaceEtaleObject X} {T V Y Z : Over U}
    (p : V ⟶ T) (f : Y ⟶ T) (a : Z ⟶ Y) (b : Z ⟶ V)
    (hT : IsAffineEtaleObject T.left) (hV : IsAffineEtaleObject V.left)
    (hY : IsAffineEtaleObject Y.left) (hZ : IsAffineEtaleObject Z.left)
    (w : a ≫ f = b ≫ p)
    (hpb : IsPullback (EtaleSiteHom.φ a.left).hom (EtaleSiteHom.φ b.left).hom
      (EtaleSiteHom.φ f.left).hom (EtaleSiteHom.φ p.left).hom)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hF : Nonempty (F.over Y).Presentation) :
    let O := (structureSheaf X).over U
    let A := O.obj.obj (op T)
    let B := O.obj.obj (op V)
    letI : IsMulCommutative A := assocSec_sectionsCommutative X T
    letI : IsMulCommutative B := assocSec_sectionsCommutative X V
    letI : Algebra A B := (O.obj.map p.op).hom.toAlgebra
    letI : Module A (F.val.obj (op Y)) := Module.compHom _ (O.obj.map f.op).hom
    letI : Module B (F.val.obj (op Z)) := Module.compHom _ (O.obj.map b.op).hom
    ∃ σ : B ⊗[A] (F.val.obj (op Y)) ≃ₗ[B] F.val.obj (op Z),
      ∀ x, σ ((1 : B) ⊗ₜ[A] x) = F.val.map a.op x := by
  intro O A B
  letI := assocSec_sectionsCommutative X T
  letI := assocSec_sectionsCommutative X V
  letI := assocSec_sectionsCommutative X Y
  letI := assocSec_sectionsCommutative X Z
  letI : Algebra A B := (O.obj.map p.op).hom.toAlgebra
  letI : Module A (F.val.obj (op Y)) := Module.compHom _ (O.obj.map f.op).hom
  letI : Module B (F.val.obj (op Z)) := Module.compHom _ (O.obj.map b.op).hom
  letI : Algebra A (O.obj.obj (op Y)) := (O.obj.map f.op).hom.toAlgebra
  letI : Algebra (O.obj.obj (op Y)) (O.obj.obj (op Z)) := (O.obj.map a.op).hom.toAlgebra
  letI : Algebra B (O.obj.obj (op Z)) := (O.obj.map b.op).hom.toAlgebra
  letI : Algebra A (O.obj.obj (op Z)) := (O.obj.map (a ≫ f).op).hom.toAlgebra
  haveI h1 : IsScalarTower A (O.obj.obj (op Y)) (O.obj.obj (op Z)) :=
    IsScalarTower.of_algebraMap_eq' (by
      change (O.obj.map (a ≫ f).op).hom = (O.obj.map a.op).hom.comp (O.obj.map f.op).hom
      rw [op_comp, Functor.map_comp]
      rfl)
  haveI h2 : IsScalarTower A B (O.obj.obj (op Z)) :=
    IsScalarTower.of_algebraMap_eq' (by
      change (O.obj.map (a ≫ f).op).hom = (O.obj.map b.op).hom.comp (O.obj.map p.op).hom
      rw [w, op_comp, Functor.map_comp]
      rfl)
  have h3 := @affineSlice_cartesianSections_isPushout X U T V Y Z p f a b hT hV hY hZ w hpb
    _ _ _ _ h1 h2
  letI : Module (O.obj.obj (op Y)) (F.val.obj (op Z)) := Module.compHom _ (O.obj.map a.op).hom
  haveI hT3 : IsScalarTower (O.obj.obj (op Y)) (O.obj.obj (op Z)) (F.val.obj (op Z)) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  haveI h4 : IsScalarTower A (O.obj.obj (op Y)) (F.val.obj (op Y)) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  haveI h6 : IsScalarTower B (O.obj.obj (op Z)) (F.val.obj (op Z)) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  have hQ := @affineSlice_presentedSections_isBaseChange X U Y Z a hY hZ F hF _ _ hT3
  exact pushout_isBaseChange_cancel A B (O.obj.obj (op Y)) (O.obj.obj (op Z)) h1 h2 h3 h4 hT3 h6
    _ hQ

/-- On the slice of `X_et` over an affine object `U`, the sections of a presented sheaf over an
affine object `Y` on an affine object `Z` are a base change. -/
private theorem affineEtaleQcohPresentedSectionsIsBaseChange (X : SchPseudofunctor.{u})
    {U : AlgebraicSpaceEtaleObject X} {Y Z : Over U} (a : Z ⟶ Y)
    (hY : IsAffineEtaleObject Y.left) (hZ : IsAffineEtaleObject Z.left)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hF : Nonempty (F.over Y).Presentation)
    [IsMulCommutative (((structureSheaf X).over U).obj.obj (op Y))]
    [IsMulCommutative (((structureSheaf X).over U).obj.obj (op Z))] :
    let O := (structureSheaf X).over U
    letI : Algebra (O.obj.obj (op Y)) (O.obj.obj (op Z)) := (O.obj.map a.op).hom.toAlgebra
    letI : Module (O.obj.obj (op Y)) (F.val.obj (op Z)) := Module.compHom _ (O.obj.map a.op).hom
    ∀ [IsScalarTower (O.obj.obj (op Y)) (O.obj.obj (op Z)) (F.val.obj (op Z))],
      IsBaseChange (M := F.val.obj (op Y)) (N := F.val.obj (op Z)) (O.obj.obj (op Z))
        (show F.val.obj (op Y) →ₗ[O.obj.obj (op Y)] F.val.obj (op Z) from
          (F.val.map a.op).hom) := by
  intro O instTower
  exact affineSlice_presentedSections_isBaseChange X a hY hZ F hF

/-- On the slice of `X_et` over an affine object `U`, let `V` be a single affine object covering
the terminal object `T` and let `F` be a sheaf of `O_U`-modules whose restriction to `V` admits a
global presentation. Then `F(V)` is the base change of `F(T)` along `O_U(T) → O_U(V)`. -/
private theorem affineEtaleQcohSectionsBaseChange (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) (hU : IsAffineEtaleObject U)
    (V : Over U) (hVaff : IsAffineEtaleObject V.left)
    (hVcov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
      ((etaleTopology X).over U) (Over.mk (𝟙 U)))
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hFV : Nonempty (F.over V).Presentation)
    (P : ModuleCat.{u + 1} (((structureSheaf X).over U).obj.obj (op V))) :
    Function.Bijective (fun g : F.val.obj (op V) ⟶ P =>
      F.val.map (Over.mkIdTerminal.{u + 1, u + 1}.from V).op ≫
        (ModuleCat.restrictScalars
          (((structureSheaf X).over U).obj.map
            (Over.mkIdTerminal.{u + 1, u + 1}.from V).op).hom).map g) := by
  haveI : HasSheafify ((etaleTopology X).over U) AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : ((etaleTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : ∀ W : Over U, HasSheafify (((etaleTopology X).over U).over W) AddCommGrpCat.{u + 1} :=
    fun W => Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : ∀ W : Over U, (((etaleTopology X).over U).over W).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    fun W => Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  let T : Over U := Over.mk (𝟙 U)
  let p : V ⟶ T := Over.mkIdTerminal.from V
  let O := (structureSheaf X).over U
  let A := O.obj.obj (op T)
  let B := O.obj.obj (op V)
  letI := assocSec_sectionsCommutative X T
  letI := assocSec_sectionsCommutative X V
  letI : Algebra A B := (O.obj.map p.op).hom.toAlgebra
  letI : Module A (F.val.obj (op V)) := Module.compHom _ (algebraMap A B)
  letI : Module B P := P.isModule
  letI : Module A P := Module.compHom _ (algebraMap A B)
  letI : IsScalarTower A B (F.val.obj (op V)) := IsScalarTower.of_compHom A B _
  letI : IsScalarTower A B P := IsScalarTower.of_compHom A B P
  let ρ : F.val.obj (op T) →ₗ[A] F.val.obj (op V) := (F.val.map p.op).hom
  haveI : Module.Flat A B :=
    (affineEtaleQcohCoverSectionsFaithfullyFlatSlice X U hU V hVaff hVcov).flat
  obtain ⟨W, Z, a, b, c, d, e, hW, hZ, hab, liftW, _huniqW, hcd, liftZ, he₁, he₂, hpb₁, hpb₂⟩ :=
    affineSlice_exists_affineCechOverlaps X p hU hVaff
  have hcovB : Sieve.generate (Presieve.singleton b) ∈ ((etaleTopology X).over U) V := by
    obtain ⟨s, _, hs⟩ := liftW (𝟙 V) (𝟙 V) rfl
    rw [Sieve.id_mem_iff_eq_top.mp (show (Sieve.generate (Presieve.singleton b)) (𝟙 V) from
      ⟨W, s, b, Presieve.singleton_self _, hs⟩)]
    exact GrothendieckTopology.top_mem _ _
  let G := F.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}
  have hG : Presieve.IsSheaf ((etaleTopology X).over U) G :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ F.val.presheaf
        (forget AddCommGrpCat.{u + 1})).mp F.isSheaf)
  have eq₁ := singletonCover_sections_equalizer G p a b hab (fun _ _ h => liftW _ _ h)
    (hG.isSheafFor _ hVcov)
  have eq₂ := singletonCover_sections_equalizer G b c d hcd (fun _ _ h => liftZ _ _ h)
    (hG.isSheafFor _ hcovB)
  have ring_comp {L Y K : Over U} (f : K ⟶ Y) (g : Y ⟶ L) :
      (O.obj.map f.op).hom.comp (O.obj.map g.op).hom = (O.obj.map (f ≫ g).op).hom := by
    rw [op_comp, O.obj.map_comp, RingCat.hom_comp]
  have res_comp {L Y K : Over U} (f : K ⟶ Y) (g : Y ⟶ L) (x : F.val.obj (op L)) :
      F.val.presheaf.map (f ≫ g).op x = F.val.presheaf.map f.op (F.val.presheaf.map g.op x) := by
    rw [op_comp, F.val.presheaf.map_comp]
    rfl
  let restrictAlong {S : Type (u + 1)} [Ring S] {Y K : Over U}
      (s : S →+* O.obj.obj (op Y)) (t : S →+* O.obj.obj (op K)) (f : K ⟶ Y)
      (hf : (O.obj.map f.op).hom.comp s = t) :
      letI : Module S (F.val.obj (op Y)) := Module.compHom _ s
      letI : Module S (F.val.obj (op K)) := Module.compHom _ t
      F.val.obj (op Y) →ₗ[S] F.val.obj (op K) := by
    letI : Module S (F.val.obj (op Y)) := Module.compHom _ s
    letI : Module S (F.val.obj (op K)) := Module.compHom _ t
    exact
      { toFun := fun x => F.val.map f.op x
        map_add' := fun x y => (F.val.map f.op).hom.map_add x y
        map_smul' := fun r x => (F.val.map_smul f.op (s r) x).trans (by rw [← hf]; rfl) }
  let B_W := (O.obj.map b.op).hom
  let B_Z := (O.obj.map (c ≫ b).op).hom
  let A_W := B_W.comp (algebraMap A B)
  let A_Z := B_Z.comp (algebraMap A B)
  letI : Module B (F.val.obj (op W)) := Module.compHom _ B_W
  letI : Module B (F.val.obj (op Z)) := Module.compHom _ B_Z
  letI : Module A (F.val.obj (op W)) := Module.compHom _ A_W
  letI : Module A (F.val.obj (op Z)) := Module.compHom _ A_Z
  letI : IsScalarTower A B (F.val.obj (op W)) := IsScalarTower.of_compHom A B _
  letI : IsScalarTower A B (F.val.obj (op Z)) := IsScalarTower.of_compHom A B _
  let aF : F.val.obj (op V) →ₗ[A] F.val.obj (op W) :=
    restrictAlong (algebraMap A B) A_W a (by
      change (O.obj.map a.op).hom.comp (O.obj.map p.op).hom =
        (O.obj.map b.op).hom.comp (O.obj.map p.op).hom
      rw [ring_comp, ring_comp, hab])
  let bF : F.val.obj (op V) →ₗ[B] F.val.obj (op W) := (F.val.map b.op).hom
  let cF : F.val.obj (op W) →ₗ[B] F.val.obj (op Z) :=
    restrictAlong B_W B_Z c (ring_comp c b)
  let dF : F.val.obj (op W) →ₗ[B] F.val.obj (op Z) :=
    restrictAlong B_W B_Z d (by rw [ring_comp]; exact congrArg (fun f => (O.obj.map f.op).hom) hcd.symm)
  let eF : F.val.obj (op W) →ₗ[A] F.val.obj (op Z) :=
    restrictAlong A_W A_Z e (by
      change (O.obj.map e.op).hom.comp ((O.obj.map b.op).hom.comp (O.obj.map p.op).hom) =
        (O.obj.map (c ≫ b).op).hom.comp (O.obj.map p.op).hom
      rw [ring_comp, ring_comp, ring_comp]
      exact congrArg (fun f : Z ⟶ T => (O.obj.map f.op).hom) (Over.mkIdTerminal.hom_ext _ _))
  have ha : IsBaseChange B aF := by
    obtain ⟨σ, hσ⟩ := affineEtaleQcohPresentedSectionsCartesianBaseChange X
      p p a b hU hVaff hVaff hW hab hpb₁ F hFV
    exact IsBaseChange.of_equiv σ (fun x => hσ x)
  have he : IsBaseChange B eF := by
    have hex := affineEtaleQcohPresentedSectionsCartesianBaseChange X
      p (a ≫ p) e (c ≫ b) hU hVaff hW hZ (Over.mkIdTerminal.hom_ext _ _) hpb₂ F
      (affineEtaleQcohNonemptyPresentationOverOfHom F a hFV.some)
    have hσ' : (O.obj.map (a ≫ p).op).hom = A_W := by
      change (O.obj.map (a ≫ p).op).hom = (O.obj.map b.op).hom.comp (O.obj.map p.op).hom
      rw [ring_comp, hab]
    dsimp only at hex
    rw [hσ'] at hex
    obtain ⟨σ, hσ⟩ := hex
    exact IsBaseChange.of_equiv σ (fun x => hσ x)
  have exact₁ : Function.Exact ρ (aF - bF.restrictScalars A) := by
    intro x
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact eq₁.2 x
  have exact₂ : Function.Exact bF (cF - dF) := by
    intro x
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact eq₂.2 x
  have hcomm₁ : aF.comp ρ = (bF.restrictScalars A).comp ρ := by
    apply LinearMap.ext
    intro x
    change F.val.presheaf.map a.op (F.val.presheaf.map p.op x) =
      F.val.presheaf.map b.op (F.val.presheaf.map p.op x)
    rw [← res_comp a p, ← res_comp b p, hab]
  have hcomm₂ : eF.comp (aF - bF.restrictScalars A) =
      ((cF - dF).restrictScalars A).comp aF := by
    apply LinearMap.ext
    intro x
    change eF (aF x - bF x) = cF (aF x) - dF (aF x)
    rw [map_sub]
    change F.val.presheaf.map e.op (F.val.presheaf.map a.op x) -
      F.val.presheaf.map e.op (F.val.presheaf.map b.op x) =
      F.val.presheaf.map c.op (F.val.presheaf.map a.op x) -
      F.val.presheaf.map d.op (F.val.presheaf.map a.op x)
    rw [← res_comp e a, ← res_comp e b, ← res_comp c a, ← res_comp d a, he₁, he₂]
  have hBaseChange : IsBaseChange B ρ :=
    IsBaseChange.of_left_exact B ρ aF eF hcomm₁ hcomm₂ ha he exact₁ eq₁.1 exact₂ eq₂.1
  constructor
  · intro g₁ g₂ h
    apply ModuleCat.hom_ext
    apply hBaseChange.algHom_ext (Q := P)
    intro x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  · intro g
    let g₀ : F.val.obj (op T) →ₗ[A] P := g.hom
    let lift : F.val.obj (op V) →ₗ[B] P := hBaseChange.lift g₀
    have hlift (x : F.val.obj (op T)) : lift (ρ x) = g₀ x :=
      hBaseChange.lift_eq g₀ x
    refine ⟨ModuleCat.ofHom lift, ?_⟩
    apply ModuleCat.hom_ext
    exact LinearMap.ext hlift

/-- On the slice of `X_et` over an object `U`, for an object `V` of the slice whose underlying
object of `X_et` is affine, the unit of the adjunction between the associated sheaf of modules
functor and evaluation at the terminal object of the slice over `V` is an isomorphism. -/
private theorem affineEtaleQcohAssociatedSheafUnitIsIsoOver (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (V : Over U) (hVaff : IsAffineEtaleObject V.left) :
    IsIso (associatedSheafAdjunction (((structureSheaf X).over U).over V)
      Over.mkIdTerminal.{u + 1, u + 1}).unit := by
  obtain ⟨A, hA, ⟨e⟩⟩ := hVaff
  let O := structureSheaf X
  let e' : SheafOfModules.{u + 1} (O.over V.left) ≌ SheafOfModules.{u + 1} ((O.over U).over V) :=
    SheafOfModules.pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv V)
      (S := (O.over U).over V) (R := O.over V.left) (𝟙 _) (𝟙 _)
      (by ext : 2; exact O.obj.map_id _) (by ext : 2; exact O.obj.map_id _)
  let a0 := associatedSheafAdjunction (O.over V.left) Over.mkIdTerminal
  let a1 := associatedSheafAdjunction ((O.over U).over V) Over.mkIdTerminal
  haveI : IsIso a0.unit := affineEtaleAssociatedSheafUnitIsIso X V.left A hA e
  let i : e'.functor ⋙ SheafOfModules.evaluation ((O.over U).over V) (op (Over.mk (𝟙 V))) ≅
      SheafOfModules.evaluation (O.over V.left) (op (Over.mk (𝟙 V.left))) := Iso.refl _
  let a2 := (a1.comp e'.symm.toAdjunction).ofNatIsoRight i
  let l := a2.leftAdjointUniq a0
  have f0 : (associatedSheafFunctor (O.over V.left) Over.mkIdTerminal).FullyFaithful :=
    a0.fullyFaithfulLOfIsIsoUnit
  have f2 : (associatedSheafFunctor ((O.over U).over V) Over.mkIdTerminal ⋙
      e'.inverse).FullyFaithful := f0.ofIso l.symm
  haveI : (associatedSheafFunctor ((O.over U).over V) Over.mkIdTerminal ⋙ e'.inverse).Full :=
    f2.full
  haveI : (associatedSheafFunctor ((O.over U).over V) Over.mkIdTerminal ⋙ e'.inverse).Faithful :=
    f2.faithful
  haveI : e'.inverse.Faithful := inferInstance
  haveI : (associatedSheafFunctor ((O.over U).over V) Over.mkIdTerminal).Full :=
    Functor.Full.of_comp_faithful _ e'.inverse
  haveI : (associatedSheafFunctor ((O.over U).over V) Over.mkIdTerminal).Faithful :=
    Functor.Faithful.of_comp _ e'.inverse
  exact a1.unit_isIso_of_L_fully_faithful

/-- Descent step: on the slice over an affine étale object `U`, if `V` is a single affine
object covering the terminal object and `F.over V` admits a global presentation, then there
is an `O_U(U)`-module `M` and an isomorphism between the restriction to `V` of the sheaf
associated to `M` and `F.over V` whose components over any `W` are independent of the morphism
`W ⟶ V`. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_descent_from_single_affine_cover"]
theorem affineEtaleDescentFromSingleAffineCover (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (V : Over U) (hVaff : IsAffineEtaleObject V.left)
    (hVcov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
      ((etaleTopology X).over U) (Over.mk (𝟙 U)))
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hFV : Nonempty (F.over V).Presentation) :
    ∃ (M : ModuleCat.{u + 1} (((structureSheaf X).over U).obj.obj (op (Over.mk (𝟙 U)))))
      (φ : ((associatedSheafFunctor ((structureSheaf X).over U)
        Over.mkIdTerminal).obj M).over V ≅ F.over V),
      ∀ (W : Over U) (w₁ w₂ : W ⟶ V),
        φ.hom.val.app (op (Over.mk w₁)) = φ.hom.val.app (op (Over.mk w₂)) := by
  have hunit : IsIso (associatedSheafAdjunction (((structureSheaf X).over U).over V)
      Over.mkIdTerminal.{u + 1, u + 1}).unit :=
    affineEtaleQcohAssociatedSheafUnitIsIsoOver X U V hVaff
  have hc := affineEtaleQcohSectionsBaseChange X U ⟨A, hA, ⟨e⟩⟩ V hVaff hVcov F hFV
  have hcounit := isIso_counit_over_of_baseChange ((structureSheaf X).over U)
    Over.mkIdTerminal.{u + 1, u + 1} V F hFV hc
  exact ⟨_, asIso (((associatedSheafAdjunction ((structureSheaf X).over U)
    Over.mkIdTerminal).counit.app F).over V), fun W w₁ w₂ => rfl⟩

end HodgeAtoms.Stack
