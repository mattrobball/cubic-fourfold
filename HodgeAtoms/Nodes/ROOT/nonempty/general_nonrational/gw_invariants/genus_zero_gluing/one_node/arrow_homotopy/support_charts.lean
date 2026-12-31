module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RecoveringMorphisms.Existence.PreimageOpen

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X Y : StackInGroupoids.{u}}

local notation "Ch[" A "," v "," hv "]" =>
  (AlgebraicSpaceEtaleObject.mk (AlgSpace.ofScheme.obj A) v hv)

/-- The chart given by an étale map from an affine scheme is affine. -/
theorem isAffineEtaleObject_schemeChart {A : Scheme.{u}} [IsAffine A] (v : StackInGroupoids.Hom (schemeStack A) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) :
    IsAffineEtaleObject (X := X.toSchPseudofunctor) Ch[A, v, hv] :=
  (isAffineEtaleObject_iff _).2 ⟨A, inferInstance, ⟨Iso.refl _⟩⟩

/-- Reassociation of a comparison with a triple composite. -/
theorem nonempty_iso_reassoc {F G H I : SchPseudofunctor.{u}} (a : F ⟶ G) (b : G ⟶ H) (c : H ⟶ I) (x : F ⟶ I)
    (e : x ≅ a ≫ (b ≫ c)) : Nonempty (x ≅ (a ≫ b) ≫ c) :=
  ⟨e ≪≫ (Bicategory.associator a b c).symm⟩

/-- Let `f : Y ⟶ X` be a map of stacks, `c : h_T ⟶ Y` and `v : h_A ⟶ X` étale, and `u` a point of `T` whose image in
`|X|` comes from `A`. Then an affine scheme étale over `T` at `u` maps to `A` over `f`. -/
theorem exists_chart_pair (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {T A : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) Y)
    (hc : IsRepresentableWith (HoldsViaSome @Etale) c) (v : StackInGroupoids.Hom (schemeStack A) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (u : T) (a : A)
    (h : StackPoints.ofScheme v a = stackPointsMap f (StackPoints.ofScheme c u)) :
    ∃ (O : Scheme.{u}) (_ : IsAffine O) (p : O ⟶ T) (_ : Etale p) (k : O ⟶ A) (o : O)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap p).vcomp c))
      (s : (sectionPairPresheaf f Ch[A, v, hv] hX hY).obj (op Ch[O, (schemeStackMap p).vcomp c, hw])),
      p o = u ∧ s.1 = AlgSpace.ofScheme.map k ∧
        StackPoints.ofScheme v (k o) = stackPointsMap f (StackPoints.ofScheme c u) := by
  rw [stackPointsMap_ofScheme_comp] at h ⊢
  obtain ⟨O, hO, p, k, o, hp, ho, ⟨e⟩⟩ := exists_affine_etale_chart_lift v hv (c.vcomp f) a u h
  obtain ⟨e'⟩ := nonempty_iso_reassoc _ _ _ _ e
  refine ⟨O, hO, p, hp, k, o, compositionRepresentableEtale _ _ (schemeStackMap_representableEtale p) hc,
    ⟨AlgSpace.ofScheme.map k, e'⟩, ho, rfl, ?_⟩
  rw [← ofScheme_schemeStackMap_vcomp, ofScheme_eq_of_iso e, ofScheme_schemeStackMap_vcomp, ho]

/-- Let `c` be a function on an affine chart `A` which kills the sections of a quasi-coherent module. Every point of `A`
where `c` does not vanish lies on an affine chart over which the module has no sections. -/
theorem exists_empty_chart_of_annihilated (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) {A : Scheme.{u}} [IsAffine A] (v : StackInGroupoids.Hom (schemeStack A) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (c : globalFunctions (yoneda.obj A))
    (h : ∀ m : M.val.obj (op Ch[A, v, hv]), chartRingSection X Ch[A, v, hv] c • m = 0) (a : A)
    (ha : a ∈ A.basicOpen (representedGlobalSectionsEvaluation A c)) :
    ∃ (A' : Scheme.{u}) (_ : IsAffine A') (v' : StackInGroupoids.Hom (schemeStack A') X)
      (hv' : IsRepresentableWith (HoldsViaSome @Etale) v') (a' : A'),
      StackPoints.ofScheme v' a' = StackPoints.ofScheme v a ∧ Subsingleton (M.val.obj (op Ch[A', v', hv'])) := by
  let U := A.basicOpen (representedGlobalSectionsEvaluation A c)
  have hU : IsAffine U := (isAffineOpen_top A).basicOpen _
  have hv' : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap U.ι).vcomp v) :=
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale U.ι) hv
  let j : (Ch[U.toScheme, (schemeStackMap U.ι).vcomp v, hv'] : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶
      Ch[A, v, hv] := (⟨AlgSpace.ofScheme.map U.ι, Iso.refl _⟩ : EtaleSiteHom _ _)
  refine ⟨U, hU, (schemeStackMap U.ι).vcomp v, hv', ⟨a, ha⟩, ofScheme_schemeStackMap_vcomp v U.ι ⟨a, ha⟩, ?_⟩
  refine subsingleton_sections_of_isUnit hX M hM (isAffineEtaleObject_schemeChart v hv)
    (isAffineEtaleObject_schemeChart _ hv') j c ?_ h
  have hu : IsUnit (representedGlobalSectionsEvaluation U (globalFunctionsMap (yoneda.map U.ι) c)) := by
    rw [← representedGlobalSectionsEvaluation_map]
    refine (Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top _).2 ?_
    refine (Scheme.preimage_basicOpen_top U.ι _).symm.trans ?_
    exact U.ι_preimage_self
  exact (MulEquiv.isUnit_map (representedGlobalSectionsEvaluation U.toScheme)).1 hu

/-- For a quasi-coherent module of finite type, every point of a Deligne–Mumford stack lies on an affine chart over
which the sections form a finite module. -/
theorem exists_finite_chart_point (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) (hf : M.IsFiniteType) (z : StackPoints X) :
    ∃ (A : Scheme.{u}) (_ : IsAffine A) (v : StackInGroupoids.Hom (schemeStack A) X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A), StackPoints.ofScheme v a = z ∧
      Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op Ch[A, v, hv]))
        (M.val.obj (op Ch[A, v, hv])) := by
  obtain ⟨B, hB, b, hb, y, hy⟩ := exists_affine_etale_chart_point hX z
  obtain ⟨W, g, ⟨W', g₁, g₂, ⟨hW', hfin⟩, rfl⟩, t, ht⟩ := exists_point_lift_of_mem_etaleTopology X.toSchPseudofunctor
    (coversByProperty_affineSections_finite hX hM hf Ch[B, b, hb]) (schemePoint B y)
  obtain ⟨A, hA, ⟨e⟩⟩ := (isAffineEtaleObject_iff W').1 hW'
  let v : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap e.inv.hom ≫ (W'.v : (ofAlgSpace W'.V).toSchPseudofunctor ⟶ _)
  have hv : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff e.inv).1 (iso_isEtaleSpaceHom e.symm)) W'.isEtale
  let j : (Ch[A, v, hv] : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶ W' :=
    (⟨e.inv, Iso.refl _⟩ : EtaleSiteHom _ _)
  let g' := j ≫ g₂
  let r : A ⟶ B := yoneda.preimage (EtaleSiteHom.φ g').hom
  have hr : yoneda.map r = (EtaleSiteHom.φ g').hom := yoneda.map_preimage _
  obtain ⟨a, ha⟩ := exists_schemePoint_eq A
    (Points.map e.hom.hom (Points.map (EtaleSiteHom.φ g₁).hom t))
  refine ⟨A, hA, v, hv, a, ?_, affineSections_finite_of_hom hX M hM hW' (isAffineEtaleObject_schemeChart v hv) j hfin⟩
  have hra : r a = y := by
    apply schemePoint_injective B
    rw [← schemePoint_map, ha, hr, ← ht]
    have h1 : e.hom.hom ≫ (EtaleSiteHom.φ g').hom = (EtaleSiteHom.φ g₂).hom := by
      change (e.hom ≫ e.inv ≫ EtaleSiteHom.φ g₂).hom = _
      rw [Iso.hom_inv_id_assoc]
    rw [← points_map_comp, ← points_map_comp, h1]
    rfl
  have hiso : v ≅ schemeStackMap r ≫ (b : (schemeStack B).toSchPseudofunctor ⟶ X.toSchPseudofunctor) := by
    refine (EtaleSiteHom.iso g') ≪≫ eqToIso ?_
    rw [← hr]
    rfl
  rw [ofScheme_eq_of_iso hiso]
  exact (ofScheme_schemeStackMap_vcomp b r a).trans (by rw [hra, hy])

end HodgeAtoms.Stack
