module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.scheme_chart_pairs
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

/-!
# Section pairs with values in a scheme

A morphism from a stack to a scheme has exactly one section pair with values in the scheme itself.
Morphisms of schemes with isomorphic morphisms of stacks are equal.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
/-- A scheme as an étale chart of itself. -/
local notation "Whole" T:max =>
  ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object

/-- Morphisms of schemes are equal if the morphisms of stacks they define are isomorphic. -/
@[blueprint "scheme_map_eq_of_stack_map_iso"]
theorem eq_of_schemeStackMap_iso {A B : Scheme.{u}} {f g : A ⟶ B}
    (e : (show (schemeStack A).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor from
        schemeStackMap f) ≅
      (show (schemeStack A).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor from
        schemeStackMap g)) : f = g := by
  have h := e.hom.as.app ⟨op A⟩ |>.toNatTrans.app (ULift.up (Discrete.mk (𝟙 A)))
  rw [schemeStackMap_def, schemeStackMap_def] at h
  have h' : (𝟙 A ≫ f : A ⟶ B) = 𝟙 A ≫ g := Discrete.eq_of_hom h
  simpa using h'

/-- A morphism to a scheme has at most one section pair on an étale object with values in the
scheme itself. -/
@[blueprint "section_pair_whole_scheme_unique"]
theorem sectionPair_whole_eq {X : StackInGroupoids.{u}} {T' : Scheme.{u}}
    (q : X.toSchPseudofunctor ⟶ (schemeStack T').toSchPseudofunctor) (hX : IsDeligneMumford X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s t : (sectionPairPresheaf q (Whole T') (SchemeDM T') hX).obj (op W)) : s = t := by
  refine sectionPair_ext_of_scheme q hX _ W s t ?_
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Z
  ext x
  have hs := (s.2.hom.as.app ⟨Z⟩).toNatTrans.app (ULift.up (Discrete.mk x))
  have ht := (t.2.hom.as.app ⟨Z⟩).toNatTrans.app (ULift.up (Discrete.mk x))
  have h₁ := Discrete.eq_of_hom hs
  have h₂ := Discrete.eq_of_hom ht
  have h₃ : (s.1.hom.app Z x : Z.unop ⟶ T') ≫ 𝟙 T' = (t.1.hom.app Z x : Z.unop ⟶ T') ≫ 𝟙 T' :=
    h₁.trans h₂.symm
  exact (Category.comp_id _).symm.trans (h₃.trans (Category.comp_id _))

/-- If the restriction of a morphism `q` to a scheme `T'` along an étale chart `A` is the morphism of
schemes `k : A ⟶ T'`, there is a section pair on that chart over `k`. -/
@[blueprint "section_pair_whole_scheme_exists"]
theorem exists_sectionPair_whole {X : StackInGroupoids.{u}} {T' : Scheme.{u}}
    (q : X.toSchPseudofunctor ⟶ (schemeStack T').toSchPseudofunctor) (hX : IsDeligneMumford X)
    {A : Scheme.{u}} (v : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) (k : A ⟶ T')
    (e : (show (schemeStack A).toSchPseudofunctor ⟶ (schemeStack T').toSchPseudofunctor from
        schemeStackMap k) ≅ v ≫ q) :
    ∃ s : (sectionPairPresheaf q (Whole T') (SchemeDM T') hX).obj
        (op ⟨AlgSpace.ofScheme.obj A, v, hv⟩), s.1 = AlgSpace.ofScheme.map k := by
  have hcomp : (schemeStackMap k).vcomp (schemeStackMap (𝟙 T')) = schemeStackMap k := by
    rw [← schemeStackMap_comp_eq, Category.comp_id]
  exact ⟨⟨AlgSpace.ofScheme.map k, eqToIso hcomp ≪≫ e⟩, rfl⟩

/-- An endomorphism of a scheme is the identity if it is so on étale schemes covering it. -/
@[blueprint "scheme_endomorphism_eq_id_of_etale_cover"]
theorem eq_id_of_etale_local {T : Scheme.{u}} (m : T ⟶ T)
    (h : ∀ y : T, ∃ (Z : Scheme.{u}) (e : Z ⟶ T), Etale e ∧ y ∈ Set.range e ∧ e ≫ m = e) :
    m = 𝟙 T := by
  choose Z e he hy hm using h
  have hP : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  have h₁ : Etale (Sigma.desc e) := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) he
  have h₂ : Surjective (Sigma.desc e) := ⟨fun y => by
    obtain ⟨z, hz⟩ := hy y
    refine ⟨Sigma.ι Z y z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hz]⟩
  have h₃ : Epi (Sigma.desc e) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (Sigma.desc e)]
  apply Sigma.hom_ext
  intro y
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, hm, Category.comp_id]

end HodgeAtoms.Stack
