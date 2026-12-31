module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_pull
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_underlying_chart_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

private theorem chart_eq_ofPresheafHom {B : AlgSpace.{u}}
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor) :
    W.v = ofPresheafHom (sliceMap W).hom := by
  apply strongTrans_ofPresheaf_ext
  rintro ⟨T⟩ ⟨⟨x⟩⟩
  exact (homOfStrongTrans_app W.v T x).symm

private theorem chartHom_isEtale {B : AlgSpace.{u}}
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor) :
    IsEtaleSpaceHom (sliceMap W) := by
  rw [isEtaleSpaceHom_iff]
  have h := W.isEtale
  rw [chart_eq_ofPresheafHom W] at h
  exact h

/-- A map of spaces between charts lying over a map of bases gives a section pair. -/
theorem exists_spacePair {A B : AlgSpace.{u}} (f : A ⟶ B)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor) (l : U.V ⟶ W.V)
    (h : l.hom ≫ homOfStrongTrans W.v = homOfStrongTrans U.v ≫ f.hom) :
    ∃ q : SpacePair f W U, q.1 = l := by
  refine ⟨⟨l, eqToIso ?_⟩, rfl⟩
  apply strongTrans_ofPresheaf_ext
  rintro ⟨T⟩ ⟨⟨x⟩⟩
  exact congrArg (fun k => k.app T x) h

/-- The map of spaces of a section pair lies over the map of bases. -/
theorem spacePair_comm {A B : AlgSpace.{u}} (f : A ⟶ B)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor} (q : SpacePair f W U) :
    q.1.hom ≫ homOfStrongTrans W.v = homOfStrongTrans U.v ≫ f.hom := by
  ext T x
  exact Discrete.eq_of_hom ((q.2.hom.as.app (.mk T)).toNatTrans.app ⟨⟨x⟩⟩)

/-- A section pair along a composite of two maps of spaces factors through a chart of the middle
space. -/
theorem exists_spacePair_factor {A B C : AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q : SpacePair (f ≫ g) W U) :
    ∃ (V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
      (q₁ : SpacePair f V U) (q₂ : SpacePair g W V), q₁.1 ≫ q₂.1 = q.1 := by
  let P : AlgSpace.{u} := ⟨Limits.pullback g.hom (sliceMap W).hom,
    isAlgebraicSpace_pullback _ _ B.property W.V.property C.property⟩
  let p₁ : P ⟶ B := ObjectProperty.homMk (Limits.pullback.fst g.hom (sliceMap W).hom)
  let p₂ : P ⟶ W.V := ObjectProperty.homMk (Limits.pullback.snd g.hom (sliceMap W).hom)
  have hp : IsEtaleSpaceHom p₁ := isEtaleSpaceHom_of_isPullback_fst p₁ p₂ g (sliceMap W)
    (IsPullback.of_hasPullback g.hom (sliceMap W).hom) (chartHom_isEtale W)
  let V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor :=
    ⟨P, ofPresheafHom p₁.hom, (isEtaleSpaceHom_iff p₁).1 hp⟩
  have hV : (sliceMap V).hom = p₁.hom := by
    ext T x
    rfl
  let l : U.V ⟶ P := ObjectProperty.homMk
    (Limits.pullback.lift ((sliceMap U).hom ≫ f.hom) q.1.hom
      ((Category.assoc _ _ _).trans (spacePair_comm (f ≫ g) q).symm))
  obtain ⟨q₁, h₁⟩ := exists_spacePair f V U l
    ((congrArg (l.hom ≫ ·) hV).trans (Limits.pullback.lift_fst _ _ _))
  obtain ⟨q₂, h₂⟩ := exists_spacePair g W V p₂
    (Limits.pullback.condition.symm.trans (congrArg (· ≫ g.hom) hV.symm))
  refine ⟨V, q₁, q₂, ?_⟩
  rw [h₁, h₂]
  apply ObjectProperty.hom_ext
  exact Limits.pullback.lift_snd _ _ _

end HodgeAtoms.Stack
