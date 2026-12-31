module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.slice_equivalence_lower_shriek_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.«def».stack_layer.representable_morphism_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LowerShriekReduction
import StacksFrontier.Homology.Injectives.KInjective.RightAdjointOfExact

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Postcomposition with a representable étale morphism is a faithful functor of small étale
sites. -/
private theorem etalePostcompFunctor_faithful
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    (etalePostcompFunctor g hg).Faithful := by
  refine ⟨fun {W₁ W₂} a b h => ?_⟩
  have hφ : a.φ = b.φ :=
    eq_of_heq (((etalePostcompFunctor_map_φ g hg a).symm.trans
      (heq_of_eq (congrArg EtaleSiteHom.φ h))).trans (etalePostcompFunctor_map_φ g hg b))
  refine EtaleSiteHom.ext_α hφ (fun T y => ?_)
  obtain ⟨x, rfl⟩ : ∃ x : ((etalePostcompFunctor g hg).obj W₁).V.obj.obj T,
      (eqToHom (etalePostcompFunctor_obj_underlying g hg W₁)).hom.app T x = y := by
    refine ⟨(eqToHom (etalePostcompFunctor_obj_underlying g hg W₁).symm).hom.app T y, ?_⟩
    have h1 : eqToHom (etalePostcompFunctor_obj_underlying g hg W₁).symm ≫
        eqToHom (etalePostcompFunctor_obj_underlying g hg W₁) = 𝟙 W₁.V := by
      rw [eqToHom_trans, eqToHom_refl]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) T) y
  have hα := ((etalePostcompFunctor_map_α_heq g hg a T x).symm.trans
    (by rw [h])).trans (etalePostcompFunctor_map_α_heq g hg b T x)
  haveI : (g.app ⟨T⟩).toFunctor.Faithful :=
    ⟨fun {_ _ μ μ'} hμ => faithful_of_representable (V := T.unop) hg μ μ' hμ⟩
  have key : ∀ {z₁ z₂ : W₂.V.obj.obj T} (_ : z₁ = z₂)
      (m₁ : (W₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk
          ((eqToHom (etalePostcompFunctor_obj_underlying g hg W₁)).hom.app T x))) ≅
        (W₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
      (m₂ : (W₁.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk
          ((eqToHom (etalePostcompFunctor_obj_underlying g hg W₁)).hom.app T x))) ≅
        (W₂.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
      HEq ((g.app ⟨T⟩).toFunctor.mapIso m₁) ((g.app ⟨T⟩).toFunctor.mapIso m₂) →
        HEq m₁.hom m₂.hom := by
    rintro z _ rfl m₁ m₂ hm
    exact heq_of_eq ((g.app ⟨T⟩).toFunctor.map_injective (congrArg Iso.hom (eq_of_heq hm)))
  exact key (by rw [hφ]) _ _ hα

/-- Module pullback along a representable étale morphism of Deligne--Mumford stacks preserves
finite limits and finite colimits, and K-injective complexes. -/
theorem etaleModulePullback_exact_and_kInjective
    {X Y : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (he : IsRepresentableWith (HoldsViaSome @Etale) h) :
    PreservesFiniteLimits (modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism h hX hY)) ∧
      PreservesFiniteColimits (modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism h hX hY)) ∧
      ∀ [(modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism h hX hY)).Additive]
        (I : CochainComplex (SheafOfModules.{u + 1} (O(X))) ℤ) [I.IsKInjective],
        CochainComplex.IsKInjective (((modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism h hX hY)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) := by
  let F := etalePostcompFunctor h he
  haveI : F.IsContinuous (etaleTopology Y.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) := etalePostcomp_isContinuous hX hY h he
  haveI : F.Faithful := etalePostcompFunctor_faithful h he
  have hOver : ∀ W, (Over.post F : Over W ⥤ Over (F.obj W)).IsEquivalence :=
    etalePostcompOver_isEquivalence hX h he
  haveI : F.IsCocontinuous (etaleTopology Y.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) := by
    refine ⟨fun {W S} hS => ?_⟩
    rw [etalePostcomp_mem_topology_iff hX hY h he]
    refine GrothendieckTopology.superset_covering _ ?_ hS
    intro Z k hk
    haveI := hOver W
    let A := (Over.post (X := W) F).objPreimage (Over.mk k)
    let d : (Over.post (X := W) F).obj A ≅ Over.mk k :=
      (Over.post (X := W) F).objObjPreimageIso (Over.mk k)
    have hw : d.inv.left ≫ F.map A.hom = k := Over.w d.inv
    refine ⟨A.left, A.hom, d.inv.left, ?_, hw.symm⟩
    change S (F.map A.hom)
    have hA : F.map A.hom = d.hom.left ≫ k := (Over.w d.hom).symm
    rw [hA]
    exact S.downward_closed hk _
  obtain ⟨e⟩ := etaleModulePullback_iso_pushforward hX hY h he
  let ringIso := etalePostcompRingCatIso hX hY h he
  let O := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let inv := Stacks.SheafOfModules.inverseImage.{u + 1} (etaleTopology Y.toSchPseudofunctor)
    (etaleTopology X.toSchPseudofunctor) F O
  let E := sheafRestrictEquiv.{u + 1} ringIso
  have e' : modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism h hX hY) ≅ inv ⋙ E.functor :=
    e ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
  have hadj := Stacks.SheafOfModules.lowerShriekAdjunction.{u + 1}
    (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor) F O
  haveI : inv.IsRightAdjoint := hadj.isRightAdjoint
  refine ⟨?_, ?_, ?_⟩
  · have : PreservesFiniteLimits (inv ⋙ E.functor) := inferInstance
    exact preservesFiniteLimits_of_natIso e'.symm
  · have : PreservesColimitsOfSize.{0, 0}
        (modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism h hX hY)) :=
      (modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism h hX hY)).leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits _
  · intro _ I _
    obtain ⟨R⟩ := nonempty_lowerShriekReduction_of_sliceEquivalences F hOver O.obj
    have hexact := Stacks.Sites.ReducedLowerShriek.lowerShriek_exact.{u + 1, u + 1}
      (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor) F O R
    rw [exactFunctor_iff] at hexact
    obtain ⟨_, _⟩ := hexact
    haveI : inv.Additive := by
      haveI : PreservesFiniteLimits inv := inferInstance
      exact Functor.additive_of_preserves_binary_products inv
    haveI := hadj.left_adjoint_additive
    haveI : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
    haveI : E.inverse.Additive := E.toAdjunction.right_adjoint_additive
    have h1 := Stacks.Injectives.isKInjective_mapHomologicalComplex_of_adjunction
      inv _ hadj I
    have h2 := Stacks.Injectives.isKInjective_mapHomologicalComplex_of_adjunction
      E.functor E.inverse E.symm.toAdjunction
      ((inv.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    haveI : CochainComplex.IsKInjective
        (((inv ⋙ E.functor).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := h2
    exact CochainComplex.isKInjective_of_iso
      ((NatIso.mapHomologicalComplex e'.symm (ComplexShape.up ℤ)).app I)

end HodgeAtoms.Stack
