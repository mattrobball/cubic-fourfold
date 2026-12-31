module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import Mathlib.CategoryTheory.Sites.Point.Basic
import StacksFrontier.CategoryTheory.Sites.Point.OfToposPoint
import StacksFrontier.CategoryTheory.Sites.Point.Topos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inverse image along the induced étale geometric morphism, followed by the sheaf
fiber functor of a point of the source site, is the sheaf fiber functor of a point of the
target site; that point has fiber functor given by the section-pair functor followed by the
sheaf fiber functor. -/
@[blueprint "induced_etale_point_pushforward"]
theorem exists_point_sheafFiber_inducedEtale {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p' : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor)) :
    ∃ q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor),
      Nonempty (q.sheafFiber (A := Type (u + 1)) ≅
        (inducedEtaleRingedToposMorphism g hX hX').geometric.L ⋙
          p'.sheafFiber (A := Type (u + 1))) ∧
      Nonempty (q.fiber ≅
        sectionPairFunctor g hX hX' ⋙ p'.sheafFiber (A := Type (u + 1))) := by
  let geom := (inducedEtaleRingedToposMorphism g hX hX').geometric
  let gtop : Stacks.MorphismOfTopoi (Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)))
      (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :=
    { pushforward := geom.R
      inverseImage := geom.L
      adj := geom.adj
      preservesFiniteLimits := geom.preservesFiniteLimits }
  let cp : Stacks.PointOfTopos (etaleTopology X.toSchPseudofunctor) :=
    gtop.comp (Stacks.CategoryTheory.GrothendieckTopology.Point.pointOfTopos p')
  refine ⟨cp.sitePointOfEssentiallySmall, ⟨?_⟩, ⟨?_⟩⟩
  · exact cp.sheafFiberIsoInverseImageOfEssentiallySmall
  · show (shrinkYoneda.{u + 1} ⋙
        presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
        geom.L ⋙ p'.sheafFiber (A := Type (u + 1))) ≅
      sectionPairFunctor g hX hX' ⋙ p'.sheafFiber (A := Type (u + 1))
    haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    haveI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor g hX hX') :=
      sectionPairFunctor_preservesPullbacks g hX hX'
    haveI : HasWeakSheafify (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)) :=
      (instHasSheafifyType (J := etaleTopology X'.toSchPseudofunctor)).isRightAdjoint
    haveI : HasColimitsOfSize.{u + 1, u + 1}
        (Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    have hsieve : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
        S ∈ etaleTopology X.toSchPseudofunctor c →
        Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          {a : d ⟶ c // S.arrows a}) => (sectionPairFunctor g hX hX').map i.2.1) := by
      intro c S hS
      have hcover := sectionPair_coveringSieve_epi g hX hX' c S hS
      let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
        Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hX hX').obj j.1)
          ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
      apply epi_of_epi_fac (f := reindex) (h := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hX hX').map i.1.2))
      apply Sigma.hom_ext
      intro i
      simp [reindex]
    let RJ : Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)) ⥤
        Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
      ObjectProperty.lift (Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
          (A := Type (u + 1)))
        (Presheaf.restrictedYoneda (sectionPairFunctor g hX hX'))
        (fun G => HodgeAtoms.hom_presheaf_is_sheaf (etaleTopology X'.toSchPseudofunctor)
          (etaleTopology X.toSchPseudofunctor) (sectionPairFunctor g hX hX') hsieve G)
    let adj0 : uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX') ⊣
        Presheaf.restrictedULiftYoneda.{u + 1} (sectionPairFunctor g hX hX') :=
      Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX'))
        (uliftYoneda.{u + 1}.leftKanExtensionUnit (sectionPairFunctor g hX hX'))
    let isoR : Presheaf.restrictedULiftYoneda.{u + 1} (sectionPairFunctor g hX hX') ≅
        RJ ⋙ sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
      Functor.isoWhiskerRight
        (uliftYonedaIsoYoneda.{u + 1, u + 1}
          (C := Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))))
        ((Functor.whiskeringLeft (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ
          (Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)))ᵒᵖ
          (Type (u + 1))).obj (sectionPairFunctor g hX hX').op)
    let adjHom : uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX') ⊣
        RJ ⋙ sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
      adj0.ofNatIsoRight isoR
    haveI : ∀ c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        IsIso ((uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX')).map
          ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
            (Type (u + 1))).unit.app (yoneda.obj c))) :=
      fun c => Adjunction.isIso_map_unit_of_isLeftAdjoint_comp
        (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) adjHom
    have hβ1 : (yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
          sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
          uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX')) ≅
        (yoneda ⋙ uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX')) :=
      NatIso.ofComponents
        (fun c => (asIso ((uliftYoneda.{u + 1}.leftKanExtension
          (sectionPairFunctor g hX hX')).map
          ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
            (Type (u + 1))).unit.app (yoneda.obj c)))).symm)
        (by
          intro c d f
          have h := congrArg
            (fun φ => (uliftYoneda.{u + 1}.leftKanExtension
              (sectionPairFunctor g hX hX')).map φ)
            ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
              (Type (u + 1))).unit.naturality (yoneda.map f))
          simp only [Functor.id_map, Functor.comp_map] at h
          simp only [Functor.comp_obj, Functor.comp_map, Iso.symm_hom, asIso_hom,
            Iso.eq_inv_comp]
          rw [← Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, Category.assoc]
          simp)
    have hyon : (yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
          sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
          uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX')) ≅
        sectionPairFunctor g hX hX' :=
      hβ1 ≪≫
      Functor.isoWhiskerRight
        (uliftYonedaIsoYoneda.{u + 1, u + 1}
          (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).symm
        (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX')) ≪≫
      Presheaf.isExtensionAlongULiftYoneda.{u + 1} (sectionPairFunctor g hX hX')
    exact Functor.isoWhiskerRight
      ((Functor.isoWhiskerRight shrinkYonedaIsoYoneda
          (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
            sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
            uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor g hX hX'))) ≪≫ hyon)
      (p'.sheafFiber (A := Type (u + 1)))

end HodgeAtoms.Stack
