module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Jet" X:max => etaleTopology (StackInGroupoids.toSchPseudofunctor X)

/-- The points of the inverse image of representables under the étale topos morphism
of a morphism of Deligne–Mumford stacks are given by section pairs, naturally; at a
universal section pair, evaluating direct-image sections at the point is bijective. -/
theorem inducedEtaleInverseImage_points {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    ∃ pt : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor),
        (sectionPairPresheaf g V hX hX').obj (op W) →
        ((inducedEtaleGeometricMorphism g hX hX').L.obj
          ((presheafToSheaf (Jet X) (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W),
      (∀ (V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (W W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
          (k : V' ⟶ V) (l : W' ⟶ W)
          (s : (sectionPairPresheaf g V hX hX').obj (op W))
          (s' : (sectionPairPresheaf g V' hX hX').obj (op W')),
          (sectionPairPresheaf g V hX hX').map l.op s =
              ((sectionPairFunctor g hX hX').map k).hom.app (op W') s' →
          ((inducedEtaleGeometricMorphism g hX hX').L.obj
            ((presheafToSheaf (Jet X) (Type (u + 1))).obj (yoneda.obj V))).obj.map l.op
              (pt V W s) =
          ((inducedEtaleGeometricMorphism g hX hX').L.map
            ((presheafToSheaf (Jet X) (Type (u + 1))).map (yoneda.map k))).hom.app (op W')
              (pt V' W' s')) ∧
      (∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (s : (sectionPairPresheaf g V hX hX').obj (op W))
        (y : (structurePresheaf X.toSchPseudofunctor).obj (op V)),
        evaluateDirectImageSection (inducedEtaleGeometricMorphism g hX hX')
            (F := (sheafCompose (Jet X') (forget CommRingCat.{u + 1})).obj
              (structureSheafCommRing X'.toSchPseudofunctor))
            (pt V W s)
            ((structureSheafRingMap g hX hX').hom.app (op V)
              ((toSheafify (Jet X) (structurePresheaf X.toSchPseudofunctor)).app (op V) y)) =
          (toSheafify (Jet X') (structurePresheaf X'.toSchPseudofunctor)).app (op W)
            (globalFunctionsMap s.1.hom y)) ∧
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (s : (sectionPairPresheaf g V hX hX').obj (op W)),
        (∀ W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor,
          Function.Bijective (fun a : W' ⟶ W =>
            (sectionPairPresheaf g V hX hX').map a.op s)) →
        ∀ F : Sheaf (Jet X') (Type (u + 1)),
          Function.Bijective (fun y : ((inducedEtaleGeometricMorphism g hX hX').R.obj F).obj.obj
              (op V) =>
            evaluateDirectImageSection (inducedEtaleGeometricMorphism g hX hX')
              (pt V W s) y) := by
  let J := etaleTopology X'.toSchPseudofunctor
  let u := sectionPairFunctor g hX hX'
  let : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  let : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let : PreservesLimitsOfShape (Discrete WalkingPair) u :=
    sectionPairFunctor_preservesBinaryProducts g hX hX'
  let : PreservesLimitsOfShape WalkingCospan u :=
    sectionPairFunctor_preservesPullbacks g hX hX'
  let : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      terminal.from (u.obj V)) :=
    sectionPair_globalCoproductEpi g hX hX'
  have hsieve := sectionPairCoveringForFu g hX hX'
  let e := inverse_image_sheafified_representable (Jet X) J u hsieve
  have he := f_u_representable_eval (Jet X) J u hsieve
  let geom := inducedEtaleGeometricMorphism g hX hX'
  refine ⟨fun V W s => (e V).inv.hom.app (op W) s, ?_, ?_, ?_⟩
  · intro V V' W W' k l s s' h
    have hmor : (e V').inv ≫
        geom.L.map ((presheafToSheaf (Jet X) (Type (u + 1))).map (yoneda.map k)) =
        u.map k ≫ (e V).inv := by
      exact (Iso.eq_comp_inv (e V)).2 ((Category.assoc _ _ _).trans (he.1 k))
    have h2 : (geom.L.map ((presheafToSheaf (Jet X) (Type (u + 1))).map
        (yoneda.map k))).hom.app (op W') ((e V').inv.hom.app (op W') s') =
        (e V).inv.hom.app (op W') ((u.map k).hom.app (op W') s') :=
      congrArg (fun m => m.hom.app (op W') s') hmor
    refine Eq.trans ?_ h2.symm
    rw [← h]
    exact (NatTrans.naturality_apply (e V).inv.hom l.op s).symm
  · intro V W s y
    have hβ := structureSheafRingMap_toSheafify_app g hX hX' V y
    rw [hβ]
    have h := he.2 ((sheafCompose J (forget CommRingCat.{u + 1})).obj
      (structureSheafCommRing X'.toSchPseudofunctor)) V (sectionwiseValue g hX hX' V y)
    refine (congrArg (fun m => m.hom.app (op W) s) h).trans ?_
    exact sectionwiseValue_hom_app_apply g hX hX' V y (op W) s
  · intro V W s hs F
    obtain ⟨ev, hev⟩ := sectionPair_cartesian_homEquiv g hX hX' V W s hs F
    let ψ : (geom.R.obj F).obj.obj (op V) ≃
        (geom.L.obj ((presheafToSheaf (Jet X) (Type (u + 1))).obj (yoneda.obj V)) ⟶ F) :=
      (yonedaEquiv.symm.trans
        ((sheafificationAdjunction (Jet X) (Type (u + 1))).homEquiv _ _).symm).trans
        (geom.adj.homEquiv _ _).symm
    have hfun : (fun y : (geom.R.obj F).obj.obj (op V) =>
        evaluateDirectImageSection geom ((e V).inv.hom.app (op W) s) y) =
        fun y => ev ((e V).inv ≫ ψ y) := by
      funext y
      rw [hev]
      rfl
    rw [hfun]
    exact ev.bijective.comp ((Iso.homFromEquiv (e V).symm (Z := F)).symm.bijective.comp
      ψ.bijective) |>.comp Function.bijective_id

end HodgeAtoms.Stack
