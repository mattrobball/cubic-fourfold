module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_section_pairs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport

/-!
# Values of ring maps at section pairs

For a morphism `g : X' ⟶ X` of Deligne-Mumford stacks and a map of sheaves of rings from the inverse
image `g⁻¹ A` to `A'`, a section pair on an étale object `W` of `X'` with values in an étale object
`V` of `X` gives a ring map `A(V) ⟶ A'(W)`. We record its compatibility with morphisms of `V` and of
`W`, and its value for the structure map of the structure sheaves. Regular functions of a scheme are
the sections of the structure sheaf over an étale object given by that scheme.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section

variable {X X' : StackInGroupoids.{u}} (g : X'.Hom X) (hX : IsDeligneMumford X)
  (hX' : IsDeligneMumford X')
  {A : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}}
  {A' : Sheaf (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1}}
  (a : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism g hX hX')).obj A ⟶ A')

/-- The value at a pair of a section restricted along a morphism `N` of étale objects is the value of
the section at the pair composed with `N`. -/
@[blueprint "pulled_back_ring_sections_chart_map"]
theorem pulledBackRingSections_chart_map
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (N : V ⟶ V')
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : (sectionPairPresheaf g V hX hX').obj (op W)) (x : A.obj.obj (op V')) :
    cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX') a
        ((sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W) p) (A.obj.map N.op x) =
      cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX') a
        ((sectionPairsToEtaleInverseImage hX hX' g V').hom.app (op W)
          (((sectionPairFunctor g hX hX').map N).hom.app (op W) p)) x := by
  have h := congrArg (fun f => f.hom.app (op W) p)
    (sectionPairsToEtaleInverseImage_natural g hX hX' N)
  have h2 := NatTrans.naturality_apply (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
    (inducedEtaleGeometricMorphism g hX hX')).homEquiv _ _ a).hom) N.op x
  refine Eq.trans ((evaluateDirectImageSection_ring
      (inducedEtaleGeometricMorphism g hX hX') a _ _).symm.trans ?_)
    (evaluateDirectImageSection_ring (inducedEtaleGeometricMorphism g hX hX') a _ x)
  refine (congrArg (evaluateDirectImageSection
    (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj A')
    (inducedEtaleGeometricMorphism g hX hX') _) h2).trans ?_
  refine (evaluateDirectImageSection_section_map (inducedEtaleGeometricMorphism g hX hX')
    ((sheafCompose _ (forget CommRingCat.{u + 1})).obj A') N _ _).trans ?_
  exact congrArg (fun q => evaluateDirectImageSection
    (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj A')
    (inducedEtaleGeometricMorphism g hX hX') q _) h.symm

/-- The value at the restriction of a pair along `m` is the restriction of the value. -/
@[blueprint "pulled_back_ring_sections_restrict"]
theorem pulledBackRingSections_restrict {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (m : W' ⟶ W)
    (p : (sectionPairPresheaf g V hX hX').obj (op W)) (x : A.obj.obj (op V)) :
    cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX') a
        ((sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W')
          ((sectionPairPresheaf g V hX hX').map m.op p)) x =
      A'.obj.map m.op (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX') a
        ((sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W) p) x) := by
  have h := NatTrans.naturality_apply (sectionPairsToEtaleInverseImage hX hX' g V).hom m.op p
  refine Eq.trans ((evaluateDirectImageSection_ring
      (inducedEtaleGeometricMorphism g hX hX') a _ x).symm.trans ?_)
    (congrArg (A'.obj.map m.op)
      (evaluateDirectImageSection_ring (inducedEtaleGeometricMorphism g hX hX') a _ x))
  exact (congrArg (fun q => evaluateDirectImageSection
    (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj A')
    (inducedEtaleGeometricMorphism g hX hX') q _) h).trans
    (evaluateDirectImageSection_point_map (inducedEtaleGeometricMorphism g hX hX')
      ((sheafCompose _ (forget CommRingCat.{u + 1})).obj A') m _ _)

/-- The structure map takes a global function to its pullback along the morphism of the pair. -/
@[blueprint "pulled_back_ring_sections_structure_map"]
theorem pulledBackRingSections_structureMap (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : (sectionPairPresheaf g V hX hX').obj (op W)) (s : globalFunctions V.V.obj) :
    cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX')
        (inducedEtaleRingedToposMorphism g hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W) p)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
      (toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor)).app (op W) (globalFunctionsMap p.1.hom s) := by
  obtain ⟨ι, hι, hι'⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hX hX'
  have hιV : ι.inv.app V = sectionPairsToEtaleInverseImage hX hX' g V :=
    (hι' V).trans (sectionPairsToEtaleInverseImage_eq hX hX' g V).symm
  have ht : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      (inducedEtaleGeometricMorphism g hX hX')).homEquiv _ _
        (inducedEtaleRingedToposMorphism g hX hX').structureMap = structureSheafRingMap g hX hX' :=
    Equiv.apply_symm_apply _ _
  rw [← hιV]
  refine (evaluateDirectImageSection_ring _ _ _ _).symm.trans ?_
  rw [ht]
  erw [structureSheafRingMap_toSheafify_app]
  exact (hι V (sectionwiseValue g hX hX' V s) W p).trans
    (sectionwiseValue_hom_app_apply g hX hX' V s (op W) p)

end

/-- The ring map from the regular functions of a scheme `S` to the sections of the structure sheaf
of a stack over an étale object given by `S`: bijective, compatible with morphisms of étale objects,
and taken by the structure map of a morphism of stacks to the pullback of functions. -/
@[blueprint "chart_functions_exist"]
theorem exists_chartFunctions :
    ∃ e : ∀ (X : StackInGroupoids.{u}) (S : Scheme.{u})
        (v : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor.StrongTrans
          X.toSchPseudofunctor) (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
        Γ(S, ⊤) →+* (structureSheafCommRing X.toSchPseudofunctor).obj.obj
          (op (⟨AlgSpace.ofScheme.obj S, v, hv⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)),
      (∀ X S v hv, Function.Bijective (e X S v hv)) ∧
      (∀ X S v hv f, e X S v hv f = (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
          (op (⟨AlgSpace.ofScheme.obj S, v, hv⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor))
            ((representedGlobalSectionsEvaluation S).symm f)) ∧
      (∀ (X : StackInGroupoids.{u}) (S S' : Scheme.{u})
        (v : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor.StrongTrans
          X.toSchPseudofunctor) (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
        (v' : (ofAlgSpace (AlgSpace.ofScheme.obj S')).toSchPseudofunctor.StrongTrans
          X.toSchPseudofunctor) (hv' : IsRepresentableWith (HoldsViaSome @Etale) v')
        (N : (⟨AlgSpace.ofScheme.obj S, v, hv⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶
          ⟨AlgSpace.ofScheme.obj S', v', hv'⟩) (n : S ⟶ S') (_ : N.φ = AlgSpace.ofScheme.map n)
        (f : Γ(S', ⊤)),
        (structureSheafCommRing X.toSchPseudofunctor).obj.map N.op (e X S' v' hv' f) =
          e X S v hv (n.appTop f)) ∧
      ∀ (X X' : StackInGroupoids.{u}) (g : X'.Hom X) (hX : IsDeligneMumford X)
        (hX' : IsDeligneMumford X') (S S' : Scheme.{u})
        (v : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor.StrongTrans
          X.toSchPseudofunctor) (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
        (w : (ofAlgSpace (AlgSpace.ofScheme.obj S')).toSchPseudofunctor.StrongTrans
          X'.toSchPseudofunctor) (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
        (p : (sectionPairPresheaf g ⟨AlgSpace.ofScheme.obj S, v, hv⟩ hX hX').obj
          (op ⟨AlgSpace.ofScheme.obj S', w, hw⟩)) (c : S' ⟶ S) (_ : p.1 = AlgSpace.ofScheme.map c)
        (f : Γ(S, ⊤)),
        cotangentPulledBackRingSections (inducedEtaleGeometricMorphism g hX hX')
            (inducedEtaleRingedToposMorphism g hX hX').structureMap
            ((sectionPairsToEtaleInverseImage hX hX' g ⟨AlgSpace.ofScheme.obj S, v, hv⟩).hom.app
              (op ⟨AlgSpace.ofScheme.obj S', w, hw⟩) p) (e X S v hv f) =
          e X' S' w hw (c.appTop f) := by
  refine ⟨fun X S v hv => (((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app
      (op (⟨AlgSpace.ofScheme.obj S, v, hv⟩ : AlgebraicSpaceEtaleObject _))).hom).comp
        ((representedGlobalSectionsEvaluation S).symm : Γ(S, ⊤) →+* globalFunctions (yoneda.obj S)),
    ?_, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro X S v hv
    have hsh : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
        (structurePresheaf_isSheaf X)
    have h1 : IsIso ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
          (op (⟨AlgSpace.ofScheme.obj S, v, hv⟩ : AlgebraicSpaceEtaleObject _))) := by
      have : IsIso (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)) := isIso_toSheafify _ hsh
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app
        (op (⟨AlgSpace.ofScheme.obj S, v, hv⟩ : AlgebraicSpaceEtaleObject _)))).comp
      (representedGlobalSectionsEvaluation S).symm.bijective
  · intro X S S' v hv v' hv' N n hN f
    have h1 := NatTrans.naturality_apply (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)) N.op ((representedGlobalSectionsEvaluation S').symm f)
    have h2 : (structurePresheaf X.toSchPseudofunctor).map N.op
        ((representedGlobalSectionsEvaluation S').symm f) =
          (representedGlobalSectionsEvaluation S).symm (n.appTop f) := by
      refine Eq.trans ?_ (representedGlobalSectionsEvaluation_transport S' S n f)
      change globalFunctionsMap N.φ.hom _ = _
      rw [hN]
      rfl
    exact h1.symm.trans (congrArg _ h2)
  · intro X X' g hX hX' S S' v hv w hw p c hc f
    refine (pulledBackRingSections_structureMap g hX hX' _ _ p
      ((representedGlobalSectionsEvaluation S).symm f)).trans ?_
    have h2 : globalFunctionsMap p.1.hom ((representedGlobalSectionsEvaluation S).symm f) =
        (representedGlobalSectionsEvaluation S').symm (c.appTop f) := by
      refine Eq.trans ?_ (representedGlobalSectionsEvaluation_transport S S' c f)
      rw [hc]
      rfl
    exact congrArg _ h2

end HodgeAtoms.Stack
