module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child1
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Regular functions on a prestable curve come uniquely from the base. -/
theorem globalFunctionsMap_prestable {A B : Scheme.{0}} (f : B ⟶ A) [PrestableFamily f] :
    Function.Bijective (globalFunctionsMap (yoneda.map f)) := by
  have : GeometricallyReduced f :=
    (Stacks.AlgebraicGeometry.geometricallyReduced_iff_forall_isAlgClosed f).mpr
      fun K _ _ s => Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_isReduced f K s
  have : IsIso f.c :=
    (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback f).1
  have hb : Function.Bijective f.appTop := ConcreteCategory.bijective_of_isIso (f.c.app (.op ⊤))
  apply (Function.Bijective.of_comp_iff _ (representedGlobalSectionsEvaluation A).symm.bijective).mp
  have eq : (globalFunctionsMap (yoneda.map f)) ∘ (representedGlobalSectionsEvaluation A).symm =
      (representedGlobalSectionsEvaluation B).symm ∘ f.appTop :=
    funext (representedGlobalSectionsEvaluation_transport A B f)
  rw [eq]
  exact (representedGlobalSectionsEvaluation B).symm.bijective.comp hb

/-- The structure presheaf on the small étale site is already a sheaf. -/
theorem structureSheafification_bijective (X : SchPseudofunctor.{0})
    (V : (AlgebraicSpaceEtaleObject X)ᵒᵖ) :
    Function.Bijective ((toSheafify (etaleTopology X) (structurePresheaf X)).app V) := by
  have hc : Presheaf.IsSheaf (etaleTopology X) (structurePresheaf X) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X) _
      (forget₂ CommRingCat RingCat.{1}) (structurePresheaf_isSheaf_gen X)
  have := CategoryTheory.isIso_toSheafify _ hc
  exact ConcreteCategory.bijective_of_isIso _

/-- On an étale chart represented by a cartesian pair, the direct image comparison
is bijective whenever the map on regular functions of the pair is bijective. -/
theorem structureSheafRingMap_bijective_of_pair {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hc : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s))
    (hb : Function.Bijective (globalFunctionsMap s.1.hom)) :
    Function.Bijective ((structureSheafRingMap f hS hX).hom.app (op V)) := by
  let H := (sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{1})).obj
    (structureSheafCommRing X.toSchPseudofunctor)
  obtain ⟨e, he⟩ := sectionPair_cartesian_homEquiv f hS hX V U s hc H
  apply (Function.Bijective.of_comp_iff _ (structureSheafification_bijective _ (op V))).mp
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  have eq : (fun t => e ((structureSheafRingMap f hS hX).hom.app (op V)
      ((toSheafify (etaleTopology S.toSchPseudofunctor) (structurePresheaf S.toSchPseudofunctor)).app
        (op V) t))) = fun t =>
      (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app
        (op U) (globalFunctionsMap s.1.hom t) := by
    funext t
    rw [structureSheafRingMap_toSheafify_app, he]
    exact sectionwiseValue_hom_app_apply f hS hX V t (op U) s
  exact (congrArg Function.Bijective eq).mpr
    ((structureSheafification_bijective _ (op U)).comp hb)

/-- The structure sheaf comparison is bijective over the étale base of any
cartesian prestable scheme chart. -/
theorem structureSheafRingMap_bijective_nodal {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (U : NodalSchemeChart f) (ht : IsRepresentableWith (HoldsViaSome @Etale) U.toBase) :
    Function.Bijective ((structureSheafRingMap f hS hX).hom.app
      (op ⟨AlgSpace.ofScheme.obj U.base, U.toBase, ht⟩)) := by
  have hcart : IsTwoCartesian U.toCurve (HodgeAtoms.schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  obtain ⟨cellU, hequiv⟩ := hcart.exists_lift_isEquivalence
  let eLift := TauCeti.Stack.twoFiberProduct.lift f U.toBase U.toCurve
    (HodgeAtoms.schemeStackMap U.family) cellU
  let R : SpaceRep f U.toBase := {
    space := yoneda.obj U.curve
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U.curve
    equiv := fun b => (eLift.app ⟨b⟩).toFunctor
    isEquivalence := hequiv
    naturality := fun u => Cat.Hom.toNatIso (eLift.naturality u.toLoc) }
  have htoBase : R.toBase = yoneda.map U.family := by
    ext b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b (R.objOf x).snd =
      (yoneda.map U.family).app b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b
        (((HodgeAtoms.schemeStackMap U.family).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk x))) = (yoneda.map U.family).app b x
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  obtain ⟨v, hv, c, _, hc⟩ := stackProperDirectImageSpaceRepChartPair_explicit hX hS f U.toBase ht R
  refine structureSheafRingMap_bijective_of_pair f hS hX _ ⟨⟨R.space, R.isAlgebraicSpace⟩, v, hv⟩
    ⟨ObjectProperty.homMk R.toBase, c⟩ hc ?_
  change Function.Bijective (globalFunctionsMap R.toBase)
  have := U.prestable
  rw [htoBase]
  exact globalFunctionsMap_prestable U.family

end HodgeAtoms.Stack
