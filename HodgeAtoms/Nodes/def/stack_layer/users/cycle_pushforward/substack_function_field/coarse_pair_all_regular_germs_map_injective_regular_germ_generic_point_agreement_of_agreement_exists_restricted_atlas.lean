module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import Mathlib.AlgebraicGeometry.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A Deligne-Mumford integral closed substack has a representable étale atlas scheme
whose points all lie over a given dense open subset of its point space, with a point
over the generic point of the point space. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ.generic_point_agreement_of_agreement.exists_restricted_atlas"]
theorem coarsePairSectionToRationalGerm_genericPointAgreement_existsRestrictedAtlas
    {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (hDM : IsDeligneMumford W.W.toStack)
    (B0 : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s}) :
    ∃ (A₁ : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack A₁) W.W.toStack) (z₁ : A₁),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₁ p₁ z₁) Set.univ ∧
        (∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ yoneda.obj A₁) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            ((HodgeAtoms.Stack.ofPresheafHom g).vcomp p₁) t ∈ B0.1) ∧
        IsRepresentableWith (HoldsViaSome @Etale) p₁ := by
  have hcomp : ∀ {S T : Scheme.{u}} (f : S ⟶ T)
      (p : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : S),
      StackPoints.ofScheme
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map f)).vcomp p) s =
        StackPoints.ofScheme p (f s) := by
    intro S T f p s
    set xT : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
      (p.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
      with hxT
    have hj : Spec.map (f.residueFieldMap s) ≫ T.fromSpecResidueField (f s) =
        S.fromSpecResidueField s ≫ f :=
      f.SpecMap_residueFieldMap_fromSpecResidueField s
    show StackPoints.ofObj
        ((((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map f)).vcomp p).app
          (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) s =
      StackPoints.ofObj
        ((p.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) (f s)
    rw [StackPoints.ofObj, StackPoints.ofObj]
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap s), ⟨?_⟩⟩
    have hnat := (Cat.Hom.toNatIso (p.naturality f.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    have e1a : ((p.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨𝟙 S ≫ f⟩⟩)) ≅
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xT :=
      eqToIso (congrArg ((p.app (.mk (op S))).toFunctor.obj)
        (show (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨𝟙 S ≫ f⟩⟩) =
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨f ≫ 𝟙 T⟩⟩) by
          rw [Category.id_comp, Category.comp_id])) ≪≫ hnat
    have e1 : CategoryTheory.Functor.obj
          (W.W.toStack.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor
          (CategoryTheory.Functor.obj
            (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map f)).vcomp p).app (.mk (op S))).toFunctor
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) ≅
        (W.W.toStack.toSchPseudofunctor.map (S.fromSpecResidueField s ≫ f).op.toLoc).toFunctor.obj
          xT :=
      (W.W.toStack.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          e1a ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc
          (S.fromSpecResidueField s).op.toLoc)).app xT).symm
    have e2 : (W.W.toStack.toSchPseudofunctor.map (S.fromSpecResidueField s ≫ f).op.toLoc).toFunctor.obj
          xT ≅
        (W.W.toStack.toSchPseudofunctor.map
          (Spec.map (f.residueFieldMap s) ≫ T.fromSpecResidueField (f s)).op.toLoc).toFunctor.obj
          xT :=
      eqToIso (congrArg
        (fun m => (W.W.toStack.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj xT) hj.symm)
    have e3 : (W.W.toStack.toSchPseudofunctor.map
          (Spec.map (f.residueFieldMap s) ≫ T.fromSpecResidueField (f s)).op.toLoc).toFunctor.obj xT ≅
        (W.W.toStack.toSchPseudofunctor.map (Spec.map (f.residueFieldMap s)).op.toLoc).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField (f s)).op.toLoc).toFunctor.obj
            xT) :=
      (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
        (T.fromSpecResidueField (f s)).op.toLoc (Spec.map (f.residueFieldMap s)).op.toLoc)).app xT
    have e0 := (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId (.mk (op (Spec (S.residueField s)))))).app
      (CategoryTheory.Functor.obj
        (W.W.toStack.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor
        (CategoryTheory.Functor.obj
          (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map f)).vcomp p).app (.mk (op S))).toFunctor
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)))
    exact e0 ≪≫ e1 ≪≫ e2 ≪≫ e3
  obtain ⟨A₀, p₀, hEt₀, hSurj₀⟩ := hDM.exists_etale_atlas
  obtain ⟨z, C, hC, hzC, hη⟩ := integralClosedSubstack_atlas_genericPoint W A₀ p₀ hEt₀ hSurj₀
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) p₀ := by
    refine ⟨hEt₀.1, hEt₀.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt₀.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hcont : Continuous (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₀ p₀) :=
    smoothAtlas_pointOfScheme_continuous _ ⟨A₀, p₀, hSm, hSurj₀⟩
  have hzB : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₀ p₀ z ∈ B0.1 := by
    by_contra hz
    have hsub : closure {dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₀ p₀ z} ⊆
        B0.1ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hz) (isClosed_compl_iff.mpr B0.2.1)
    rw [hη.def] at hsub
    have hempty : B0.1 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hsub (Set.mem_univ x) hx
    have hcontra := B0.2.2.closure_eq
    rw [hempty, closure_empty] at hcontra
    have hmem : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₀ p₀ z ∈
        (∅ : Set (dmFiniteTypeProperStacks.points W.W.toStack)) :=
      hcontra.symm ▸ Set.mem_univ _
    exact Set.notMem_empty _ hmem
  let OA : A₀.Opens :=
    ⟨dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₀ p₀ ⁻¹' B0.1,
      hcont.isOpen_preimage _ B0.2.1⟩
  refine ⟨OA.toScheme, (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map OA.ι)).vcomp p₀,
    ⟨z, hzB⟩, ?_, ?_, ?_⟩
  · show IsGenericPoint (StackPoints.ofScheme
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map OA.ι)).vcomp p₀) ⟨z, hzB⟩)
      Set.univ
    rw [hcomp OA.ι p₀ ⟨z, hzB⟩]
    exact hη
  · intro T g t
    show StackPoints.ofScheme ((HodgeAtoms.Stack.ofPresheafHom g).vcomp
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map OA.ι)).vcomp p₀)) t ∈ B0.1
    have hg : (HodgeAtoms.Stack.ofPresheafHom g) =
        CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (yoneda.preimage g)) := by
      rw [yoneda.map_preimage]
    rw [hg, hcomp (yoneda.preimage g)
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map OA.ι)).vcomp p₀) t,
      hcomp OA.ι p₀ ((yoneda.preimage g) t)]
    exact ((yoneda.preimage g) t).2
  · refine compositionRepresentableEtale _ _ ?_ hEt₀
    exact schemeMap_isRepresentableWith OA.ι (inferInstance : Etale OA.ι)

end HodgeAtoms.Stack
