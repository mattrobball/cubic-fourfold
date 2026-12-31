module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank_inputs.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.finite_locally_free_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.global_twist_choice
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.detect

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- A bundle identification after pullback detects finite local freeness
when an étale atlas factors through the pullback. -/
theorem dmBundleOfLiftAtlas
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp c))
    {N : DifferentialStackModules Z} {M : DifferentialStackModules P}
    (j : (dmModulePullback c hZ hP).obj N ≅ M)
    (hm : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) N := by
  let hw := schemeStack_isDeligneMumford W
  have hi := (dmModulePullback l hP hw).mapIso j.symm ≪≫ (dmModulePullbackComp l c hw hP hZ).app N
  have ht := (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))).prop_of_iso hi
    (dmModulePullback_preserves_isFiniteLocallyFree l hP hw M hm)
  rw [dmModulePullback_def (l.vcomp c)] at ht
  exact isFiniteLocallyFree_of_etaleSchemeCover_modulePullback hZ N
    (fun _ : PUnit.{1} => W) (fun _ => l.vcomp c) (fun _ => he)
    (coversTop_of_etale_surjective_schemeChart hZ W (l.vcomp c) he hs) (fun _ => ht)

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ E} {H : E ⥤ C}
  (A : F ⊣ G) (B : T ⊣ H) {L U : D ⥤ E}
  (α : T ≅ F ⋙ L) (θ : F ⋙ L ≅ F ⋙ U) {M : D} (e : L.obj M ≅ U.obj M)

/-- An invariant evaluation invertible after a detecting pullback supplies
effective descent whenever the bundle property can be checked upstairs. -/
theorem invariantEvaluationEffective [HasEqualizers C] {J : Type*} [Category* J]
    (S : D ⥤ J) (V : C → Prop)
    (free : ∀ {N : C}, (F.obj N ≅ M) → V N)
    (detect : ∀ {N : C} (j : F.obj N ⟶ M),
      L.map j ≫ e.hom = θ.hom.app N ≫ U.map j → IsIso (S.map j) → IsIso j)
    (localIso : InvariantEvalIso A B α θ e S) :
    ∃ (N : C) (_ : V N) (j : F.obj N ≅ M),
      L.map j.hom ≫ e.hom = θ.hom.app N ≫ U.map j.hom ∧
      ∀ (W : C) (w : F.obj W ⟶ M),
        L.map w ≫ e.hom = θ.hom.app W ≫ U.map w →
        ∃ f : W ⟶ N, F.map f ≫ j.hom = w := by
  let x := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ L.map (A.counit.app M) ≫ e.hom)
  let y := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ θ.hom.app (G.obj M) ≫ U.map (A.counit.app M))
  let j := (A.homEquiv (equalizer x y) M).symm (equalizer.ι x y)
  have hv := invariantEvaluationEqualizer A B α θ e
  unfold InvariantEvalIso at localIso
  have hj : IsIso j := detect j hv.1 localIso
  exact ⟨equalizer x y, free (asIso j), asIso j, hv⟩

end

/-- A representable cover with a lift of a surjective étale atlas is
effective for finite locally free modules. -/
theorem dmEffectiveOfLiftAtlas
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hc : IsRepresentableWith (fun _ _ _ => True) c)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp c))
    : DmEffectiveBundleDescent c hP hZ := by
  unfold DmEffectiveBundleDescent
  intro M hm R hR a b F L U θ e h
  let A := dmModulePullbackAdj c hZ hP
  let B := dmModulePullbackAdj (a.vcomp c) hZ hR
  let α := (dmModulePullbackComp a c hR hP hZ).symm
  refine invariantEvaluationEffective (C := DifferentialStackModules Z)
    (D := DifferentialStackModules P) (E := DifferentialStackModules R)
    (F := F) (L := L) (U := U) (M := M) A B α θ e
    (dmModulePullback l hP (schemeStack_isDeligneMumford W))
    (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    ?_ ?_ ?_
  · intro N j
    exact dmBundleOfLiftAtlas c hP hZ l he hs (N := N) (M := M) j hm
  · intro N j
    exact dmCompatibleIsoOfLiftAtlas c hP hZ l he hs (N := N) (M := M) j e
  · exact dmInvariantEvaluationAtLift c hP hZ hc l he M e h

end HodgeAtoms
