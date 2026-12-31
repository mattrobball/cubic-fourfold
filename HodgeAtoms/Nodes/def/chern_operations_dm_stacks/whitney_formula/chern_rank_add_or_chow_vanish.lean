module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankUnique
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteLocallyFreeSiteComparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Rank additivity along a short exact sequence on the small étale site, unless every rational
Chow group vanishes (the latter absorbs the empty-stack case, where the rank hypotheses are
vacuous). -/
@[blueprint "chern_rank_add_or_chow_vanish_dm_stacks"]
theorem rankAddOrChowVanish_of_shortExact_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r r'' : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = r'')
    (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
    (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
    (w : f ≫ g = 0)
    (hex : (ShortComplex.mk f g w).ShortExact) :
    r = r' + r'' ∨ ∀ m : ℤ, Subsingleton (rationalChowGroup Y.X m) := by
  classical
  by_cases h : IsEmpty (StackPoints Y.X)
  · letI := h
    exact Or.inr (fun m => rationalChowGroup_subsingleton_of_isEmpty Y.X m)
  · left
    let X : Stacks.AlgebraicGeometry.RingedSite.{u + 1, u + 1, u + 1} :=
      { C := AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor
        J := etaleTopology Y.X.toSchPseudofunctor
        O := structureSheafCommRing Y.X.toSchPseudofunctor }
    have heq : Stacks.SheafOfModules.Tensor.ringSheaf X.O =
        TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor) := by
      rfl
    let e := (eqToIso heq) ≪≫ structureSheafComparison Y.X
    let R := SheafOfModules.restrictScalars.{u + 1} e.hom
    let S := (ShortComplex.mk f g w).map R
    have hS : S.ShortExact := by
      exact Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars _ hex
    have hrank : ∀ (F : StackFiniteLocallyFreeModule Y.X) (n : ℕ),
        (∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (F.pullback x).rank t = n) →
        X.IsFiniteLocallyFreeOfRank (R.obj (stackFiniteLocallyFree_toEtale F)) n := by
      intro F n hF
      obtain ⟨q, hq, hqn⟩ := (stackFiniteLocallyFree_toEtale_hasRank hY.1 F n hF).exists_frames
      obtain ⟨q', hq', hq'n⟩ := transport_rank_scalars e _ n q hq hqn
      refine Stacks.AlgebraicGeometry.RingedSite.isFiniteLocallyFreeOfRank_of_sheafOfModules
        X (R.obj (stackFiniteLocallyFree_toEtale F)) n ?_
      constructor
      exact ⟨q', hq', hq'n⟩
    have hfirst := hrank E' r' hE'
    have hmiddle := hrank E r hE
    have hlast := hrank E'' r'' hE''
    have hadd : X.IsFiniteLocallyFreeOfRank S.X₂ (r' + r'') := by
      exact Stacks.AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank.of_shortExact X hS hfirst hlast
    have hP : ∀ (U : X.C), Nonempty (Points U.V.obj) → ∀ T ∈ X.J U,
        ∃ (W : X.C) (g : W ⟶ U), T g ∧ Nonempty (Points W.V.obj) := by
      intro U ⟨x⟩ T hT
      obtain ⟨W, g, hg, y, hy⟩ := etaleTopology_pointSurj_of_mem Y.X hY.1 hT x
      exact ⟨W, g, hg, ⟨y⟩⟩
    have hnt : ∀ (U : X.C), Nonempty (Points U.V.obj) →
        Nontrivial (X.O.obj.obj (op U)) := by
      intro U ⟨p⟩
      obtain ⟨a, ha⟩ := Points.exists_rep p
      have hne : Nonempty a.S := by
        obtain ⟨L, hL, ⟨e⟩⟩ := a.isSpecOfField
        letI : Field L := hL.toField
        exact ⟨e.inv ⟨⊥, ⟨by simp, fun {x y} h => by simpa [mul_eq_zero] using h⟩⟩⟩
      letI : Nonempty a.S := hne
      haveI : Nonempty (⊤ : a.S.Opens) := ⟨⟨Classical.choice hne, trivial⟩⟩
      have hF := EtaleDiffLF.structurePresheaf_isSheaf_commRing Y.X hY.1
      haveI : IsIso (toSheafify (etaleTopology Y.X.toSchPseudofunctor)
          (structurePresheaf Y.X.toSchPseudofunctor)) := isIso_toSheafify _ hF
      let φ : X.O.obj.obj (op U) →+* Γ(a.S, ⊤) :=
        (representedGlobalSectionsEvaluation a.S).toRingHom.comp
          ((globalFunctionsMap (yonedaEquiv.symm a.x)).comp
            (((inv (toSheafify (etaleTopology Y.X.toSchPseudofunctor)
              (structurePresheaf Y.X.toSchPseudofunctor))).app (op U)).hom))
      have h01 : (0 : X.O.obj.obj (op U)) ≠ 1 := by
        intro hz
        have hz' := congrArg φ hz
        simp only [map_zero, map_one] at hz'
        exact zero_ne_one hz'
      exact nontrivial_of_ne _ _ h01
    have hW : ∃ U : X.C, Nonempty (Points U.V.obj) := by
      obtain ⟨U, t, ht, hs⟩ := hY.1.exists_etale_atlas
      have hsm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
        refine ⟨ht.1, ht.2.1, fun T v => ?_⟩
        obtain ⟨V, π, hπ⟩ := ht.2.2 T v
        exact ⟨V, π, inferInstance⟩
      let A : SmoothAtlas Y.X.toSchPseudofunctor := ⟨U, t, hsm, hs⟩
      have hp : Nonempty (dmFiniteTypeProperStacks.points Y.X) := by
        rw [dmFiniteTypeProperStacks_points_eq_stackPoints]
        exact not_isEmpty_iff.mp h
      obtain ⟨x, hx⟩ := smoothAtlas_pointOfScheme_surjective Y.X A (Classical.choice hp)
      exact ⟨⟨AlgSpace.ofScheme.obj U, t, ht⟩, ⟨schemePoint U x⟩⟩
    obtain ⟨U, hU⟩ := hW
    exact hmiddle.rank_eq hadd (fun U => Nonempty (Points U.V.obj)) hP hnt hU

end HodgeAtoms.Stack
