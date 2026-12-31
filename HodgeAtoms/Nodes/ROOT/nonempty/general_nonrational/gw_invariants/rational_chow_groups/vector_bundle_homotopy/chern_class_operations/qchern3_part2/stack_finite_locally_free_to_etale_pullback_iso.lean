module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_locallyGenerated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_section_locally_etalePullbackSection
import HodgeAtoms.Nodes.«def».stack_layer.global_functions
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackBasicSection_frameSpan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_local_basic_section_localSpan_epi
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackUnitGenerators
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The étale pullback comparison is locally surjective on sections: every section
of the small étale realization of the Cartesian pullback locally lifts, after
restriction to a covering sieve, to the module pullback of the small étale
realization. -/
private theorem stackFiniteLocallyFree_etalePullbackComparison_locallySurjective {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X) :
    let N : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
    let P : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale M))
    ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (t : N.val.obj (op W)),
      ∃ S ∈ etaleTopology X'.toSchPseudofunctor W,
        ∀ {W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W), S.arrows f →
          ∃ m : P.val.obj (op W'),
            ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app
              (op W')).hom m = (N.val.map f.op).hom t := by
  intro N P W t
  let F' := stackFiniteLocallyFree_pullback g M
  let φ := stackFiniteLocallyFree_etalePullbackComparison g hX hX' M
  obtain ⟨m, hm⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective F' (op W)).2 t
  obtain ⟨S, hS, h⟩ :=
    stackFiniteLocallyFree_etaleSection_locally_etalePullbackSpan g hX hX' M (op W) m
  refine ⟨S, hS, fun {W'} f hf => ?_⟩
  let T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F'.carrier W') →+
      (stackFiniteLocallyFree_toEtale F').val.obj (op W') :=
    AddMonoidHom.mk' (stackFiniteLocallyFree_toEtaleSection F' (op W'))
      (stackFiniteLocallyFree_toEtaleSection_add F' (op W'))
  obtain ⟨b, hb⟩ : ∃ b, (φ.val.app (op W')).hom b =
      T ((stackFiniteLocallyFree_etalePresheaf F'.carrier).map f.op m) := by
    refine @Submodule.span_induction
      ((structurePresheaf X'.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj (op W'))
      ((stackFiniteLocallyFree_etalePresheaf F'.carrier).obj (op W'))
      _ _ _
      { b | ∃ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
              (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
              (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W')),
            b = stackFiniteLocallyFree_etalePullbackSection g hX hX' M V s W' p }
      (fun y _ => ∃ b, (φ.val.app (op W')).hom b = T y)
      ?_ ?_ ?_ ?_ _ (h f hf)
    · rintro _ ⟨V, s, p, rfl⟩
      exact stackFiniteLocallyFree_etalePullbackComparison_exists_preimage g hX hX' M V s W' p
    · exact ⟨0, (map_zero _).trans (map_zero T).symm⟩
    · rintro y z _ _ ⟨b, hb⟩ ⟨c, hc⟩
      refine ⟨b + c, ?_⟩
      have hφadd : (φ.val.app (op W')).hom (b + c) =
          (φ.val.app (op W')).hom b + (φ.val.app (op W')).hom c :=
        map_add _ _ _
      rw [hφadd, hb, hc]
      exact (stackFiniteLocallyFree_toEtaleSection_add F' (op W') y z).symm
    · rintro r y _ ⟨b, hb⟩
      let θr := ((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app (op W')).hom r
      let r' := ((structureSheafComparison X').inv.hom.app (op W')).hom θr
      have hr' : ((structureSheafComparison X').hom.hom.app (op W')).hom r' =
          θr := by
        have h1 := congrArg
          (fun k : structureSheaf X'.toSchPseudofunctor ⟶
              structureSheaf X'.toSchPseudofunctor =>
            (k.hom.app (op W')).hom θr)
          (structureSheafComparison X').inv_hom_id
        exact h1
      refine ⟨r' • b, ?_⟩
      rw [map_smul]
      refine (congrArg (r' • ·) hb).trans ?_
      change ((structureSheafComparison X').hom.hom.app (op W')).hom r' •
          stackFiniteLocallyFree_toEtaleSection F' (op W') y = _
      rw [hr']
      exact (stackFiniteLocallyFree_toEtaleSection_smul F' (op W') r y).symm
  refine ⟨b, hb.trans ?_⟩
  rw [← hm]
  exact stackFiniteLocallyFree_toEtaleSection_naturality F' f.op m

/-- The small étale realization of a Cartesian pullback of a finite locally free
module is locally finitely generated: over every étale object of the source stack
there is a covering sieve on whose members finitely many sections generate the
sections over every further object, with scalars in the commutative structure
sheaf of the source. -/
private theorem stackFiniteLocallyFree_toEtale_pullback_locallyFinite {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (_hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X) :
    let N : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
    ∀ W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor,
      ∃ S ∈ etaleTopology X'.toSchPseudofunctor W,
        ∀ {W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W), S.arrows f →
          ∃ (n : ℕ) (s : Fin n → N.val.obj (op W')),
            ∀ {W'' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (k : W'' ⟶ W')
              (x : N.val.obj (op W'')),
              x ∈ Submodule.span
                ((TauCeti.SheafOfModules.ringCatSheaf
                  (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op W''))
                (Set.range fun i => (N.val.map k.op).hom (s i)) := by
  intro N W
  have hspan : ∀ {A B N₀ : Type (u + 1)} [Ring A] [Ring B] [AddCommMonoid N₀] [Module B N₀]
      (f : A →+* B) (hf : Function.Bijective f) (s : Set N₀) (x : N₀),
      x ∈ @Submodule.span A N₀ _ _ (Module.compHom N₀ f) s ↔
        x ∈ (Submodule.span B s : Set N₀) := by
    intro A B N₀ _ _ _ _ f hf s x
    constructor
    · intro hx
      refine @Submodule.span_induction A N₀ _ _ (Module.compHom N₀ f) s
        (fun y _ => y ∈ (Submodule.span B s : Set N₀)) ?_ ?_ ?_ ?_ x hx
      · intro y hy
        exact Submodule.subset_span hy
      · exact Submodule.zero_mem _
      · intro y z _ _ hy hz
        exact Submodule.add_mem _ hy hz
      · intro a y _ hy
        change f a • y ∈ (Submodule.span B s : Set N₀)
        exact Submodule.smul_mem _ (f a) hy
    · intro hx
      refine @Submodule.span_induction B N₀ _ _ (inferInstance : Module B N₀) s
        (fun y _ => y ∈ @Submodule.span A N₀ _ _ (Module.compHom N₀ f) s) ?_ ?_ ?_ ?_ x hx
      · intro y hy
        exact @Submodule.subset_span A N₀ _ _ (Module.compHom N₀ f) s y hy
      · exact @Submodule.zero_mem A N₀ _ _ (Module.compHom N₀ f)
          (@Submodule.span A N₀ _ _ (Module.compHom N₀ f) s)
      · intro y z _ _ hy hz
        exact @Submodule.add_mem A N₀ _ _ (Module.compHom N₀ f)
          (@Submodule.span A N₀ _ _ (Module.compHom N₀ f) s) y z hy hz
      · intro a y _ hy
        obtain ⟨r, rfl⟩ := hf.2 a
        exact @Submodule.smul_mem A N₀ _ _ (Module.compHom N₀ f)
          (@Submodule.span A N₀ _ _ (Module.compHom N₀ f) s) y r hy
  obtain ⟨S, hS, h⟩ := stackFiniteLocallyFree_toEtale_locallyGenerated hX'
    (stackFiniteLocallyFree_pullback g M) W
  refine ⟨S, hS, fun {W'} f hf => ?_⟩
  obtain ⟨n, s, hs⟩ := h f hf
  refine ⟨n, s, fun {W''} k z => ?_⟩
  have htr : ∀ z : (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback g M)).val.obj (op W''),
      z ∈ Submodule.span
        ((structureSheaf X'.toSchPseudofunctor).obj.obj (op W''))
        (Set.range fun i => ((stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback g M)).val.map k.op).hom (s i)) →
      z ∈ Submodule.span
        ((TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op W''))
        (M := N.val.obj (op W''))
        (Set.range fun i => (N.val.map k.op).hom (s i)) := by
    intro z hz
    let e := structureSheafComparison X'
    let A := (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X'.toSchPseudofunctor)).obj.obj (op W'')
    let B := (structureSheaf X'.toSchPseudofunctor).obj.obj (op W'')
    let N0 := (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback g M)).val.obj (op W'')
    let f : A ≃+* B := Iso.ringCatIsoToRingEquiv (asIso (e.hom.hom.app (op W'')))
    exact (hspan (A := A) (B := B) (N₀ := N0) (f : A →+* B) f.bijective
      (Set.range fun i => ((stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback g M)).val.map k.op).hom (s i)) z).2 hz
  exact htr z (hs k z)

/-- The étale pullback comparison is an epimorphism: it is locally surjective on
sections, and a morphism of sheaves of modules whose underlying sheaf morphism is
locally surjective is an epimorphism. -/
private theorem stackFiniteLocallyFree_etalePullbackComparison_epi {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X) :
    CategoryTheory.Epi (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) := by
  have hsurj := stackFiniteLocallyFree_etalePullbackComparison_locallySurjective g hX hX' M
  have hloc : CategoryTheory.Presheaf.IsLocallySurjective
      (etaleTopology X'.toSchPseudofunctor)
      (((SheafOfModules.toSheaf _).map
        (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).hom) := by
    refine ⟨fun {W} t => ?_⟩
    obtain ⟨S, hS, h⟩ := hsurj W t
    refine (etaleTopology X'.toSchPseudofunctor).transitive hS _ ?_
    intro W' f hf
    apply GrothendieckTopology.covering_of_eq_top
    apply top_unique
    intro W'' k _
    obtain ⟨m, hm⟩ := h (k ≫ f) (S.downward_closed hf k)
    exact ⟨m, hm⟩
  exact (SheafOfModules.isLocallySurjective_toSheaf_map_iff_epi _).1 hloc

/-- Transport of the étale pullback comparison isomorphism to the rational-section
pullback target: restriction of scalars along the inverse structure-sheaf
comparison of `X'` sends the comparison to a map whose codomain cancels back to
the small étale realization of the Cartesian pullback. -/
private theorem stackFiniteLocallyFree_toEtale_pullback_iso_of_comparison_isIso
    {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (h : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)) :
    Nonempty (rationalSectionPullbackTarget g hX' hX (stackFiniteLocallyFree_toEtale M) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M)) := by
  let e' := structureSheafComparison X'
  have hcancel : IsIso (sheafOfModules_restrictScalarsCancel e'.symm
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))) :=
    sheafOfModules_restrictScalarsCancel_isIso e'.symm _
  exact ⟨(SheafOfModules.restrictScalars e'.inv).mapIso
      (@asIso _ _ _ _ (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) h) ≪≫
    @asIso _ _ _ _ (sheafOfModules_restrictScalarsCancel e'.symm _) hcancel⟩

/-- Pulled-back frame sections are linearly independent over the global functions:
a vanishing finite combination over an étale object `U` has all coefficients zero,
by evaluating at every scheme point of `U` against the frame basis hypothesis. -/
private theorem stackFiniteLocallyFree_etalePullbackSection_independent
    {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ρ : ℕ)
    (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (hs : ∀ (j : V.V.obj.Elements) (x : X.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth V j),
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
          (M.carrier.val.obj (op x)),
        ∀ k, b k = (M.carrier.val.map φ.op).hom ((s k).1 j))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op U))
    (coeff : Fin ρ → globalFunctions U.V.obj)
    (hsum : (∑ k, coeff k •
      stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) = 0) :
    ∀ k, coeff k = 0 := by
  intro k
  classical
  let a : ∀ j : U.V.obj.Elements,
      (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) :=
    fun j => { base := 𝟙 j.1.unop
               fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
  have hbasic : ∀ (k' : Fin ρ) (j : U.V.obj.Elements),
      (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k') U p).1 j =
        M.carrier.val.presheaf.map (a j).op
          ((s k').1 ((NatTrans.mapElements p.1.hom).obj j)) :=
    fun k' j => stackFiniteLocallyFree_etalePullbackSection_apply g hX hX' M V (s k') U p j
  apply Subtype.ext
  funext j
  obtain ⟨b, hb⟩ := hs ((NatTrans.mapElements p.1.hom).obj j)
    ((Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j)) (a j)
  letI : Module Γ(j.1.unop, ⊤)
      (M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j)))) :=
    inferInstanceAs (Module ((TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
        (op ((Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j)))) _)
  letI : Module ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid)).obj.obj
        (op (etaleElemToCoGroth U j)))
      (M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j)))) :=
    inferInstanceAs (Module Γ(j.1.unop, ⊤)
      (M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j)))))
  letI : Module Γ(j.1.unop, ⊤)
      ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U).obj j) :=
    inferInstanceAs (Module Γ(j.1.unop, ⊤)
      (M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j)))))
  letI : Module ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid)).obj.obj
        (op (etaleElemToCoGroth U j)))
      ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U).obj j) :=
    inferInstanceAs (Module Γ(j.1.unop, ⊤)
      ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U).obj j))
  have hterm : ∀ k' : Fin ρ,
      (coeff k' • stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k') U p).1 j =
        (etaleGlobalEval U j (coeff k')) • b k' := by
    intro k'
    rw [Submodule.coe_smul]
    show (etaleGlobalEval U j (coeff k')) •
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k') U p).1 j =
      (etaleGlobalEval U j (coeff k')) • b k'
    rw [hbasic k' j, show (ConcreteCategory.hom
        (M.carrier.val.presheaf.map (a j).op))
        ((s k').1 ((NatTrans.mapElements p.1.hom).obj j)) = b k' from (hb k').symm]
    rfl
  have hval : (∑ k', (etaleGlobalEval U j (coeff k')) • b k') = 0 := by
    have h := congrArg
      (fun t : ModuleCat.sectionsSubmodule
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U) => t.1 j) hsum
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply] at h
    exact (Finset.sum_congr rfl fun k' _ => (hterm k').symm).trans h
  have hli := (linearIndependent_iff'.1 b.linearIndependent) Finset.univ
    (fun k' => etaleGlobalEval U j (coeff k')) hval k (Finset.mem_univ k)
  exact hli

/-- Transport of global-function coefficients to the commutative structure
sheaf of the source is bijective: the structure presheaf is already a sheaf,
so its sheafification unit is an isomorphism on sections, and the structure
sheaf comparison is an isomorphism. -/
private theorem stackFiniteLocallyFree_etalePullback_eta_bijective
    {X' : StackInGroupoids.{u}} (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) :
    Function.Bijective (fun c : globalFunctions U.V.obj =>
      ((structureSheafComparison X').inv.hom.app (op U)).hom
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op U)).hom c)) := by
  haveI : IsIso (toSheafify (etaleTopology X'.toSchPseudofunctor)
      (structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) :=
    CategoryTheory.isIso_toSheafify _ (structurePresheaf_isSheaf X')
  have h1 : Function.Bijective
      (((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app (op U)).hom) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have h2 : Function.Bijective
      (((structureSheafComparison X').inv.hom.app (op U)).hom) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  exact h2.comp h1

/-- The small étale realization of the zero compatible section is zero. -/
private theorem etalePullback_toEtaleSection_zero {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X)
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) :
    stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U) 0 =
      0 := by
  have h := stackFiniteLocallyFree_toEtaleSection_add
    (stackFiniteLocallyFree_pullback g M) (op U)
    (0 : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U))
    (0 : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U))
  simp only [add_zero] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

/-- The small étale realization preserves finite sums of compatible sections. -/
private theorem etalePullback_toEtaleSection_sum {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X)
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (ρ : ℕ) (t : Finset (Fin ρ))
    (f : Fin ρ → ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U)) :
    stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
        (∑ k ∈ t, f k) =
      ∑ k ∈ t, stackFiniteLocallyFree_toEtaleSection
        (stackFiniteLocallyFree_pullback g M) (op U) (f k) := by
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact etalePullback_toEtaleSection_zero g M U
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      stackFiniteLocallyFree_toEtaleSection_add, ih]

/-- The comparison sends a frame combination of basic pullback sections, with
global-function coefficients transported to the source ring, to the small étale
realization of the same combination of pulled-back compatible sections. -/
private theorem stackFiniteLocallyFree_etalePullbackComparison_frameCombo
    {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ρ : ℕ)
    (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op U))
    (C : Fin ρ → globalFunctions U.V.obj) :
    ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom
        (∑ k, (((structureSheafComparison X').inv.hom.app (op U)).hom
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op U)).hom (C k))) •
          stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V (s k) U p) =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
        (∑ k, C k • stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) := by
  have hsum : ∀ (t : Finset (Fin ρ))
      (f : Fin ρ → ModuleCat.sectionsSubmodule
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g M).carrier U)),
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
          (∑ k ∈ t, f k) =
        ∑ k ∈ t, stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_pullback g M) (op U) (f k) :=
    fun t f => etalePullback_toEtaleSection_sum g M U ρ t f
  have hterm : ∀ k : Fin ρ,
      (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom (C k))) •
        ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom
          (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V (s k) U p) =
        stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
          (C k • stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) := by
    intro k
    rw [stackFiniteLocallyFree_etalePullbackComparison_basic g hX hX' M V (s k) U p]
    have hr' : ((structureSheafComparison X').hom.hom.app (op U)).hom
        (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom (C k))) =
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op U)).hom (C k)) := by
      have h1 := congrArg
        (fun k' : structureSheaf X'.toSchPseudofunctor ⟶
            structureSheaf X'.toSchPseudofunctor =>
          (k'.hom.app (op U)).hom
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op U)).hom (C k)))
        (structureSheafComparison X').inv_hom_id
      exact h1
    change ((structureSheafComparison X').hom.hom.app (op U)).hom
        (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom (C k))) •
        stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
          (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) = _
    rw [hr']
    exact (stackFiniteLocallyFree_toEtaleSection_smul
      (stackFiniteLocallyFree_pullback g M) (op U) (C k)
      (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p)).symm
  refine Eq.trans (map_sum _ _ Finset.univ) ?_
  refine Eq.trans (Finset.sum_congr rfl fun k _ => map_smul
    ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom _ _) ?_
  refine Eq.trans (Finset.sum_congr rfl fun k _ => hterm k) ?_
  exact (hsum Finset.univ _).symm

/-- Every section of the module pullback lying in the span of the basic
pullback sections over `U` is a frame combination: global-function coefficients
exist whose transported frame combination is the section and whose image under
the comparison is the small étale realization of the same combination of
pulled-back compatible sections. -/
private theorem stackFiniteLocallyFree_etalePullbackComparison_span_rep
    {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ρ : ℕ)
    (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (hs : ∀ (j : V.V.obj.Elements) (x : X.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth V j),
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
          (M.carrier.val.obj (op x)),
        ∀ k, b k = (M.carrier.val.map φ.op).hom ((s k).1 j))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op U))
    (z : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op U))
    (hz : z ∈ (Stacks.SheafOfModules.spanSubmodule
      ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale M)))
      (fun W' => {b | ∃ (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
            (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V'))
            (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj W'),
          b = stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V' s'
            W'.unop p'})).obj (op U)) :
    ∃ C : Fin ρ → globalFunctions U.V.obj,
      z = ∑ k, (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom (C k))) •
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V (s k) U p ∧
      ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom z =
        stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
          (∑ k, C k • stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) := by
  have hηadd : ∀ a b : globalFunctions U.V.obj,
      (((structureSheafComparison X').inv.hom.app (op U)).hom
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op U)).hom (a + b))) =
        (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom a)) +
        (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom b)) := by
    intro a b
    exact (congrArg _ (map_add _ a b)).trans (map_add _ _ _)
  have hηmul : ∀ a b : globalFunctions U.V.obj,
      (((structureSheafComparison X').inv.hom.app (op U)).hom
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op U)).hom (a * b))) =
        (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom a)) *
        (((structureSheafComparison X').inv.hom.app (op U)).hom
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom b)) := by
    intro a b
    exact (congrArg _ (map_mul _ a b)).trans (map_mul _ _ _)
  have hηzero : (((structureSheafComparison X').inv.hom.app (op U)).hom
      (((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app (op U)).hom (0 : globalFunctions U.V.obj))) = 0 :=
    (congrArg (((structureSheafComparison X').inv.hom.app (op U)).hom)
      (map_zero (((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app (op U)).hom))).trans (map_zero _)
  refine Submodule.span_induction (p := fun z _ => ∃ C : Fin ρ → globalFunctions U.V.obj,
    z = ∑ k, (((structureSheafComparison X').inv.hom.app (op U)).hom
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op U)).hom (C k))) •
      stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V (s k) U p ∧
    ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom z =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) (op U)
        (∑ k, C k • stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p))
    ?_ ?_ ?_ ?_ hz
  · rintro z ⟨Z, gZ, b, hb, rfl⟩
    obtain ⟨V', s', p', rfl⟩ := hb
    have hmap : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale M))).val.map gZ
        (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V' s' Z.unop p') =
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V' s' U
          (((sectionPairFunctor g hX hX').obj V').obj.map gZ p') := by
      have habs : ∀ {Mvar : SheafOfModules.{u + 1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
          {P : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)}
          (η : P ⟶ ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
            Mvar).obj)
          {A B : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (φ : B ⟶ A)
          (h : η.app (op A) ≫
              (((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
                Mvar).obj).map φ.op =
            P.map φ.op ≫ η.app (op B))
          (p : P.obj (op A)),
          Mvar.val.map φ.op (η.app (op A) p) = η.app (op B) (P.map φ.op p) := by
        intro Mvar P η A B φ h p
        have h2 := ConcreteCategory.congr_hom h p
        simp only [types_comp_apply] at h2
        exact h2
      have hpoint := (congrArg
        (fun z => ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale M))).val.map gZ.unop.op z)
        (stackFiniteLocallyFree_etalePullbackBasicSection_eq_eval g hX hX' M V' s' Z.unop p')).trans
        ((habs (Mvar := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
              (stackFiniteLocallyFree_toEtale M)))
          (P := ((sectionPairFunctor g hX hX').obj V').obj)
          (stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans g hX hX' M V' s').hom gZ.unop
          (stackFiniteLocallyFree_etalePullbackBasicSection_restrict g hX hX' M gZ.unop V' s') p').trans
        (stackFiniteLocallyFree_etalePullbackBasicSection_eq_eval g hX hX' M V' s' U
          (((sectionPairFunctor g hX hX').obj V').obj.map gZ.unop.op p')).symm)
      simp only [Quiver.Hom.op_unop] at hpoint
      exact hpoint
    rw [hmap]
    obtain ⟨C, hC⟩ := stackFiniteLocallyFree_etalePullbackBasicSection_frameSpan
      g hX hX' M V ρ s hs U p V' s' (((sectionPairFunctor g hX hX').obj V').obj.map gZ p')
    refine ⟨C, hC, ?_⟩
    rw [hC]
    exact stackFiniteLocallyFree_etalePullbackComparison_frameCombo g hX hX' M V ρ s U p C
  · refine ⟨0, ?_, ?_⟩
    · simp [hηzero]
    · rw [map_zero]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      exact (etalePullback_toEtaleSection_zero g M U).symm
  · rintro z₁ z₂ _ _ ⟨C, hz₁, hφz₁⟩ ⟨C', hz₂, hφz₂⟩
    refine ⟨C + C', ?_, ?_⟩
    · rw [hz₁, hz₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, hηadd, add_smul]
    · refine Eq.trans (map_add _ _ _) ?_
      refine Eq.trans (congrArg₂ _ hφz₁ hφz₂) ?_
      refine Eq.trans (stackFiniteLocallyFree_toEtaleSection_add
        (stackFiniteLocallyFree_pullback g M) (op U) _ _).symm ?_
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]
  · rintro r z _ ⟨C, hz, hφz⟩
    obtain ⟨cr, hcr⟩ := (stackFiniteLocallyFree_etalePullback_eta_bijective U).2 r
    dsimp only at hcr
    refine ⟨fun k => cr * C k, ?_, ?_⟩
    · rw [hz, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, hηmul, hcr]
    · rw [map_smul, hφz]
      have hsumarg : (∑ k, (cr * C k) •
          stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) =
          cr • (∑ k, C k •
            stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_smul cr (C k) _
      rw [hsumarg, stackFiniteLocallyFree_toEtaleSection_smul]
      have hr' : ((structureSheafComparison X').hom.hom.app (op U)).hom r =
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op U)).hom cr) := by
        rw [← hcr]
        have h1 := congrArg
          (fun k' : structureSheaf X'.toSchPseudofunctor ⟶
              structureSheaf X'.toSchPseudofunctor =>
            (k'.hom.app (op U)).hom
              (((toSheafify (etaleTopology X'.toSchPseudofunctor)
                (structurePresheaf X'.toSchPseudofunctor ⋙
                  forget₂ CommRingCat RingCat)).app (op U)).hom cr))
          (structureSheafComparison X').inv_hom_id
        exact h1
      change ((structureSheafComparison X').hom.hom.app (op U)).hom r •
          stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M)
            (op U) (∑ k, C k •
              stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (s k) U p) = _
      rw [hr']

/-- The étale pullback comparison is an isomorphism for every morphism of Deligne–Mumford
stacks: the ordinary small étale module pullback of the small étale realization of a Cartesian
finite locally free module is isomorphic to the small étale realization of its Cartesian pullback. -/
theorem stackFiniteLocallyFree_etalePullbackComparison_iso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X) :
    IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) := by
    set P := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M)) with hP
    set T : ∀ W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ, Set (P.val.obj W') :=
      fun W' => {b | ∃ (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V'))
          (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj W'),
        b = stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V' s' W'.unop p'} with hT
    set L := Stacks.SheafOfModules.localSpan P T with hL
    have hιepi : CategoryTheory.Epi L.ι :=
      stackFiniteLocallyFree_etalePullback_basicSpan_localSpan_epi g hX hX' M
    have hψepi : CategoryTheory.Epi (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) := by
      haveI := hιepi
      haveI : CategoryTheory.Epi (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) :=
        stackFiniteLocallyFree_etalePullbackComparison_epi g hX hX' M
      exact CategoryTheory.epi_comp _ _
    have hlocinj : CategoryTheory.Presheaf.IsLocallyInjective (etaleTopology X'.toSchPseudofunctor)
        ((PresheafOfModules.toPresheaf _).map (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val) := by
      constructor
      intro W x y hxy
      change ((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app W).hom x = ((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app W).hom y at hxy
      obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hX.exists_etale_atlas
      obtain ⟨𝒱, h𝒱⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover
        (M.pullback (schemePointObject p₀)).obj).mp
        (M.pullback (schemePointObject p₀)).property
      have hframe : ∀ j : 𝒱.I₀, ∃ (ρ : ℕ)
          (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier
            (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j) (𝒱.map_prop j)))),
        ∀ (j' : (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j)
            (𝒱.map_prop j)).V.obj.Elements)
          (x : X.toSchPseudofunctor.CoGrothendieck)
          (φ : x ⟶ etaleElemToCoGroth
            (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j) (𝒱.map_prop j)) j'),
          ∃ b : Module.Basis (Fin ρ)
              ((TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
                  (op x))
              (M.carrier.val.obj (op x)),
            ∀ k, b k = (M.carrier.val.map φ.op).hom ((s k).1 j') := by
        intro j
        obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 j
        have hFI : Finite I := hI
        haveI : Fintype I := Fintype.ofFinite I
        let e' : ((FiniteLocallyFreeSheaf.pullback (𝒱.f j)).obj
            (M.pullback (schemePointObject p₀))).obj ≅
            (FiniteLocallyFreeSheaf.free (𝒱.X j) I).obj :=
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ e ≪≫
            (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)).symm
        exact ⟨Nat.card I, sections_from_frame M (Nat.card I) U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j)
          (𝒱.map_prop j) I hFI ((Fintype.equivFin I).trans
            (Equiv.cast (congrArg Fin (Nat.card_eq_fintype_card).symm)))
          ⟨ObjectProperty.isoMk _ e'⟩⟩
      choose ρ s hs using hframe
      have hCovers : (etaleTopology X.toSchPseudofunctor).CoversTop
          (fun j : ULift.{u + 1} 𝒱.I₀ => atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j.down)
            (𝒱.f j.down) (𝒱.map_prop j.down)) :=
        atlas_open_charts_coversTop hX U₀ p₀ hEt₀ hSurj₀ (ULift.{u + 1} 𝒱.I₀)
          (fun j => 𝒱.X j.down) (fun j => 𝒱.f j.down) (fun j => 𝒱.map_prop j.down)
          (fun t => by
            obtain ⟨j, w, hw⟩ := 𝒱.exists_eq t
            exact ⟨ULift.up j, w, hw⟩)
      have hCoversU : (etaleTopology X.toSchPseudofunctor).CoversTop
          (fun i : ULift.{u + 2} (ULift.{u + 1} 𝒱.I₀) =>
            atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
              (𝒱.map_prop i.down.down)) := by
        intro Z
        have h := hCovers Z
        convert h using 2
        ext Y f
        rw [Sieve.mem_ofObjects_iff, Sieve.mem_ofObjects_iff]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i.down, hi⟩
        · rintro ⟨j, hj⟩
          exact ⟨ULift.up j, hj⟩
      obtain ⟨S₁, hS₁, hSP⟩ := sectionPairCoverRefinementOfCover g hX hX'
        (ULift.{u + 2} (ULift.{u + 1} 𝒱.I₀))
        (fun i => atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
          (𝒱.map_prop i.down.down))
        hCoversU W.unop
      have key : ∀ {Â : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (q : Â ⟶ W.unop)
          (i : ULift.{u + 2} (ULift.{u + 1} 𝒱.I₀))
          (p₁ : ((sectionPairFunctor g hX hX').obj
            (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
              (𝒱.map_prop i.down.down))).obj.obj (op Â)),
          ∃ SÂ ∈ etaleTopology X'.toSchPseudofunctor Â,
            ∀ {U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (gÂ : U ⟶ Â),
              SÂ.arrows gÂ →
              L.toSheafOfModules.val.map (gÂ ≫ q).op x =
                L.toSheafOfModules.val.map (gÂ ≫ q).op y := by
        intro Â q i p₁
        set xÂ := L.toSheafOfModules.val.map q.op x with hxÂdef
        set yÂ := L.toSheafOfModules.val.map q.op y with hyÂdef
        have hsievex : Stacks.SheafOfModules.spanSieve P T xÂ.val ∈
            etaleTopology X'.toSchPseudofunctor Â :=
          (Stacks.SheafOfModules.mem_localSpan_iff _).1 xÂ.property
        have hsievey : Stacks.SheafOfModules.spanSieve P T yÂ.val ∈
            etaleTopology X'.toSchPseudofunctor Â :=
          (Stacks.SheafOfModules.mem_localSpan_iff _).1 yÂ.property
        refine ⟨Sieve.bind (Stacks.SheafOfModules.spanSieve P T xÂ.val).arrows
          (fun U gU _ => (Stacks.SheafOfModules.spanSieve P T yÂ.val).pullback gU),
          (etaleTopology X'.toSchPseudofunctor).bind_covering hsievex
            (fun U gU _ => (etaleTopology X'.toSchPseudofunctor).pullback_stable gU hsievey),
          ?_⟩
        intro U gÂ hgÂ
        obtain ⟨U₁, k, g₁, hg₁, hk, rfl⟩ := hgÂ
        set xU := L.toSheafOfModules.val.map ((k ≫ g₁) ≫ q).op x with hxUdef
        set yU := L.toSheafOfModules.val.map ((k ≫ g₁) ≫ q).op y with hyUdef
        have hxUspan : xU.val ∈ (Stacks.SheafOfModules.spanSubmodule P T).obj (op U) := by
          have h1 := (Stacks.SheafOfModules.spanSubmodule P T).map_mem k.op hg₁
          have hcomp : P.val.map ((k ≫ g₁) ≫ q).op x.val =
              (P.val.map k.op) ((P.val.map g₁.op) ((P.val.map q.op) x.val)) := by
            rw [op_comp, op_comp]
            exact (P.val.map_comp_apply q.op (g₁.op ≫ k.op) x.val).trans
              (P.val.map_comp_apply g₁.op k.op _)
          have hxUval : xU.val = P.val.map ((k ≫ g₁) ≫ q).op x.val := rfl
          rw [hxUval, hcomp]
          exact h1
        have hyUspan : yU.val ∈ (Stacks.SheafOfModules.spanSubmodule P T).obj (op U) := by
          have hk' : P.val.map (k ≫ g₁).op yÂ.val ∈
              (Stacks.SheafOfModules.spanSubmodule P T).obj (op U) := hk
          have hcomp : P.val.map ((k ≫ g₁) ≫ q).op y.val =
              (P.val.map (k ≫ g₁).op) ((P.val.map q.op) y.val) := by
            rw [op_comp]
            exact P.val.map_comp_apply q.op (k ≫ g₁).op y.val
          have hyUval : yU.val = P.val.map ((k ≫ g₁) ≫ q).op y.val := rfl
          rw [hyUval, hcomp]
          exact hk'
        set pU := ((sectionPairFunctor g hX hX').obj
          (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
            (𝒱.map_prop i.down.down))).obj.map (k ≫ g₁).op p₁ with hpUdef
        obtain ⟨Cx, hxeq, hφx⟩ := stackFiniteLocallyFree_etalePullbackComparison_span_rep
          g hX hX' M (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
            (𝒱.map_prop i.down.down)) (ρ i.down.down) (s i.down.down) (hs i.down.down)
          U pU xU.val hxUspan
        obtain ⟨Cy, hyeq, hφy⟩ := stackFiniteLocallyFree_etalePullbackComparison_span_rep
          g hX hX' M (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
            (𝒱.map_prop i.down.down)) (ρ i.down.down) (s i.down.down) (hs i.down.down)
          U pU yU.val hyUspan
        have hψU : ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom xU.val = ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom yU.val := by
          have hnat : ∀ z : L.toSheafOfModules.val.obj W,
              ((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom
                  (L.toSheafOfModules.val.map ((k ≫ g₁) ≫ q).op z) =
                (((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
                  (stackFiniteLocallyFree_toEtale
                    (stackFiniteLocallyFree_pullback g M))).val.map ((k ≫ g₁) ≫ q).op).hom
                  (((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app W).hom z) :=
            fun z => PresheafOfModules.naturality_apply (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val _ z
          have hψxU : ((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom xU =
              ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom xU.val := rfl
          have hψyU : ((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom yU =
              ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M).val.app (op U)).hom yU.val := rfl
          rw [← hψxU, ← hψyU, hxUdef, hyUdef, hnat x, hnat y]
          exact congrArg _ hxy
        rw [hφx, hφy] at hψU
        have hsum_eq := (stackFiniteLocallyFree_toEtaleSection_bijective
          (stackFiniteLocallyFree_pullback g M) (op U)).1 hψU
        have hcoeff : ∀ k, Cx k - Cy k = 0 := by
          have hzero : (∑ k, (Cx k - Cy k) •
              stackFiniteLocallyFree_etalePullbackSection g hX hX' M
                (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
                  (𝒱.map_prop i.down.down)) (s i.down.down k) U pU) = 0 := by
            have h1 : (∑ k, (Cx k - Cy k) •
                stackFiniteLocallyFree_etalePullbackSection g hX hX' M
                  (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
                    (𝒱.map_prop i.down.down)) (s i.down.down k) U pU) =
                (∑ k, Cx k • stackFiniteLocallyFree_etalePullbackSection g hX hX' M
                  (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
                    (𝒱.map_prop i.down.down)) (s i.down.down k) U pU) -
                (∑ k, Cy k • stackFiniteLocallyFree_etalePullbackSection g hX hX' M
                  (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
                    (𝒱.map_prop i.down.down)) (s i.down.down k) U pU) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => by module
            rw [h1, hsum_eq, sub_self]
          exact stackFiniteLocallyFree_etalePullbackSection_independent g hX hX' M
            (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
              (𝒱.map_prop i.down.down)) (ρ i.down.down) (s i.down.down) (hs i.down.down)
            U pU (fun k => Cx k - Cy k) hzero
        have hCxy : Cx = Cy := funext fun k => sub_eq_zero.1 (hcoeff k)
        apply Subtype.ext
        show xU.val = yU.val
        rw [hxeq, hyeq, hCxy]
      have key2 : ∀ {W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
          (f₁ : W' ⟶ W.unop), S₁.arrows f₁ →
          ∃ S' ∈ etaleTopology X'.toSchPseudofunctor W',
            ∀ {U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (g : U ⟶ W'),
              S'.arrows g →
              L.toSheafOfModules.val.map (g ≫ f₁).op x =
                L.toSheafOfModules.val.map (g ≫ f₁).op y := by
        intro W' f₁ hf₁
        obtain ⟨i₀, ⟨p₁₀⟩⟩ := hSP f₁ hf₁
        refine ⟨Sieve.bind (Sieve.generate (fun Z _ => IsAffineEtaleObject Z)).arrows
          (fun Â hÂ _ => (key (hÂ ≫ f₁) i₀ (((sectionPairFunctor g hX hX').obj (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i₀.down.down) (𝒱.f i₀.down.down) (𝒱.map_prop i₀.down.down))).obj.map hÂ.op p₁₀)).choose), ?_, ?_⟩
        · exact (etaleTopology X'.toSchPseudofunctor).bind_covering
            (affineEtale_coversByProperty X'.toSchPseudofunctor W')
            (fun Â hÂ _ => (key (hÂ ≫ f₁) i₀ (((sectionPairFunctor g hX hX').obj (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i₀.down.down) (𝒱.f i₀.down.down) (𝒱.map_prop i₀.down.down))).obj.map hÂ.op p₁₀)).choose_spec.1)
        · intro U g hg
          obtain ⟨Â, k, g', hg', hk, rfl⟩ := hg
          have h2 := (key (g' ≫ f₁) i₀ (((sectionPairFunctor g hX hX').obj (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i₀.down.down) (𝒱.f i₀.down.down) (𝒱.map_prop i₀.down.down))).obj.map g'.op p₁₀)).choose_spec.2 k hk
          rwa [← Category.assoc] at h2
      refine (etaleTopology X'.toSchPseudofunctor).superset_covering ?_
        ((etaleTopology X'.toSchPseudofunctor).bind_covering hS₁
          (fun W' f₁ hf₁ => (key2 f₁ hf₁).choose_spec.1))
      intro U f hf
      obtain ⟨W', f', f₁, hf₁, hf', rfl⟩ := hf
      exact (key2 f₁ hf₁).choose_spec.2 f' hf'
    have hψmono : CategoryTheory.Mono (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) := by
      have h1 : CategoryTheory.Sheaf.IsLocallyInjective
          ((SheafOfModules.toSheaf _).map (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)) := hlocinj
      exact (SheafOfModules.toSheaf _).mono_of_mono_map
        (CategoryTheory.Sheaf.mono_of_isLocallyInjective _)
    have hψiso : IsIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) := by
      have hlocS : CategoryTheory.Sheaf.IsLocallySurjective
          ((SheafOfModules.toSheaf _).map (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)) :=
        (SheafOfModules.isLocallySurjective_toSheaf_map_iff_epi _).2 hψepi
      have hlocI : CategoryTheory.Sheaf.IsLocallyInjective
          ((SheafOfModules.toSheaf _).map (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)) := hlocinj
      have h3 : IsIso ((SheafOfModules.toSheaf _).map (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)) :=
        (CategoryTheory.Sheaf.isLocallyBijective_iff_isIso _).1 ⟨hlocI, hlocS⟩
      exact isIso_of_reflects_iso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)
        (SheafOfModules.toSheaf _)
    have hιiso : IsIso L.ι := by
      haveI := hψiso
      refine ⟨⟨stackFiniteLocallyFree_etalePullbackComparison g hX hX' M ≫ (asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).inv, ?_, ?_⟩⟩
      · rw [← Category.assoc]
        show ((asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).hom ≫ (asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).inv) = 𝟙 _
        exact Iso.hom_inv_id _
      · haveI := hιepi
        refine (CategoryTheory.cancel_epi L.ι).1 ?_
        calc L.ι ≫ ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' M ≫ (asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).inv) ≫ L.ι)
            = ((L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) ≫ (asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).inv) ≫ L.ι := by
              simp only [Category.assoc]
          _ = L.ι ≫ 𝟙 _ := by
              show ((asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).hom ≫ (asIso (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)).inv) ≫ L.ι = L.ι ≫ 𝟙 _
              rw [Iso.hom_inv_id, Category.id_comp, Category.comp_id]
    haveI := hιiso
    have hφeq : (asIso L.ι).inv ≫ (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M) =
        stackFiniteLocallyFree_etalePullbackComparison g hX hX' M := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)) (Iso.inv_hom_id (asIso L.ι))).trans (Category.id_comp (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M))
    haveI := hψiso
    show IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)
    exact hφeq ▸ (inferInstance : IsIso ((asIso L.ι).inv ≫ (L.ι ≫ stackFiniteLocallyFree_etalePullbackComparison g hX hX' M)))

/-- The étale module pullback along a morphism of Deligne–Mumford stacks of the
small étale realization of a Cartesian finite locally free module is isomorphic
to the small étale realization of its Cartesian pullback. -/
@[blueprint "stackFiniteLocallyFree_toEtale_pullback_iso"]
theorem stackFiniteLocallyFree_toEtale_pullback_iso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X) :
    Nonempty (rationalSectionPullbackTarget g hX' hX (stackFiniteLocallyFree_toEtale M) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M)) :=
  stackFiniteLocallyFree_toEtale_pullback_iso_of_comparison_isIso g hX hX' M
    (stackFiniteLocallyFree_etalePullbackComparison_iso g hX hX' M)

end HodgeAtoms.Stack
