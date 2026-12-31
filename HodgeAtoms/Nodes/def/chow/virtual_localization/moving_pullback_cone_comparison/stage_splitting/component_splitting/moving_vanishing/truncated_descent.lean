module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.functoriality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.homology_compare.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance] dmModulePullback_additive

local notation "τ" Z:max =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)
local notation "τπ" Z:max =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGEπ (-1)

/-- Restricting the descent isomorphisms along a map of action squares preserves the equivariance
of a morphism to a truncated complex. -/
theorem dmTruncatedPullback_restrictedDescent_natural
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    {E L : DerivedCategory (DifferentialStackModules X)} (φ : E ⟶ (τ X).obj L)
    (oE : (dmStackDerivedPullback p hX hTX).obj E ≅ (dmStackDerivedPullback a hX hTX).obj E)
    (oL : (dmStackDerivedPullback p hX hTX).obj L ≅ (dmStackDerivedPullback a hX hTX).obj L)
    (hφ : dmTruncatedPullback p hX hTX φ ≫ (τ TX).map oL.hom =
      oE.hom ≫ dmTruncatedPullback a hX hTX φ) :
    dmTruncatedPullback p' hF hTF (dmTruncatedPullback i hX hF φ) ≫
        (τ TF).map (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF L oL).hom =
      (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF E oE).hom ≫
        dmTruncatedPullback a' hF hTF (dmTruncatedPullback i hX hF φ) := by
  have side : ∀ (q' : StackInGroupoids.Hom TF F) (q : StackInGroupoids.Hom TX X)
      (c : (q' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ q),
      (dmDerivedPullbackSquareOfTwoCell i q' q h c hX hF hTX hTF).hom.app E ≫
          dmTruncatedPullback h hTX hTF (dmTruncatedPullback q hX hTX φ) =
        dmTruncatedPullback q' hF hTF (dmTruncatedPullback i hX hF φ) ≫
          (τ TF).map ((dmDerivedPullbackSquareOfTwoCell i q' q h c hX hF hTX hTF).hom.app L) := by
    intro q' q c
    have h1 := dmTruncatedPullback_comp_pullback q h (h.vcomp q) hX hTX hTF
      ((dmEtaleDerivedTwoMorphism hX hTF c).symm.hom ≫ (dmDerivedPullbackCompIso i q' hX hF hTF).hom ≫
        (dmDerivedPullbackSquareOfTwoCell i q' q h c hX hF hTX hTF).hom) φ
    have h2 := dmTruncatedPullback_comp_pullback i q' (h.vcomp q) hX hF hTF
      ((dmEtaleDerivedTwoMorphism hX hTF c).symm.hom ≫ (dmDerivedPullbackCompIso i q' hX hF hTF).hom) φ
    simp only [NatTrans.comp_app, Functor.map_comp] at h1 h2
    refine (cancel_epi (((dmEtaleDerivedTwoMorphism hX hTF c).symm.hom.app E) ≫
      (dmDerivedPullbackCompIso i q' hX hF hTF).hom.app E)).mp ?_
    refine Eq.trans ?_ (((congrArg (· ≫ (τ TF).map
      ((dmDerivedPullbackSquareOfTwoCell i q' q h c hX hF hTX hTF).hom.app L)) h2)).symm.trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ (h1.trans ?_)
    · simp only [Category.assoc]
    · simp only [Category.assoc]
  have hp := side p' p before
  have ha := side a' a after
  have mid := congrArg (dmTruncatedPullback h hTX hTF) hφ
  rw [dmTruncatedPullback_comp_map, dmTruncatedPullback_comp_left] at mid
  rw [fixedObstructionDescentIso_def, fixedObstructionDescentIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  have ha' : (dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).inv.app E ≫
        dmTruncatedPullback a' hF hTF (dmTruncatedPullback i hX hF φ) =
      dmTruncatedPullback h hTX hTF (dmTruncatedPullback a hX hTX φ) ≫
        (τ TF).map ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).inv.app L) := by
    refine (Iso.inv_comp_eq
      ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).app E)).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine (Iso.eq_comp_inv ((τ TF).mapIso
      ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).app L))).mpr ?_
    exact ha.symm
  rw [ha', ← reassoc_of% hp, reassoc_of% mid]

/-- The derived pullback along a map with exact pullback of modules preserves lower bounds for the
cohomology of a complex. -/
theorem dmStackDerivedPullback_isGE_of_exact {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hl : PreservesFiniteLimits (dmModulePullback p hX hY))
    (hr : PreservesFiniteColimits (dmModulePullback p hX hY))
    (N : DerivedCategory (DifferentialStackModules X)) (n : ℤ)
    (hN : DerivedCategory.TStructure.t.IsGE N n) :
    DerivedCategory.TStructure.t.IsGE ((dmStackDerivedPullback p hX hY).obj N) n := by
  refine (DerivedCategory.isGE_iff _ n).mpr fun i hi => ?_
  obtain ⟨e⟩ := dmDerivedPullback_homologyIso p hX hY hl hr i
  exact ((dmModulePullback p hX hY).map_isZero ((DerivedCategory.isGE_iff N n).mp hN i hi)).of_iso
    (e.app N).symm

/-- An endomorphism of the pullback of a complex along a map with exact pullback of modules fixes
the pullback of a morphism to a truncated complex if it fixes its truncated pullback. -/
theorem comp_map_eq_of_comp_dmTruncatedPullback_eq {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hl : PreservesFiniteLimits (dmModulePullback p hX hY))
    (hr : PreservesFiniteColimits (dmModulePullback p hX hY))
    {K M : DerivedCategory (DifferentialStackModules X)} (c : K ⟶ (τ X).obj M)
    (s : (dmStackDerivedPullback p hX hY).obj K ⟶ (dmStackDerivedPullback p hX hY).obj K)
    (h : s ≫ dmTruncatedPullback p hX hY c = dmTruncatedPullback p hX hY c) :
    s ≫ (dmStackDerivedPullback p hX hY).map c = (dmStackDerivedPullback p hX hY).map c := by
  have hge := dmStackDerivedPullback_isGE_of_exact p hX hY hl hr ((τ X).obj M) (-1) inferInstance
  have hiso := (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app (-1)
    ((dmStackDerivedPullback p hX hY).obj ((τ X).obj M))).mp hge
  refine (cancel_mono ((τπ Y).app ((dmStackDerivedPullback p hX hY).obj ((τ X).obj M)))).mp ?_
  have h1 := dmTruncatedPullback_comp_map_truncGEπ p hX hY c
  rw [Category.assoc, ← h1, ← Category.assoc, h]

/-- The composite of an equivariant morphism to a truncated complex with the truncation of an
equivariant morphism to a complex with trivial linearization is invariant. -/
theorem truncated_invariant_composite
    {F Y : StackInGroupoids.{u}} (hF : IsDeligneMumford F) (hY : IsDeligneMumford Y)
    (a p : StackInGroupoids.Hom Y F) (ha : a = p)
    (hl : PreservesFiniteLimits (dmModulePullback p hF hY))
    (hr : PreservesFiniteColimits (dmModulePullback p hF hY))
    {K L M : DerivedCategory (DifferentialStackModules F)}
    (φ : K ⟶ (τ F).obj L) (δ : L ⟶ M)
    (s : (dmStackDerivedPullback p hF hY).obj K ≅ (dmStackDerivedPullback a hF hY).obj K)
    (o : (dmStackDerivedPullback p hF hY).obj L ≅ (dmStackDerivedPullback a hF hY).obj L)
    (v : (dmStackDerivedPullback p hF hY).obj M ≅ (dmStackDerivedPullback a hF hY).obj M)
    (hφ : dmTruncatedPullback p hF hY φ ≫ (τ Y).map o.hom =
      s.hom ≫ dmTruncatedPullback a hF hY φ)
    (hδ : o.hom ≫ (dmStackDerivedPullback a hF hY).map δ =
      (dmStackDerivedPullback p hF hY).map δ ≫ v.hom)
    (hv : v ≪≫ dmStackDerivedPullbackEqualityAppIso a p ha hF hY M = Iso.refl _) :
    (s ≪≫ dmStackDerivedPullbackEqualityAppIso a p ha hF hY K).hom ≫
        (dmStackDerivedPullback p hF hY).map (φ ≫ (τ F).map δ) =
      (dmStackDerivedPullback p hF hY).map (φ ≫ (τ F).map δ) := by
  subst ha
  have hv' : v.hom = 𝟙 _ := by
    have h1 := congrArg Iso.hom hv
    rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.trans_refl] at h1
    exact h1
  rw [hv', Category.comp_id] at hδ
  rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.trans_refl]
  refine comp_map_eq_of_comp_dmTruncatedPullback_eq _ hF hY hl hr _ _ ?_
  rw [dmTruncatedPullback_comp_map, ← Category.assoc, ← hφ, Category.assoc, ← Functor.map_comp, hδ]

end HodgeAtoms
