module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# The stabilizer-preserving locus, characterised on U0 (Stacks 0DUA)

Step of `finite_inertia_slice_stabilizer_locus_open`: for a representable, etale
`f0 : W0 ⟶ X` with `X` of finite inertia and any morphism `a0 : h_U0 ⟶ W0`, the
stabilizer-preserving locus of Stacks Lemma 101.45.4 (Tag 0DUA) pulls back along
`a0` to an open subscheme `U` of `U0`, characterised by: a map `u : T ⟶ U0`
factors through `U` if and only if `f0` induces a bijection on automorphism
groups of the object of `W0` over `T` obtained from `u` via `a0`, after every
base change `S ⟶ T`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A presheaf-finite Isom space is represented by a scheme finite over the base. -/
private theorem exists_finiteScheme_isomSpace {Y : StackInGroupoids.{u}} {S : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack S) Y} (R : SpaceRep a a)
    (hfin : MorphismProperty.presheaf @IsFinite R.isomToBase) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ S), IsFinite f ∧
      ∃ ε : yoneda.obj Z ≅ R.isomSpace, ε.hom ≫ R.isomToBase = yoneda.map f := by
  classical
  obtain ⟨Z, f, fst, hpb⟩ := hfin.rep (𝟙 (yoneda.obj S))
  have hfinf : IsFinite f := hfin.property (𝟙 (yoneda.obj S)) fst f hpb
  have hid : CategoryTheory.IsPullback (𝟙 R.isomSpace) R.isomToBase R.isomToBase
      (𝟙 (yoneda.obj S)) :=
    CategoryTheory.IsPullback.of_id_fst
  refine ⟨Z, f, hfinf, hpb.isoIsPullback _ _ hid, ?_⟩
  have h1 : (hpb.isoIsPullback _ _ hid).hom ≫ (𝟙 R.isomSpace) = fst :=
    hpb.isoIsPullback_hom_fst _ _ hid
  rw [CategoryTheory.Category.comp_id] at h1
  rw [h1]
  have hw := hpb.w
  rwa [CategoryTheory.Category.comp_id] at hw

/-- The relation map of an etale presentation chart to the fibre square over the base is an
open immersion: it is etale by cancellation along the second projection (its composite is the
second projection of the relation scheme, which is etale), and a monomorphism because the
relation scheme is the self-pullback of the atlas. -/
private theorem exists_relMap_isOpenImmersion {F : SchemePresheaf.{u}} (π : EtalePresentation F)
    {T : Scheme.{u}} (r : π.U ⟶ T) [Etale r]
    (hcompat : π.isEtaleAtlas.relativelyRepresentable.fst' π.a ≫ r =
      π.isEtaleAtlas.relativelyRepresentable.snd π.a ≫ r) :
    ∃ ψ : π.isEtaleAtlas.relativelyRepresentable.pullback π.a ⟶
        CategoryTheory.Limits.pullback r r,
      ψ ≫ CategoryTheory.Limits.pullback.fst r r =
        π.isEtaleAtlas.relativelyRepresentable.fst' π.a ∧
      ψ ≫ CategoryTheory.Limits.pullback.snd r r =
        π.isEtaleAtlas.relativelyRepresentable.snd π.a ∧
      IsOpenImmersion ψ := by
  classical
  refine ⟨CategoryTheory.Limits.pullback.lift (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) (π.isEtaleAtlas.relativelyRepresentable.snd (π.a)) hcompat,
    CategoryTheory.Limits.pullback.lift_fst _ _ _,
    CategoryTheory.Limits.pullback.lift_snd _ _ _, ?_⟩
  set ψ : π.isEtaleAtlas.relativelyRepresentable.pullback π.a ⟶
      CategoryTheory.Limits.pullback r r :=
    CategoryTheory.Limits.pullback.lift (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) (π.isEtaleAtlas.relativelyRepresentable.snd (π.a)) hcompat with hψdef
  have hψfst : ψ ≫ CategoryTheory.Limits.pullback.fst r r =
      π.isEtaleAtlas.relativelyRepresentable.fst' π.a :=
    CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hψsnd : ψ ≫ CategoryTheory.Limits.pullback.snd r r =
      π.isEtaleAtlas.relativelyRepresentable.snd π.a :=
    CategoryTheory.Limits.pullback.lift_snd _ _ _
  haveI : Etale (π.isEtaleAtlas.relativelyRepresentable.snd π.a) :=
    π.isEtaleAtlas.etale_snd π.a
  haveI : Etale (ψ ≫ CategoryTheory.Limits.pullback.snd r r) := by
    rw [hψsnd]
    infer_instance
  haveI : Etale ψ :=
    AlgebraicGeometry.Etale.of_comp ψ (CategoryTheory.Limits.pullback.snd r r)
  haveI : Mono ψ := by
    constructor
    intro Z a b hab
    have h1 : a ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a =
        b ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a := by
      have hh := congrArg (· ≫ CategoryTheory.Limits.pullback.fst r r) hab
      simpa only [CategoryTheory.Category.assoc, hψfst] using hh
    have h2 : a ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a =
        b ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a := by
      have hh := congrArg (· ≫ CategoryTheory.Limits.pullback.snd r r) hab
      simpa only [CategoryTheory.Category.assoc, hψsnd] using hh
    apply yoneda.map_injective
    apply (π.isEtaleAtlas.relativelyRepresentable.isPullback' π.a).hom_ext
    · rw [← Functor.map_comp, ← Functor.map_comp, h1]
    · rw [← Functor.map_comp, ← Functor.map_comp, h2]
  have hui : AlgebraicGeometry.UniversallyInjective ψ :=
    (AlgebraicGeometry.FormallyUnramified.mono_iff_universallyInjective ψ).mp inferInstance
  exact (AlgebraicGeometry.isOpenImmersion_iff_etale_and_universallyInjective ψ).mpr
    ⟨inferInstance, hui⟩

/-- The diagonal of the structure map of a representation of a representable etale morphism
is an open immersion of presheaves. -/
private theorem diagonal_toBase_isOpenImmersion {W X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (f0 : StackInGroupoids.Hom W X) (t : StackInGroupoids.Hom (schemeStack T) X)
    (R : SpaceRep f0 t) (hR : HoldsViaSome @Etale R.toBase) :
    (@IsOpenImmersion).presheaf (CategoryTheory.Limits.pullback.diagonal R.toBase) := by
  classical
  refine MorphismProperty.relative.of_exists (fun {B} g => ?_)
  -- The two components of the test point `g`, and the equalizer scheme for them.
  set s1 : yoneda.obj B ⟶ R.space :=
    g ≫ CategoryTheory.Limits.pullback.fst R.toBase R.toBase with hs1def
  set s2 : yoneda.obj B ⟶ R.space :=
    g ≫ CategoryTheory.Limits.pullback.snd R.toBase R.toBase with hs2def
  have h12 : s1 ≫ R.toBase = s2 ≫ R.toBase := by
    rw [hs1def, hs2def, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
      CategoryTheory.Limits.pullback.condition]
  obtain ⟨Z, sndZ, fstZ, hpbZ⟩ :=
    (TauCeti.AlgebraicGeometry.Spaces.representableDiagonal_iff_diag.mp
      R.isAlgebraicSpace.representableDiagonal)
      (CategoryTheory.Limits.prod.lift s1 s2)
  have hpbΔ : CategoryTheory.IsPullback fstZ (yoneda.map sndZ)
      (CategoryTheory.Limits.pullback.diagonal R.toBase) g := by
    refine CategoryTheory.IsPullback.of_isLimit
      (CategoryTheory.Limits.PullbackCone.isLimitAux'
        (CategoryTheory.Limits.PullbackCone.mk fstZ (yoneda.map sndZ) ?_) (fun s => ?_))
    · apply CategoryTheory.Limits.pullback.hom_ext
      · have hh := congrArg (· ≫ CategoryTheory.Limits.prod.fst) hpbZ.w
        simpa only [CategoryTheory.Category.assoc,           CategoryTheory.Limits.prod.lift_fst, CategoryTheory.Limits.pullback.diagonal_fst,
          CategoryTheory.Category.comp_id, hs1def] using hh
      · have hh := congrArg (· ≫ CategoryTheory.Limits.prod.snd) hpbZ.w
        simpa only [CategoryTheory.Category.assoc,           CategoryTheory.Limits.prod.lift_snd, CategoryTheory.Limits.pullback.diagonal_snd,
          CategoryTheory.Category.comp_id, hs2def] using hh
    · have hs1 : s.fst = s.snd ≫ s1 := by
        have hh := congrArg (· ≫ CategoryTheory.Limits.pullback.fst R.toBase R.toBase)
          s.condition
        simpa only [CategoryTheory.Category.assoc,
          CategoryTheory.Limits.pullback.diagonal_fst, CategoryTheory.Category.comp_id,
          hs1def] using hh
      have hs2 : s.fst = s.snd ≫ s2 := by
        have hh := congrArg (· ≫ CategoryTheory.Limits.pullback.snd R.toBase R.toBase)
          s.condition
        simpa only [CategoryTheory.Category.assoc,
          CategoryTheory.Limits.pullback.diagonal_snd, CategoryTheory.Category.comp_id,
          hs2def] using hh
      have hdiag : s.fst ≫ CategoryTheory.Limits.diag R.space =
          s.snd ≫ CategoryTheory.Limits.prod.lift s1 s2 := by
        apply CategoryTheory.Limits.prod.hom_ext
        · simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_fst,
            CategoryTheory.Limits.prod.lift_snd, CategoryTheory.Category.comp_id, hs1]
        · simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_fst,
            CategoryTheory.Limits.prod.lift_snd, CategoryTheory.Category.comp_id, hs2]
      refine ⟨hpbZ.lift s.fst s.snd hdiag, hpbZ.lift_fst _ _ _, hpbZ.lift_snd _ _ _, ?_⟩
      intro l hl1 hl2
      apply hpbZ.hom_ext
      · exact hl1.trans (hpbZ.lift_fst _ _ _).symm
      · exact hl2.trans (hpbZ.lift_snd _ _ _).symm
  refine ⟨Z, fstZ, sndZ, hpbΔ, ?_⟩
  -- The etale presentation of `R.space` witnessing `hR`, and its chart maps.
  obtain ⟨π, hπet⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  set p : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hpdef
  have hp_eq : π.a ≫ R.toBase = yoneda.map p := (yoneda.map_preimage _).symm
  haveI : Etale p := hπet
  set σ1 : B ⟶ T := yoneda.preimage (s1 ≫ R.toBase) with hσ1def
  set σ2 : B ⟶ T := yoneda.preimage (s2 ≫ R.toBase) with hσ2def
  have hσ : σ1 = σ2 := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_preimage]
    exact h12
  -- Atlas pullbacks of `s1` and `s2` along `π.a`.
  set B1 : Scheme.{u} := π.isEtaleAtlas.relativelyRepresentable.pullback s1 with hB1def
  set p1 : B1 ⟶ B := π.isEtaleAtlas.relativelyRepresentable.snd s1 with hp1def
  set q1hom : yoneda.obj B1 ⟶ yoneda.obj π.U :=
    π.isEtaleAtlas.relativelyRepresentable.fst s1 with hq1def
  have hpb1 := π.isEtaleAtlas.relativelyRepresentable.isPullback s1
  haveI : Etale p1 := π.isEtaleAtlas.etale_snd s1
  haveI : Surjective p1 := π.isEtaleAtlas.surjective_snd s1
  set q1 : B1 ⟶ π.U := yoneda.preimage q1hom with hq1sdef
  have hq1hom : yoneda.map q1 = q1hom := yoneda.map_preimage _
  have hq1 : yoneda.map q1 ≫ π.a = yoneda.map p1 ≫ s1 := by
    rw [hq1hom]
    exact hpb1.w
  have hq1p : q1 ≫ p = p1 ≫ σ1 := by
    apply yoneda.map_injective
    calc yoneda.map (q1 ≫ p) = yoneda.map q1 ≫ (π.a ≫ R.toBase) := by
          rw [Functor.map_comp, ← hp_eq]
      _ = yoneda.map p1 ≫ (s1 ≫ R.toBase) := by
          rw [← CategoryTheory.Category.assoc, hq1, CategoryTheory.Category.assoc]
      _ = yoneda.map (p1 ≫ σ1) := by
          rw [Functor.map_comp, yoneda.map_preimage]
  set B2 : Scheme.{u} := π.isEtaleAtlas.relativelyRepresentable.pullback s2 with hB2def
  set p2 : B2 ⟶ B := π.isEtaleAtlas.relativelyRepresentable.snd s2 with hp2def
  set q2hom : yoneda.obj B2 ⟶ yoneda.obj π.U :=
    π.isEtaleAtlas.relativelyRepresentable.fst s2 with hq2def
  have hpb2 := π.isEtaleAtlas.relativelyRepresentable.isPullback s2
  haveI : Etale p2 := π.isEtaleAtlas.etale_snd s2
  haveI : Surjective p2 := π.isEtaleAtlas.surjective_snd s2
  set q2 : B2 ⟶ π.U := yoneda.preimage q2hom with hq2sdef
  have hq2hom : yoneda.map q2 = q2hom := yoneda.map_preimage _
  have hq2 : yoneda.map q2 ≫ π.a = yoneda.map p2 ≫ s2 := by
    rw [hq2hom]
    exact hpb2.w
  have hq2p : q2 ≫ p = p2 ≫ σ2 := by
    apply yoneda.map_injective
    calc yoneda.map (q2 ≫ p) = yoneda.map q2 ≫ (π.a ≫ R.toBase) := by
          rw [Functor.map_comp, ← hp_eq]
      _ = yoneda.map p2 ≫ (s2 ≫ R.toBase) := by
          rw [← CategoryTheory.Category.assoc, hq2, CategoryTheory.Category.assoc]
      _ = yoneda.map (p2 ≫ σ2) := by
          rw [Functor.map_comp, yoneda.map_preimage]
  -- The common etale cover `B'` of `B`, and the pair of chart points over it.
  set B' : Scheme.{u} := CategoryTheory.Limits.pullback p1 p2 with hB'def
  set ρ1 : B' ⟶ B1 := CategoryTheory.Limits.pullback.fst p1 p2 with hρ1def
  set ρ2 : B' ⟶ B2 := CategoryTheory.Limits.pullback.snd p1 p2 with hρ2def
  set ρB : B' ⟶ B := ρ1 ≫ p1 with hρBdef
  haveI : Etale ρ1 := inferInstance
  haveI : Surjective ρ1 := inferInstance
  haveI : Etale ρ2 := inferInstance
  haveI : Surjective ρ2 := inferInstance
  haveI : Etale ρB := inferInstance
  haveI : Surjective ρB := inferInstance
  have hρB2 : ρ2 ≫ p2 = ρB := CategoryTheory.Limits.pullback.condition.symm
  have hpaircompat : (ρ1 ≫ q1) ≫ p = (ρ2 ≫ q2) ≫ p := by
    calc (ρ1 ≫ q1) ≫ p = ρB ≫ σ2 := by
          rw [CategoryTheory.Category.assoc, hq1p, hσ, ← CategoryTheory.Category.assoc,
            ← hρBdef]
      _ = (ρ2 ≫ q2) ≫ p := by
          rw [CategoryTheory.Category.assoc ρ2 q2 p, hq2p,
            ← CategoryTheory.Category.assoc ρ2 p2 σ2, hρB2]
  set pairQ : B' ⟶ CategoryTheory.Limits.pullback p p :=
    CategoryTheory.Limits.pullback.lift (ρ1 ≫ q1) (ρ2 ≫ q2) hpaircompat with hpairdef
  have hpair1 : pairQ ≫ CategoryTheory.Limits.pullback.fst p p = ρ1 ≫ q1 :=
    CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hpair2 : pairQ ≫ CategoryTheory.Limits.pullback.snd p p = ρ2 ≫ q2 :=
    CategoryTheory.Limits.pullback.lift_snd _ _ _
  -- The relation map `ψ` for the chart `π` over the base `T`.
  have hcompatp : π.isEtaleAtlas.relativelyRepresentable.fst' (π.a) ≫ p =
      π.isEtaleAtlas.relativelyRepresentable.snd (π.a) ≫ p := by
    apply yoneda.map_injective
    calc yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a) ≫ p) =
        π.isEtaleAtlas.relativelyRepresentable.fst (π.a) ≫ (π.a ≫ R.toBase) := by
          rw [Functor.map_comp, ← hp_eq,
            π.isEtaleAtlas.relativelyRepresentable.map_fst' (π.a)]
      _ = yoneda.map (π.isEtaleAtlas.relativelyRepresentable.snd (π.a)) ≫ (π.a ≫ R.toBase) := by
          rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
            π.isEtaleAtlas.relativelyRepresentable.w (π.a)]
      _ = yoneda.map (π.isEtaleAtlas.relativelyRepresentable.snd (π.a) ≫ p) := by
          rw [Functor.map_comp, ← hp_eq]
  obtain ⟨ψ, hψ1, hψ2, hψopen⟩ := exists_relMap_isOpenImmersion π p hcompatp
  haveI : IsOpenImmersion ψ := hψopen
  -- The pullback of `ψ` along `pairQ` is the base change of `Z` to `B'`.
  set E' : Scheme.{u} := CategoryTheory.Limits.pullback ψ pairQ with hE'def
  haveI : IsOpenImmersion (CategoryTheory.Limits.pullback.snd ψ pairQ) := inferInstance
  set eRel : yoneda.obj (π.isEtaleAtlas.relativelyRepresentable.pullback (π.a)) ≅
      CategoryTheory.Limits.pullback π.a π.a :=
    (π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback _ _
      (CategoryTheory.IsPullback.of_hasPullback π.a π.a) with heReldef
  have hτcompat : CategoryTheory.Limits.pullback.fst π.a π.a ≫ yoneda.map p =
      CategoryTheory.Limits.pullback.snd π.a π.a ≫ yoneda.map p := by
    rw [← hp_eq, ← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
      CategoryTheory.Limits.pullback.condition]
  have hτfst : CategoryTheory.Limits.pullback.lift
        (CategoryTheory.Limits.pullback.fst π.a π.a)
        (CategoryTheory.Limits.pullback.snd π.a π.a) hτcompat ≫
      (CategoryTheory.Limits.pullback.fst (yoneda.map p) (yoneda.map p) ≫ π.a) =
      CategoryTheory.Limits.pullback.fst π.a π.a ≫ π.a := by
    rw [← CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_fst]
  have hτsnd : CategoryTheory.Limits.pullback.lift
        (CategoryTheory.Limits.pullback.fst π.a π.a)
        (CategoryTheory.Limits.pullback.snd π.a π.a) hτcompat ≫
      (CategoryTheory.Limits.pullback.snd (yoneda.map p) (yoneda.map p) ≫ π.a) =
      CategoryTheory.Limits.pullback.snd π.a π.a ≫ π.a := by
    rw [← CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_snd]
  have heRelhomfst : eRel.hom ≫ (CategoryTheory.Limits.pullback.fst π.a π.a ≫ π.a) =
      yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) ≫ π.a := by
    rw [← CategoryTheory.Category.assoc,
      (π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_fst
        _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a)]
  have heRelhomsnd : eRel.hom ≫ (CategoryTheory.Limits.pullback.snd π.a π.a ≫ π.a) =
      yoneda.map (π.isEtaleAtlas.relativelyRepresentable.snd (π.a)) ≫ π.a := by
    rw [← CategoryTheory.Category.assoc,
      (π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_snd
        _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a)]
  have hψeq : yoneda.map ψ = eRel.hom ≫
      CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst π.a π.a)
        (CategoryTheory.Limits.pullback.snd π.a π.a) hτcompat ≫
      (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv := by
    apply (cancel_mono (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).hom).1
    simp only [CategoryTheory.Category.assoc, CategoryTheory.Iso.inv_hom_id,
      CategoryTheory.Iso.inv_hom_id_assoc, CategoryTheory.Category.comp_id]
    apply CategoryTheory.Limits.pullback.hom_ext
    · simp only [CategoryTheory.Category.assoc,
        CategoryTheory.Limits.PreservesPullback.iso_hom_fst,
        CategoryTheory.Limits.pullback.lift_fst]
      rw [← Functor.map_comp, hψ1]
      exact ((π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_fst
        _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a)).symm
    · simp only [CategoryTheory.Category.assoc,
        CategoryTheory.Limits.PreservesPullback.iso_hom_snd,
        CategoryTheory.Limits.pullback.lift_snd]
      rw [← Functor.map_comp, hψ2]
      exact ((π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_snd
        _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a)).symm
  have hψpb : CategoryTheory.IsPullback
      (yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) ≫ π.a) (yoneda.map ψ)
      (CategoryTheory.Limits.diag R.space)
      (CategoryTheory.Limits.prod.lift
        (yoneda.map (CategoryTheory.Limits.pullback.fst p p) ≫ π.a)
        (yoneda.map (CategoryTheory.Limits.pullback.snd p p) ≫ π.a)) := by
    have hInvFst : (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv ≫
        yoneda.map (CategoryTheory.Limits.pullback.fst p p) =
        CategoryTheory.Limits.pullback.fst (yoneda.map p) (yoneda.map p) := by
      rw [CategoryTheory.Iso.inv_comp_eq]
      exact (CategoryTheory.Limits.PreservesPullback.iso_hom_fst yoneda p p).symm
    have hInvSnd : (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv ≫
        yoneda.map (CategoryTheory.Limits.pullback.snd p p) =
        CategoryTheory.Limits.pullback.snd (yoneda.map p) (yoneda.map p) := by
      rw [CategoryTheory.Iso.inv_comp_eq]
      exact (CategoryTheory.Limits.PreservesPullback.iso_hom_snd yoneda p p).symm
    have hInvFst2 : (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv ≫
        (yoneda.map (CategoryTheory.Limits.pullback.fst p p) ≫ π.a) =
        CategoryTheory.Limits.pullback.fst (yoneda.map p) (yoneda.map p) ≫ π.a := by
      rw [← CategoryTheory.Category.assoc, hInvFst]
    have hInvSnd2 : (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv ≫
        (yoneda.map (CategoryTheory.Limits.pullback.snd p p) ≫ π.a) =
        CategoryTheory.Limits.pullback.snd (yoneda.map p) (yoneda.map p) ≫ π.a := by
      rw [← CategoryTheory.Category.assoc, hInvSnd]
    rw [hψeq]
    refine CategoryTheory.IsPullback.of_isLimit
      (CategoryTheory.Limits.PullbackCone.isLimitAux'
        (CategoryTheory.Limits.PullbackCone.mk
          (yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) ≫ π.a)
          (eRel.hom ≫ CategoryTheory.Limits.pullback.lift
            (CategoryTheory.Limits.pullback.fst π.a π.a)
            (CategoryTheory.Limits.pullback.snd π.a π.a) hτcompat ≫
            (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv) ?_) (fun s => ?_))
    · apply CategoryTheory.Limits.prod.hom_ext <;>
        simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_fst,
          CategoryTheory.Limits.prod.lift_snd, CategoryTheory.Category.comp_id,
          hτfst, hτsnd, hInvFst2, hInvSnd2, heRelhomfst, heRelhomsnd,
          π.isEtaleAtlas.relativelyRepresentable.w (π.a),
          π.isEtaleAtlas.relativelyRepresentable.map_fst' (π.a)]
    · have hs1 : s.fst = s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.fst p p) ≫ π.a := by
        have hh := congrArg (· ≫ CategoryTheory.Limits.prod.fst) s.condition
        simpa only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id,
          CategoryTheory.Limits.prod.lift_fst] using hh
      have hs2 : s.fst = s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.snd p p) ≫ π.a := by
        have hh := congrArg (· ≫ CategoryTheory.Limits.prod.snd) s.condition
        simpa only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id,
          CategoryTheory.Limits.prod.lift_snd] using hh
      have hcomp : (s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.fst p p)) ≫ π.a =
          (s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.snd p p)) ≫ π.a := by
        rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, ← hs1, ← hs2]
      set aa : s.pt ⟶ CategoryTheory.Limits.pullback π.a π.a :=
        CategoryTheory.Limits.pullback.lift
          (s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.fst p p))
          (s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.snd p p)) hcomp with haadef
      set l : s.pt ⟶ yoneda.obj (π.isEtaleAtlas.relativelyRepresentable.pullback (π.a)) :=
        aa ≫ eRel.inv with hldef
      have haafst : aa ≫ CategoryTheory.Limits.pullback.fst π.a π.a =
          s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.fst p p) :=
        CategoryTheory.Limits.pullback.lift_fst _ _ _
      have haasnd : aa ≫ CategoryTheory.Limits.pullback.snd π.a π.a =
          s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.snd p p) :=
        CategoryTheory.Limits.pullback.lift_snd _ _ _
      refine ⟨l, ?_, ?_, ?_⟩
      · show l ≫ (yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) ≫ π.a) = s.fst
        have e1 : l ≫ yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) =
            s.snd ≫ yoneda.map (CategoryTheory.Limits.pullback.fst p p) := by
          have hinv : eRel.inv ≫ yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) =
              CategoryTheory.Limits.pullback.fst π.a π.a := by
            rw [CategoryTheory.Iso.inv_comp_eq]
            exact ((π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_fst
              _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a)).symm
          rw [hldef, CategoryTheory.Category.assoc, hinv, haafst]
        rw [← CategoryTheory.Category.assoc, e1, CategoryTheory.Category.assoc, ← hs1]
      · show l ≫ (eRel.hom ≫ CategoryTheory.Limits.pullback.lift
            (CategoryTheory.Limits.pullback.fst π.a π.a)
            (CategoryTheory.Limits.pullback.snd π.a π.a) hτcompat ≫
            (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).inv) = s.snd
        rw [← hψeq]
        apply (cancel_mono (CategoryTheory.Limits.PreservesPullback.iso yoneda p p).hom).1
        simp only [CategoryTheory.Category.assoc, CategoryTheory.Iso.inv_hom_id_assoc,
          CategoryTheory.Category.comp_id]
        apply CategoryTheory.Limits.pullback.hom_ext <;>
          simp only [CategoryTheory.Category.assoc, hψeq, CategoryTheory.Iso.inv_hom_id,
            CategoryTheory.Iso.inv_hom_id_assoc, CategoryTheory.Category.comp_id, hldef,
            CategoryTheory.Limits.PreservesPullback.iso_hom_fst,
            CategoryTheory.Limits.PreservesPullback.iso_hom_snd,
            CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
            haafst, haasnd]
      · intro l' hl1' hl2'
        have hl2'' : l' ≫ yoneda.map ψ = s.snd := by
          rw [hψeq]
          exact hl2'
        have hcomp2 : l' ≫ eRel.hom = aa := by
          apply CategoryTheory.Limits.pullback.hom_ext
          · have hh := congrArg
              (· ≫ yoneda.map (CategoryTheory.Limits.pullback.fst p p)) hl2''
            rw [CategoryTheory.Category.assoc, ← Functor.map_comp, hψ1] at hh
            calc (l' ≫ eRel.hom) ≫ CategoryTheory.Limits.pullback.fst π.a π.a =
                l' ≫ (eRel.hom ≫ CategoryTheory.Limits.pullback.fst π.a π.a) :=
                  CategoryTheory.Category.assoc _ _ _
              _ = l' ≫ yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) :=
                  congrArg (fun x => l' ≫ x)
                    ((π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_fst
                      _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a))
              _ = aa ≫ CategoryTheory.Limits.pullback.fst π.a π.a := by
                  rw [hh, haafst]
          · have hh := congrArg
              (· ≫ yoneda.map (CategoryTheory.Limits.pullback.snd p p)) hl2''
            rw [CategoryTheory.Category.assoc, ← Functor.map_comp, hψ2] at hh
            calc (l' ≫ eRel.hom) ≫ CategoryTheory.Limits.pullback.snd π.a π.a =
                l' ≫ (eRel.hom ≫ CategoryTheory.Limits.pullback.snd π.a π.a) :=
                  CategoryTheory.Category.assoc _ _ _
              _ = l' ≫ yoneda.map (π.isEtaleAtlas.relativelyRepresentable.snd (π.a)) :=
                  congrArg (fun x => l' ≫ x)
                    ((π.isEtaleAtlas.relativelyRepresentable.isPullback' (π.a)).isoIsPullback_hom_snd
                      _ _ (CategoryTheory.IsPullback.of_hasPullback π.a π.a))
              _ = aa ≫ CategoryTheory.Limits.pullback.snd π.a π.a := by
                  rw [hh, haasnd]
        calc l' = (l' ≫ eRel.hom) ≫ eRel.inv := by
              simp only [CategoryTheory.Category.assoc, CategoryTheory.Iso.hom_inv_id,
                CategoryTheory.Category.comp_id]
          _ = l := by rw [hcomp2, hldef]
  have hpairprod : yoneda.map pairQ ≫ CategoryTheory.Limits.prod.lift
        (yoneda.map (CategoryTheory.Limits.pullback.fst p p) ≫ π.a)
        (yoneda.map (CategoryTheory.Limits.pullback.snd p p) ≫ π.a) =
      CategoryTheory.Limits.prod.lift (yoneda.map ρB ≫ s1) (yoneda.map ρB ≫ s2) := by
    apply CategoryTheory.Limits.prod.hom_ext
    · calc (yoneda.map pairQ ≫ CategoryTheory.Limits.prod.lift
          (yoneda.map (CategoryTheory.Limits.pullback.fst p p) ≫ π.a)
          (yoneda.map (CategoryTheory.Limits.pullback.snd p p) ≫ π.a)) ≫
          CategoryTheory.Limits.prod.fst =
        yoneda.map ρB ≫ s1 := by
            rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_fst,
              ← CategoryTheory.Category.assoc, ← Functor.map_comp, hpair1, Functor.map_comp,
              CategoryTheory.Category.assoc, hq1, ← CategoryTheory.Category.assoc,
              ← Functor.map_comp, ← hρBdef]
           _ = CategoryTheory.Limits.prod.lift (yoneda.map ρB ≫ s1) (yoneda.map ρB ≫ s2) ≫
            CategoryTheory.Limits.prod.fst := by
            rw [CategoryTheory.Limits.prod.lift_fst]
    · calc (yoneda.map pairQ ≫ CategoryTheory.Limits.prod.lift
          (yoneda.map (CategoryTheory.Limits.pullback.fst p p) ≫ π.a)
          (yoneda.map (CategoryTheory.Limits.pullback.snd p p) ≫ π.a)) ≫
          CategoryTheory.Limits.prod.snd =
        yoneda.map ρB ≫ s2 := by
              rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_snd,
              ← CategoryTheory.Category.assoc, ← Functor.map_comp, hpair2, Functor.map_comp,
              CategoryTheory.Category.assoc, hq2, ← CategoryTheory.Category.assoc,
              ← Functor.map_comp, ← CategoryTheory.Limits.pullback.condition, ← hρBdef]
           _ = CategoryTheory.Limits.prod.lift (yoneda.map ρB ≫ s1) (yoneda.map ρB ≫ s2) ≫
            CategoryTheory.Limits.prod.snd := by
            rw [CategoryTheory.Limits.prod.lift_snd]
  have hprodcomp : yoneda.map ρB ≫ CategoryTheory.Limits.prod.lift s1 s2 =
      CategoryTheory.Limits.prod.lift (yoneda.map ρB ≫ s1) (yoneda.map ρB ≫ s2) := by
    apply CategoryTheory.Limits.prod.hom_ext <;>
      simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_fst,
        CategoryTheory.Limits.prod.lift_snd]
  have hEpb : CategoryTheory.IsPullback
      (yoneda.map (CategoryTheory.Limits.pullback.fst ψ pairQ) ≫
        (yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' (π.a)) ≫ π.a))
      (yoneda.map (CategoryTheory.Limits.pullback.snd ψ pairQ))
      (CategoryTheory.Limits.diag R.space)
      (CategoryTheory.Limits.prod.lift (yoneda.map ρB ≫ s1) (yoneda.map ρB ≫ s2)) := by
    have h := ((CategoryTheory.IsPullback.of_hasPullback ψ pairQ).map yoneda).paste_horiz hψpb
    rwa [hpairprod] at h
  have hZpb : CategoryTheory.IsPullback
      (yoneda.map (CategoryTheory.Limits.pullback.fst sndZ ρB) ≫ fstZ)
      (yoneda.map (CategoryTheory.Limits.pullback.snd sndZ ρB))
      (CategoryTheory.Limits.diag R.space)
      (CategoryTheory.Limits.prod.lift (yoneda.map ρB ≫ s1) (yoneda.map ρB ≫ s2)) := by
    have h := ((CategoryTheory.IsPullback.of_hasPullback sndZ ρB).map yoneda).paste_horiz hpbZ
    rwa [hprodcomp] at h
  set e : E' ≅ CategoryTheory.Limits.pullback sndZ ρB :=
    yoneda.preimageIso (hEpb.isoIsPullback _ _ hZpb) with hedef
  have he_snd : e.hom ≫ CategoryTheory.Limits.pullback.snd sndZ ρB =
      CategoryTheory.Limits.pullback.snd ψ pairQ := by
    apply yoneda.map_injective
    rw [Functor.map_comp]
    change yoneda.map (yoneda.preimage _) ≫
      yoneda.map (CategoryTheory.Limits.pullback.snd sndZ ρB) = _
    rw [yoneda.map_preimage]
    exact hEpb.isoIsPullback_hom_snd _ _ hZpb
  have hsndZopen : IsOpenImmersion (CategoryTheory.Limits.pullback.snd sndZ ρB) := by
    haveI : IsOpenImmersion e.inv := AlgebraicGeometry.IsOpenImmersion.of_isIso e.inv
    have h1 : CategoryTheory.Limits.pullback.snd sndZ ρB =
        e.inv ≫ CategoryTheory.Limits.pullback.snd ψ pairQ := by
      rw [← he_snd]
      simp
    rw [h1]
    infer_instance
  haveI : IsOpenImmersion (CategoryTheory.Limits.pullback.snd sndZ ρB) := hsndZopen
  haveI : Etale sndZ := by
    haveI : Etale (CategoryTheory.Limits.pullback.fst sndZ ρB ≫ sndZ) := by
      rw [CategoryTheory.Limits.pullback.condition]
      infer_instance
    exact Stacks.Etale.etale_of_comp_surjective_etale
      (CategoryTheory.Limits.pullback.fst sndZ ρB) sndZ
  haveI : Mono sndZ := by
    haveI : Mono (CategoryTheory.Limits.diag R.space) := by
      constructor
      intro Z a b hab
      have hh := congrArg (· ≫ CategoryTheory.Limits.prod.fst) hab
      simpa only [CategoryTheory.Category.assoc, CategoryTheory.Limits.prod.lift_fst,
          CategoryTheory.Category.comp_id] using hh
    haveI : Mono (yoneda.map sndZ) := hpbZ.mono_snd_of_mono inferInstance
    constructor
    intro W a b hab
    apply yoneda.map_injective
    apply (cancel_mono (yoneda.map sndZ)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, hab]
  have hui : AlgebraicGeometry.UniversallyInjective sndZ :=
    (AlgebraicGeometry.FormallyUnramified.mono_iff_universallyInjective sndZ).mp inferInstance
  exact (AlgebraicGeometry.isOpenImmersion_iff_etale_and_universallyInjective sndZ).mpr
    ⟨inferInstance, hui⟩

/-- The point of the Isom space `Isom_b(a, a)` named by an automorphism `θ` of the object
of `a` over `b` classifying `σ : b ⟶ S`. -/
private noncomputable def isomPointOfIso {Y : StackInGroupoids.{u}} {S : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack S) Y} (R : SpaceRep a a) {b : Scheme.{u}}
    (σ : b ⟶ S)
    (θ : ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
      ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ)))) :
    R.isomSpace.obj (op b) :=
  yonedaEquiv (CategoryTheory.Limits.equalizer.lift (f := R.toSource) (g := R.toBase)
    (yonedaEquiv.symm (R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩))
    (by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, R.toSource_pointOf,
        R.toBase_pointOf]))

/-- The Isom point of an automorphism maps under the equalizer inclusion to the point of the
representation space attached to that automorphism, lies over its classifying map, and every
Isom point over `σ` arises from a unique automorphism over `σ`. -/
private theorem isomPointOfIso_spec {Y : StackInGroupoids.{u}} {S : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack S) Y} (R : SpaceRep a a) {b : Scheme.{u}}
    (σ : b ⟶ S)
    (θ : ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
      ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ)))) :
    (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)
        (isomPointOfIso R σ θ) =
      R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩ ∧
    R.isomToBase.app (op b) (isomPointOfIso R σ θ) = σ ∧
    (∀ θ' : ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
        ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))),
      isomPointOfIso R σ θ' = isomPointOfIso R σ θ → θ' = θ) ∧
    (∀ ξ : R.isomSpace.obj (op b), R.isomToBase.app (op b) ξ = σ →
      ∃ θ'' : ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
          ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))),
        isomPointOfIso R σ θ'' = ξ) := by
  classical
  have hιgen : ∀ θ' : ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
        ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))),
      (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)
          (isomPointOfIso R σ θ') =
        R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ'⟩ := by
    intro θ'
    calc (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)
          (isomPointOfIso R σ θ') =
        (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)
          (yonedaEquiv (yonedaEquiv.symm (isomPointOfIso R σ θ'))) :=
        congrArg _ (Equiv.apply_symm_apply yonedaEquiv (isomPointOfIso R σ θ')).symm
      _ = yonedaEquiv (yonedaEquiv.symm (isomPointOfIso R σ θ') ≫
            CategoryTheory.Limits.equalizer.ι R.toSource R.toBase) :=
        (yonedaEquiv_comp _ _).symm
      _ = yonedaEquiv (CategoryTheory.Limits.equalizer.lift (f := R.toSource) (g := R.toBase)
            (yonedaEquiv.symm
              (R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ'⟩))
            (by
              apply yonedaEquiv.injective
              rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
                R.toSource_pointOf, R.toBase_pointOf]) ≫
            CategoryTheory.Limits.equalizer.ι R.toSource R.toBase) :=
        congrArg (fun m => yonedaEquiv (m ≫
          CategoryTheory.Limits.equalizer.ι R.toSource R.toBase))
          (Equiv.symm_apply_apply yonedaEquiv _)
      _ = R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ'⟩ := by
        rw [CategoryTheory.Limits.equalizer.lift_ι, Equiv.apply_symm_apply]
  have hι : (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)
        (isomPointOfIso R σ θ) =
      R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩ := hιgen θ
  have hιinj : ∀ ξ η : R.isomSpace.obj (op b),
      (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b) ξ =
        (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b) η → ξ = η := by
    intro ξ η hξη
    set ξ' : (CategoryTheory.Limits.equalizer R.toSource R.toBase).obj (op b) := ξ with hξ'def
    set η' : (CategoryTheory.Limits.equalizer R.toSource R.toBase).obj (op b) := η with hη'def
    have hmap : yonedaEquiv.symm ξ' ≫
          CategoryTheory.Limits.equalizer.ι R.toSource R.toBase =
        yonedaEquiv.symm η' ≫ CategoryTheory.Limits.equalizer.ι R.toSource R.toBase := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hξη
    have h2 := (cancel_mono (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase)).mp hmap
    exact (Equiv.apply_symm_apply yonedaEquiv ξ').symm.trans
      ((congrArg yonedaEquiv h2).trans (Equiv.apply_symm_apply yonedaEquiv η'))
  have hbase : R.isomToBase.app (op b) (isomPointOfIso R σ θ) = σ := by
    have h1 : R.isomToBase.app (op b) (isomPointOfIso R σ θ) =
        R.toBase.app (op b)
          ((CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)
            (isomPointOfIso R σ θ)) := by
      rw [SpaceRep.isomToBase_eq]
      rfl
    rw [h1, hι, R.toBase_pointOf]
    rfl
  refine ⟨hι, hbase, ?_, ?_⟩
  · intro θ' hθ'
    have hpt : R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ'⟩ =
        R.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩ := by
      have hh := congrArg
        ((CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b)) hθ'
      rw [hιgen θ', hι] at hh
      exact hh
    obtain ⟨e⟩ := (R.pointOf_eq_iff).mp hpt
    apply CategoryTheory.Iso.ext
    have hcond := e.hom.w
    have hf1 : e.hom.fst = 𝟙 _ := by
      obtain ⟨h⟩ := e.hom.fst
      rfl
    have hf2 : e.hom.snd = 𝟙 _ := by
      obtain ⟨h⟩ := e.hom.snd
      rfl
    rw [hf1, hf2, CategoryTheory.Functor.map_id,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] at hcond
    exact hcond.symm
  · intro ξ hξbase
    set y : R.space.obj (op b) :=
      (CategoryTheory.Limits.equalizer.ι R.toSource R.toBase).app (op b) ξ with hydef
    have htoBasey : R.toBase.app (op b) y = σ := by
      have h1 : R.toBase.app (op b) y = R.isomToBase.app (op b) ξ := by
        rw [SpaceRep.isomToBase_eq]
        rfl
      rw [h1, hξbase]
    have htoSourcey : R.toSource.app (op b) y = σ := by
      have hcond := CategoryTheory.Limits.equalizer.condition R.toSource R.toBase
      have hh : R.toSource.app (op b) y = R.toBase.app (op b) y :=
        congrArg (fun f => f.app (op b) ξ) hcond
      rw [hh]
      exact htoBasey
    have hfst : (R.objOf y).fst = ULift.up (Discrete.mk σ) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op b)).injective
      rw [R.objOf_eq, ← R.toSource_app, htoSourcey]
      rfl
    have hsnd : (R.objOf y).snd = ULift.up (Discrete.mk σ) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op b)).injective
      rw [← R.toBase_app, htoBasey]
      rfl
    obtain ⟨θ'', hθ''⟩ : ∃ θ'' : ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
          ((a.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk σ))),
        (⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ''⟩ :
          CategoryTheory.Limits.CategoricalPullback (a.app ⟨op b⟩).toFunctor
            (a.app ⟨op b⟩).toFunctor) = R.objOf y := by
      refine ⟨cast (by rw [hfst, hsnd]) (R.objOf y).iso, ?_⟩
      show (⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ),
          cast (by rw [hfst, hsnd]) (R.objOf y).iso⟩ :
          CategoryTheory.Limits.CategoricalPullback (a.app ⟨op b⟩).toFunctor
            (a.app ⟨op b⟩).toFunctor) =
        ⟨(R.objOf y).fst, (R.objOf y).snd, (R.objOf y).iso⟩
      congr
      · exact congrArg (fun x => x.1.as) hfst.symm
      · exact congrArg (fun x => x.1.as) hsnd.symm
      · exact cast_heq _ _
    refine ⟨θ'', ?_⟩
    apply hιinj
    rw [hιgen θ'', hθ'', R.pointOf_objOf]

/-- The comparison map on Isom spaces induced by a representable etale morphism of stacks
is an open immersion of presheaves, commutes with the structure map to the base, and on points
is induced by the morphism on automorphisms. -/
private theorem exists_isomComparison_open {W0 X : StackInGroupoids.{u}}
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0) (f0 : StackInGroupoids.Hom W0 X)
    (hf0et : IsRepresentableWith (HoldsViaSome @Etale) f0)
    (RW : SpaceRep a0 a0) (RX : SpaceRep (a0.vcomp f0) (a0.vcomp f0)) :
    ∃ c : RW.isomSpace ⟶ RX.isomSpace,
      (@IsOpenImmersion).presheaf c ∧
      c ≫ RX.isomToBase = RW.isomToBase ∧
      ∀ (S : Scheme.{u}) (σ : S ⟶ U0)
        (θ : ((a0.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) ≅
          ((a0.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ)))),
        c.app (op S) (isomPointOfIso RW σ θ) =
          isomPointOfIso RX σ
            (show ((a0.vcomp f0).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ)) ≅
              ((a0.vcomp f0).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ)) from
              (f0.app ⟨op S⟩).toFunctor.mapIso θ) := by
  classical
  -- Helper: pointwise formula for the naturality isomorphism of `a0.vcomp f0`.
  have hVcompHom_all : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d')
      (x : (schemeStack U0).toSchPseudofunctor.obj ⟨d⟩),
      ((a0.vcomp f0).naturality u.toLoc).hom.toNatTrans.app x =
        (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x) ≫
        (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x) := by
    intro d d' u x
    change ((Oplax.StrongTrans.vcomp a0.toOplax f0.toOplax).naturality u.toLoc).hom.toNatTrans.app x = _
    rw [Oplax.StrongTrans.vcomp_naturality_hom]
    have hsimp := (Category.id_comp
      (Bicategory.whiskerRight ((a0.toOplax).naturality u.toLoc).hom ((f0.toOplax).app ⟨d'⟩) ≫
        (Bicategory.associator _ _ _).hom ≫
        Bicategory.whiskerLeft ((a0.toOplax).app ⟨d⟩) ((f0.toOplax).naturality u.toLoc).hom ≫
        (Bicategory.associator _ _ _).inv))
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have hVcompInv_all : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d')
      (x : (schemeStack U0).toSchPseudofunctor.obj ⟨d⟩),
      ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x =
        (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x) ≫
        (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro d d' u x
    change ((Oplax.StrongTrans.vcomp a0.toOplax f0.toOplax).naturality u.toLoc).inv.toNatTrans.app x = _
    rw [Oplax.StrongTrans.vcomp_naturality_inv]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  -- Step 1: Build the comparison map `c0 : RW.space ⟶ RX.space`.
  let mapObj : ∀ {d : Scheme.{u}ᵒᵖ},
      CategoryTheory.Limits.CategoricalPullback (a0.app ⟨d⟩).toFunctor (a0.app ⟨d⟩).toFunctor →
      CategoryTheory.Limits.CategoricalPullback ((a0.vcomp f0).app ⟨d⟩).toFunctor
        ((a0.vcomp f0).app ⟨d⟩).toFunctor :=
    fun {d} obj =>
      ⟨obj.fst, obj.snd, (f0.app ⟨d⟩).toFunctor.mapIso obj.iso⟩
  let c0 : RW.space ⟶ RX.space := {
    app := fun d => TypeCat.ofHom fun y => RX.pointOf (mapObj (RW.objOf y))
    naturality := fun d d' u => by
      ext y
      show RX.pointOf (mapObj (RW.objOf (RW.space.map u y))) =
        RX.space.map u (RX.pointOf (mapObj (RW.objOf y)))
      rw [← RX.pointOf_restrict]
      rw [RX.pointOf_eq_iff]
      let φ : RW.objOf (RW.space.map u y) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj (RW.objOf y) :=
        (RW.naturality u).app ⟨⟨y⟩⟩
      let x1 := (RW.objOf y).fst
      let x2 := (RW.objOf y).snd
      let θ := (RW.objOf y).iso
      let x1' := (RW.objOf (RW.space.map u y)).fst
      let x2' := (RW.objOf (RW.space.map u y)).snd
      let θ' := (RW.objOf (RW.space.map u y)).iso
      have hφw := φ.hom.w
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
        TauCeti.Stack.twoFiberProduct.mapIso_hom] at hφw
      have hnat_θ := (f0.naturality u.toLoc).hom.toNatTrans.naturality θ.hom
      have hInv : (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) ≫
          (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app _ _
      let e1 : x1' ≅ ((schemeStack U0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x1 :=
        ⟨φ.hom.fst, φ.inv.fst,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst φ.hom_inv_id,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst φ.inv_hom_id⟩
      let e2 : x2' ≅ ((schemeStack U0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x2 :=
        ⟨φ.hom.snd, φ.inv.snd,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.hom_inv_id,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.inv_hom_id⟩
      refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e1 e2 ?_⟩
      show ((a0.vcomp f0).app ⟨d'⟩).toFunctor.map φ.hom.fst ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) (a0.vcomp f0) u).obj
            (mapObj (RW.objOf y))).iso.hom =
        (f0.app ⟨d'⟩).toFunctor.map θ'.hom ≫
          ((a0.vcomp f0).app ⟨d'⟩).toFunctor.map φ.hom.snd
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
      have hfφ := congrArg (f0.app ⟨d'⟩).toFunctor.map hφw
      simp only [Functor.map_comp] at hfφ
      rw [hVcompHom_all u x1, hVcompInv_all u x2]
      have hmid : (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom) ≫
          (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) =
        (f0.app ⟨d'⟩).toFunctor.map ((W0.toSchPseudofunctor.map u.toLoc).toFunctor.map θ.hom) := by
        have h1 : (f0.app ⟨d'⟩).toFunctor.map ((W0.toSchPseudofunctor.map u.toLoc).toFunctor.map θ.hom) ≫
            (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) =
          (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom) := by
          simpa only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] using hnat_θ
        calc (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1) ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom) ≫
              (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2)
            = ((f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1) ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom)) ≫
              (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) :=
                (Category.assoc _ _ _).symm
          _ = ((f0.app ⟨d'⟩).toFunctor.map ((W0.toSchPseudofunctor.map u.toLoc).toFunctor.map θ.hom) ≫
                (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2)) ≫
              (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) := by
                rw [← h1]
          _ = (f0.app ⟨d'⟩).toFunctor.map ((W0.toSchPseudofunctor.map u.toLoc).toFunctor.map θ.hom) := by
                rw [Category.assoc, hInv]
                exact Category.comp_id _
      show (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst) ≫
            ((f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x1) ≫
              (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1)) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom) ≫
            ((f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) ≫
              (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).inv.toNatTrans.app x2)) =
          (f0.app ⟨d'⟩).toFunctor.map θ'.hom ≫
            (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.snd)
      have hreassoc : (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst) ≫
            ((f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x1) ≫
              (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1)) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom) ≫
            ((f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) ≫
              (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).inv.toNatTrans.app x2)) =
          (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst) ≫
            (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x1) ≫
            ((f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1) ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((f0.app ⟨d⟩).toFunctor.map θ.hom) ≫
              (f0.naturality u.toLoc).inv.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2)) ≫
            (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).inv.toNatTrans.app x2) := by
        simp only [Category.assoc]
      rw [hreassoc, hmid]
      have hmap_comp4 := fun {A B C' D' E : W0.toSchPseudofunctor.obj ⟨d'⟩}
          (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D') (k : D' ⟶ E) =>
        show (f0.app ⟨d'⟩).toFunctor.map f ≫ (f0.app ⟨d'⟩).toFunctor.map g ≫
            (f0.app ⟨d'⟩).toFunctor.map h ≫ (f0.app ⟨d'⟩).toFunctor.map k =
            (f0.app ⟨d'⟩).toFunctor.map (f ≫ g ≫ h ≫ k) by
          simp only [Functor.map_comp]
      exact (hmap_comp4 _ _ _ _).trans hfφ
  }
  have hc0Source : c0 ≫ RX.toSource = RW.toSource := by
    ext d y
    show RX.toSource.app d (RX.pointOf (mapObj (RW.objOf y))) = RW.toSource.app d y
    rw [RX.toSource_pointOf, RW.toSource_app, RW.objOf_eq]
  have hc0Base : c0 ≫ RX.toBase = RW.toBase := by
    ext d y
    show RX.toBase.app d (RX.pointOf (mapObj (RW.objOf y))) = RW.toBase.app d y
    rw [RX.toBase_pointOf, RW.toBase_app, RW.objOf_eq]
  -- Step 2: `c0` is an open immersion of presheaves via `diagonal_toBase_isOpenImmersion`.
  obtain ⟨R, hRet⟩ := ((isRepresentableWith_iff f0).mp hf0et).2.2 U0 (a0.vcomp f0)
  have hΔopen : (@IsOpenImmersion).presheaf (CategoryTheory.Limits.pullback.diagonal R.toBase) :=
    diagonal_toBase_isOpenImmersion f0 (a0.vcomp f0) R hRet
  have hc0open : (@IsOpenImmersion).presheaf c0 := by
    refine MorphismProperty.relative.of_exists (fun {B} g => ?_)
    -- Define the two sections `p1, p2 : yoneda.obj B ⟶ R.space` over `g ≫ RX.toBase`.
    let rObj1 : ∀ {d : Scheme.{u}ᵒᵖ}, (yoneda.obj B).obj d →
        CategoryTheory.Limits.CategoricalPullback (f0.app ⟨d⟩).toFunctor
          ((a0.vcomp f0).app ⟨d⟩).toFunctor := fun {d} t =>
      let y := g.app d t
      ⟨(a0.app ⟨d⟩).toFunctor.obj (RX.objOf y).fst, (RX.objOf y).snd, (RX.objOf y).iso⟩
    let rObj2 : ∀ {d : Scheme.{u}ᵒᵖ}, (yoneda.obj B).obj d →
        CategoryTheory.Limits.CategoricalPullback (f0.app ⟨d⟩).toFunctor
          ((a0.vcomp f0).app ⟨d⟩).toFunctor := fun {d} t =>
      let y := g.app d t
      ⟨(a0.app ⟨d⟩).toFunctor.obj (RX.objOf y).snd, (RX.objOf y).snd, Iso.refl _⟩
    let p1 : yoneda.obj B ⟶ R.space := {
      app := fun d => TypeCat.ofHom fun t => R.pointOf (rObj1 t)
      naturality := fun d d' u => by
        ext t
        show R.pointOf (rObj1 ((yoneda.obj B).map u t)) = R.space.map u (R.pointOf (rObj1 t))
        rw [← R.pointOf_restrict, R.pointOf_eq_iff]
        have hy : g.app d' ((yoneda.obj B).map u t) = RX.space.map u (g.app d t) :=
          g.naturality_apply u t
        let y := g.app d t
        let φ : RX.objOf (g.app d' ((yoneda.obj B).map u t)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) (a0.vcomp f0) u).obj
              (RX.objOf y) :=
          eqToIso (congrArg RX.objOf hy) ≪≫ (RX.naturality u).app ⟨⟨y⟩⟩
        have hφw := φ.hom.w
        rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
          TauCeti.Stack.twoFiberProduct.mapIso_hom] at hφw
        let x1 := (RX.objOf y).fst
        let x2 := (RX.objOf y).snd
        let α := (RX.objOf y).iso
        let e1 : (a0.app ⟨d'⟩).toFunctor.obj (RX.objOf (g.app d' ((yoneda.obj B).map u t))).fst ≅
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((a0.app ⟨d⟩).toFunctor.obj x1) :=
          (a0.app ⟨d'⟩).toFunctor.mapIso
            ⟨φ.hom.fst, φ.inv.fst,
              congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst φ.hom_inv_id,
              congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst φ.inv_hom_id⟩ ≪≫
          ⟨(a0.naturality u.toLoc).hom.toNatTrans.app x1,
            (a0.naturality u.toLoc).inv.toNatTrans.app x1,
            Cat.Hom.hom_inv_id_toNatTrans_app _ _,
            Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
        let e2 : (RX.objOf (g.app d' ((yoneda.obj B).map u t))).snd ≅
            ((schemeStack U0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x2 :=
          ⟨φ.hom.snd, φ.inv.snd,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.inv_hom_id⟩
        refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e1 e2 ?_⟩
        show (f0.app ⟨d'⟩).toFunctor.map
              ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst ≫
                (a0.naturality u.toLoc).hom.toNatTrans.app x1) ≫
            ((f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x1) ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map α.hom ≫
              ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2) =
          (RX.objOf (g.app d' ((yoneda.obj B).map u t))).iso.hom ≫
            ((a0.vcomp f0).app ⟨d'⟩).toFunctor.map φ.hom.snd
        have hfm : (f0.app ⟨d'⟩).toFunctor.map
              ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst ≫
                (a0.naturality u.toLoc).hom.toNatTrans.app x1) =
            (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst) ≫
            (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x1) :=
          (f0.app ⟨d'⟩).toFunctor.map_comp _ _
        rw [hfm]
        have hstep2 : (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.fst) ≫
            ((a0.vcomp f0).naturality u.toLoc).hom.toNatTrans.app x1 ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map α.hom ≫
            ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2 =
          (RX.objOf (g.app d' ((yoneda.obj B).map u t))).iso.hom ≫
            ((a0.vcomp f0).app ⟨d'⟩).toFunctor.map φ.hom.snd := hφw
        rw [Category.assoc]
        rw [← hstep2, hVcompHom_all u x1]
        congr 1
        exact (Category.assoc _ _ _).symm
    }
    let p2 : yoneda.obj B ⟶ R.space := {
      app := fun d => TypeCat.ofHom fun t => R.pointOf (rObj2 t)
      naturality := fun d d' u => by
        ext t
        show R.pointOf (rObj2 ((yoneda.obj B).map u t)) = R.space.map u (R.pointOf (rObj2 t))
        rw [← R.pointOf_restrict, R.pointOf_eq_iff]
        have hy : g.app d' ((yoneda.obj B).map u t) = RX.space.map u (g.app d t) :=
          g.naturality_apply u t
        let y := g.app d t
        let φ : RX.objOf (g.app d' ((yoneda.obj B).map u t)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) (a0.vcomp f0) u).obj
              (RX.objOf y) :=
          eqToIso (congrArg RX.objOf hy) ≪≫ (RX.naturality u).app ⟨⟨y⟩⟩
        let x2 := (RX.objOf y).snd
        let e1 : (a0.app ⟨d'⟩).toFunctor.obj (RX.objOf (g.app d' ((yoneda.obj B).map u t))).snd ≅
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((a0.app ⟨d⟩).toFunctor.obj x2) :=
          (a0.app ⟨d'⟩).toFunctor.mapIso
            ⟨φ.hom.snd, φ.inv.snd,
              congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.hom_inv_id,
              congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.inv_hom_id⟩ ≪≫
          ⟨(a0.naturality u.toLoc).hom.toNatTrans.app x2,
            (a0.naturality u.toLoc).inv.toNatTrans.app x2,
            Cat.Hom.hom_inv_id_toNatTrans_app _ _,
            Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
        let e2 : (RX.objOf (g.app d' ((yoneda.obj B).map u t))).snd ≅
            ((schemeStack U0).toSchPseudofunctor.map u.toLoc).toFunctor.obj x2 :=
          ⟨φ.hom.snd, φ.inv.snd,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd φ.inv_hom_id⟩
        refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e1 e2 ?_⟩
        show (f0.app ⟨d'⟩).toFunctor.map
              ((a0.app ⟨d'⟩).toFunctor.map φ.hom.snd ≫
                (a0.naturality u.toLoc).hom.toNatTrans.app x2) ≫
            ((f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) ≫
              (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
              ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2) =
          𝟙 _ ≫ ((a0.vcomp f0).app ⟨d'⟩).toFunctor.map φ.hom.snd
        have hfm : (f0.app ⟨d'⟩).toFunctor.map
              ((a0.app ⟨d'⟩).toFunctor.map φ.hom.snd ≫
                (a0.naturality u.toLoc).hom.toNatTrans.app x2) =
            (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.snd) ≫
            (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x2) :=
          (f0.app ⟨d'⟩).toFunctor.map_comp _ _
        rw [hfm, CategoryTheory.Functor.map_id, Category.id_comp]
        have hcomp : ((f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x2) ≫
            (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2)) ≫
            ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2 = 𝟙 _ := by
          rw [← hVcompHom_all u x2]
          exact Cat.Hom.hom_inv_id_toNatTrans_app _ _
        have hmid_id : 𝟙 ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((f0.app ⟨d⟩).toFunctor.obj ((a0.app ⟨d⟩).toFunctor.obj x2))) ≫
            ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2 =
            ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2 :=
          Category.id_comp (((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2)
        have hre : (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.snd) ≫
              (f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x2) ≫
              (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2) ≫
              ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2 =
            (f0.app ⟨d'⟩).toFunctor.map ((a0.app ⟨d'⟩).toFunctor.map φ.hom.snd) ≫
              (((f0.app ⟨d'⟩).toFunctor.map ((a0.naturality u.toLoc).hom.toNatTrans.app x2) ≫
                (f0.naturality u.toLoc).hom.toNatTrans.app ((a0.app ⟨d⟩).toFunctor.obj x2)) ≫
              ((a0.vcomp f0).naturality u.toLoc).inv.toNatTrans.app x2) := by
          congr 1; exact (Category.assoc _ _ _).symm
        erw [Category.assoc, hmid_id, hre, hcomp, Category.comp_id]
        rfl
    }
    have hp12 : p1 ≫ R.toBase = p2 ≫ R.toBase := by
      ext d t
      show R.toBase.app d (R.pointOf (rObj1 t)) = R.toBase.app d (R.pointOf (rObj2 t))
      rw [R.toBase_pointOf, R.toBase_pointOf]
    let pairP : yoneda.obj B ⟶ CategoryTheory.Limits.pullback R.toBase R.toBase :=
      CategoryTheory.Limits.pullback.lift p1 p2 hp12
    -- Pull back `Δ_{R.toBase}` along `pairP`: this gives an open immersion `sndZ : Z ⟶ B`.
    obtain ⟨Z, sndZ, fstZ, hpbZ⟩ := hΔopen.rep pairP
    have hsndZopen : IsOpenImmersion sndZ := hΔopen.property pairP fstZ sndZ hpbZ
    -- Helper: equality `p1 = p2` at a point `t` is equivalent to a lift `θ` of `(RX.objOf (g t)).iso`.
    have hLiftIff : ∀ {d : Scheme.{u}ᵒᵖ} (t : (yoneda.obj B).obj d),
        p1.app d t = p2.app d t ↔
        ∃ θ : (a0.app ⟨d⟩).toFunctor.obj (RX.objOf (g.app d t)).fst ≅
            (a0.app ⟨d⟩).toFunctor.obj (RX.objOf (g.app d t)).snd,
          (f0.app ⟨d⟩).toFunctor.map θ.hom = (RX.objOf (g.app d t)).iso.hom := by
      intro d t
      show R.pointOf (rObj1 t) = R.pointOf (rObj2 t) ↔ _
      rw [R.pointOf_eq_iff]
      constructor
      · rintro ⟨e⟩
        let θ : (a0.app ⟨d⟩).toFunctor.obj (RX.objOf (g.app d t)).fst ≅
            (a0.app ⟨d⟩).toFunctor.obj (RX.objOf (g.app d t)).snd :=
          ⟨e.hom.fst, e.inv.fst,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst e.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst e.inv_hom_id⟩
        refine ⟨θ, ?_⟩
        have hw := e.hom.w
        have hsnd : e.hom.snd = 𝟙 _ := hom_schemeFibre_eq _ _
        rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
        exact (Category.comp_id _).symm.trans hw
      · rintro ⟨θ, hθ⟩
        refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso θ (Iso.refl _) ?_⟩
        show (f0.app ⟨d⟩).toFunctor.map θ.hom ≫ 𝟙 _ =
          (RX.objOf (g.app d t)).iso.hom ≫ ((a0.vcomp f0).app ⟨d⟩).toFunctor.map (𝟙 _)
        rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id, hθ]
    -- Helper: `f0` is faithful on isomorphisms over `a0(x1), a0(x2)` because
    -- `CategoricalPullback` for `R` has subsingleton hom-sets.
    have hf0Faithful : ∀ {d : Scheme.{u}ᵒᵖ} (x1 x2 : (schemeStack U0).toSchPseudofunctor.obj ⟨d⟩)
        (θ₁ θ₂ : (a0.app ⟨d⟩).toFunctor.obj x1 ≅ (a0.app ⟨d⟩).toFunctor.obj x2),
        (f0.app ⟨d⟩).toFunctor.map θ₁.hom = (f0.app ⟨d⟩).toFunctor.map θ₂.hom →
        θ₁ = θ₂ := by
      intro d x1 x2 θ₁ θ₂ hmap
      let c₁ : CategoryTheory.Limits.CategoricalPullback (f0.app ⟨d⟩).toFunctor
          ((a0.vcomp f0).app ⟨d⟩).toFunctor :=
        ⟨(a0.app ⟨d⟩).toFunctor.obj x1, x2, (f0.app ⟨d⟩).toFunctor.mapIso θ₂⟩
      let c₂ : CategoryTheory.Limits.CategoricalPullback (f0.app ⟨d⟩).toFunctor
          ((a0.vcomp f0).app ⟨d⟩).toFunctor :=
        ⟨(a0.app ⟨d⟩).toFunctor.obj x2, x2, Iso.refl _⟩
      have : Subsingleton (c₁ ⟶ c₂) := R.subsingleton_hom d c₁ c₂
      let m₁ : c₁ ⟶ c₂ := ⟨θ₁.hom, 𝟙 _, by
        show (f0.app ⟨d⟩).toFunctor.map θ₁.hom ≫ 𝟙 _ =
          (f0.app ⟨d⟩).toFunctor.map θ₂.hom ≫ ((a0.vcomp f0).app ⟨d⟩).toFunctor.map (𝟙 _)
        rw [Category.comp_id, CategoryTheory.Functor.map_id, hmap]
        exact (Category.comp_id _).symm⟩
      let m₂ : c₁ ⟶ c₂ := ⟨θ₂.hom, 𝟙 _, by
        show (f0.app ⟨d⟩).toFunctor.map θ₂.hom ≫ 𝟙 _ =
          (f0.app ⟨d⟩).toFunctor.map θ₂.hom ≫ ((a0.vcomp f0).app ⟨d⟩).toFunctor.map (𝟙 _)
        rw [Category.comp_id, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm⟩
      exact CategoryTheory.Iso.ext (congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst
        (Subsingleton.elim m₁ m₂))
    -- Construct `fstW : yoneda.obj Z ⟶ RW.space` using `hpbZ`.
    have hp12Z : ∀ {d : Scheme.{u}ᵒᵖ} (z : (yoneda.obj Z).obj d),
        p1.app d ((yoneda.map sndZ).app d z) = p2.app d ((yoneda.map sndZ).app d z) := by
      intro d z
      have h1w : fstZ = yoneda.map sndZ ≫ p1 := by
        have h := congrArg (· ≫ CategoryTheory.Limits.pullback.fst R.toBase R.toBase) hpbZ.w
        rw [Category.assoc, Category.assoc, CategoryTheory.Limits.pullback.diagonal_fst,
          Category.comp_id, CategoryTheory.Limits.pullback.lift_fst] at h
        exact h
      have h2w : fstZ = yoneda.map sndZ ≫ p2 := by
        have h := congrArg (· ≫ CategoryTheory.Limits.pullback.snd R.toBase R.toBase) hpbZ.w
        rw [Category.assoc, Category.assoc, CategoryTheory.Limits.pullback.diagonal_snd,
          Category.comp_id, CategoryTheory.Limits.pullback.lift_snd] at h
        exact h
      exact congrArg (fun m : yoneda.obj Z ⟶ R.space => m.app d z) (h1w.symm.trans h2w)
    let liftW : ∀ {d : Scheme.{u}ᵒᵖ} (z : (yoneda.obj Z).obj d),
        CategoryTheory.Limits.CategoricalPullback (a0.app ⟨d⟩).toFunctor (a0.app ⟨d⟩).toFunctor :=
      fun {d} z =>
        let t := (yoneda.map sndZ).app d z
        let θ := Classical.choose ((hLiftIff t).mp (hp12Z z))
        ⟨(RX.objOf (g.app d t)).fst, (RX.objOf (g.app d t)).snd, θ⟩
    have hliftW_spec : ∀ {d : Scheme.{u}ᵒᵖ} (z : (yoneda.obj Z).obj d),
        c0.app d (RW.pointOf (liftW z)) = g.app d ((yoneda.map sndZ).app d z) := by
      intro d z
      let t := (yoneda.map sndZ).app d z
      have hθ := Classical.choose_spec ((hLiftIff t).mp (hp12Z z))
      show RX.pointOf (mapObj (RW.objOf (RW.pointOf (liftW z)))) = g.app d t
      obtain ⟨eW⟩ := (RW.pointOf_eq_iff).mp (RW.pointOf_objOf (RW.pointOf (liftW z)))
      have hRXeq : RX.pointOf (mapObj (RW.objOf (RW.pointOf (liftW z)))) =
          RX.pointOf (mapObj (liftW z)) := by
        rw [RX.pointOf_eq_iff]
        let e1 : (RW.objOf (RW.pointOf (liftW z))).fst ≅ (liftW z).fst :=
          ⟨eW.hom.fst, eW.inv.fst,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eW.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eW.inv_hom_id⟩
        let e2 : (RW.objOf (RW.pointOf (liftW z))).snd ≅ (liftW z).snd :=
          ⟨eW.hom.snd, eW.inv.snd,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eW.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eW.inv_hom_id⟩
        refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e1 e2 ?_⟩
        show (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) ≫
            (f0.app ⟨d⟩).toFunctor.map (liftW z).iso.hom =
          (f0.app ⟨d⟩).toFunctor.map (RW.objOf (RW.pointOf (liftW z))).iso.hom ≫
            (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom)
        simpa only [CategoryTheory.Functor.map_comp] using
          congrArg (f0.app ⟨d⟩).toFunctor.map eW.hom.w
      rw [hRXeq]
      have h2 : RX.pointOf (mapObj (liftW z)) = RX.pointOf (RX.objOf (g.app d t)) := by
        rw [RX.pointOf_eq_iff]
        refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
        show ((a0.vcomp f0).app ⟨d⟩).toFunctor.map (𝟙 _) ≫ (RX.objOf (g.app d t)).iso.hom =
          (f0.app ⟨d⟩).toFunctor.map (Classical.choose ((hLiftIff t).mp (hp12Z z))).hom ≫
            ((a0.vcomp f0).app ⟨d⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, Category.id_comp, hθ,
          CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm
      exact h2.trans (RX.pointOf_objOf (g.app d t))
    -- Note that `c0` is a monomorphism on points (by `hf0Faithful`)!
    have hc0_inj : ∀ {d : Scheme.{u}ᵒᵖ} (w₁ w₂ : RW.space.obj d),
        c0.app d w₁ = c0.app d w₂ → w₁ = w₂ := by
      intro d w₁ w₂ hw
      obtain ⟨eX⟩ := (RX.pointOf_eq_iff).mp hw
      let e1 : (RW.objOf w₁).fst ≅ (RW.objOf w₂).fst :=
        ⟨eX.hom.fst, eX.inv.fst,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eX.hom_inv_id,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eX.inv_hom_id⟩
      let e2 : (RW.objOf w₁).snd ≅ (RW.objOf w₂).snd :=
        ⟨eX.hom.snd, eX.inv.snd,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eX.hom_inv_id,
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eX.inv_hom_id⟩
      have hθ : (a0.app ⟨d⟩).toFunctor.map e1.hom ≫ (RW.objOf w₂).iso.hom ≫
            (a0.app ⟨d⟩).toFunctor.map e2.inv = (RW.objOf w₁).iso.hom := by
        let θ1 := (RW.objOf w₁).iso
        let θ2 := (a0.app ⟨d⟩).toFunctor.mapIso e1 ≪≫ (RW.objOf w₂).iso ≪≫
          (a0.app ⟨d⟩).toFunctor.mapIso e2.symm
        have hmap : (f0.app ⟨d⟩).toFunctor.map θ1.hom = (f0.app ⟨d⟩).toFunctor.map θ2.hom := by
          have heXw : (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) ≫
                (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₂).iso.hom =
              (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₁).iso.hom ≫
                (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom) := eX.hom.w
          show (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₁).iso.hom =
            (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom ≫
              (RW.objOf w₂).iso.hom ≫ (a0.app ⟨d⟩).toFunctor.map e2.inv)
          simp only [Functor.map_comp]
          have he2 : (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom) ≫
              (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.inv) = 𝟙 _ := by
            rw [← Functor.map_comp, ← Functor.map_comp, e2.hom_inv_id,
              CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          calc (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₁).iso.hom
              = (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₁).iso.hom ≫
                  ((f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom) ≫
                    (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.inv)) := by
                  rw [he2, Category.comp_id]
            _ = ((f0.app ⟨d⟩).toFunctor.map (RW.objOf w₁).iso.hom ≫
                  (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom)) ≫
                  (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.inv) := by
                  rw [Category.assoc]
            _ = ((f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) ≫
                  (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₂).iso.hom) ≫
                  (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.inv) := by
                  rw [← heXw]
            _ = (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) ≫
                  (f0.app ⟨d⟩).toFunctor.map (RW.objOf w₂).iso.hom ≫
                  (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.inv) := by
                  rw [Category.assoc]
        exact (congrArg Iso.hom (hf0Faithful _ _ θ1 θ2 hmap)).symm
      have hw' : (a0.app ⟨d⟩).toFunctor.map e1.hom ≫ (RW.objOf w₂).iso.hom =
          (RW.objOf w₁).iso.hom ≫ (a0.app ⟨d⟩).toFunctor.map e2.hom := by
        rw [← hθ, Category.assoc, Category.assoc, ← Functor.map_comp, e2.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      rw [← RW.pointOf_objOf w₁, ← RW.pointOf_objOf w₂, RW.pointOf_eq_iff]
      exact ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e1 e2 hw'⟩
    let fstW : yoneda.obj Z ⟶ RW.space := {
      app := fun d => TypeCat.ofHom fun z => RW.pointOf (liftW z)
      naturality := fun d d' u => by
        ext z
        apply hc0_inj
        show c0.app d' (RW.pointOf (liftW ((yoneda.obj Z).map u z))) =
          c0.app d' (RW.space.map u (RW.pointOf (liftW z)))
        have hnat_c0 : c0.app d' (RW.space.map u (RW.pointOf (liftW z))) =
            RX.space.map u (c0.app d (RW.pointOf (liftW z))) :=
          c0.naturality_apply u (RW.pointOf (liftW z))
        rw [hnat_c0, hliftW_spec, hliftW_spec]
        have hnat_s : (yoneda.map sndZ).app d' ((yoneda.obj Z).map u z) =
            (yoneda.obj B).map u ((yoneda.map sndZ).app d z) :=
          (yoneda.map sndZ).naturality_apply u z
        rw [hnat_s]
        exact g.naturality_apply u ((yoneda.map sndZ).app d z)
    }
    have hcommW : fstW ≫ c0 = yoneda.map sndZ ≫ g := by
      ext d z
      exact hliftW_spec z
    have hpbW : CategoryTheory.IsPullback fstW (yoneda.map sndZ) c0 g := by
      refine CategoryTheory.IsPullback.of_isLimit
        (CategoryTheory.Limits.PullbackCone.isLimitAux'
          (CategoryTheory.Limits.PullbackCone.mk fstW (yoneda.map sndZ) hcommW)
          (fun s => ?_))
      have hs_eq : ∀ {d : Scheme.{u}ᵒᵖ} (x : s.pt.obj d),
          p1.app d (s.snd.app d x) = p2.app d (s.snd.app d x) := by
        intro d x
        rw [hLiftIff]
        have hcs : RX.pointOf (mapObj (RW.objOf (s.fst.app d x))) =
            RX.pointOf (RX.objOf (g.app d (s.snd.app d x))) := by
          rw [RX.pointOf_objOf]
          exact congrArg (fun m : s.pt ⟶ RX.space => m.app d x) s.condition
        obtain ⟨eX⟩ := (RX.pointOf_eq_iff).mp hcs
        let e1 : (RW.objOf (s.fst.app d x)).fst ≅ (RX.objOf (g.app d (s.snd.app d x))).fst :=
          ⟨eX.hom.fst, eX.inv.fst,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eX.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eX.inv_hom_id⟩
        let e2 : (RW.objOf (s.fst.app d x)).snd ≅ (RX.objOf (g.app d (s.snd.app d x))).snd :=
          ⟨eX.hom.snd, eX.inv.snd,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eX.hom_inv_id,
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eX.inv_hom_id⟩
        refine ⟨(a0.app ⟨d⟩).toFunctor.mapIso e1.symm ≪≫ (RW.objOf (s.fst.app d x)).iso ≪≫
          (a0.app ⟨d⟩).toFunctor.mapIso e2, ?_⟩
        have hw : (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) ≫
              (RX.objOf (g.app d (s.snd.app d x))).iso.hom =
            (f0.app ⟨d⟩).toFunctor.map (RW.objOf (s.fst.app d x)).iso.hom ≫
              (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom) := eX.hom.w
        show (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.inv ≫
            (RW.objOf (s.fst.app d x)).iso.hom ≫ (a0.app ⟨d⟩).toFunctor.map e2.hom) =
          (RX.objOf (g.app d (s.snd.app d x))).iso.hom
        simp only [Functor.map_comp]
        have he1 : (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.inv) ≫
            (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) = 𝟙 _ := by
          rw [← Functor.map_comp, ← Functor.map_comp, e1.inv_hom_id,
            CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        have h1 : (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.inv) ≫
              (f0.app ⟨d⟩).toFunctor.map (RW.objOf (s.fst.app d x)).iso.hom ≫
              (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e2.hom) =
            (f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.inv) ≫
              ((f0.app ⟨d⟩).toFunctor.map ((a0.app ⟨d⟩).toFunctor.map e1.hom) ≫
                (RX.objOf (g.app d (s.snd.app d x))).iso.hom) :=
          congrArg (fun m => (f0.app ⟨d⟩).toFunctor.map
            ((a0.app ⟨d⟩).toFunctor.map e1.inv) ≫ m) hw.symm
        exact h1.trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (RX.objOf (g.app d (s.snd.app d x))).iso.hom) he1).trans
            (Category.id_comp _)))
      let p1s : s.pt ⟶ R.space := s.snd ≫ p1
      have hp1s : p1s ≫ CategoryTheory.Limits.pullback.diagonal R.toBase = s.snd ≫ pairP := by
        apply CategoryTheory.Limits.pullback.hom_ext
        · simp only [Category.assoc, CategoryTheory.Limits.pullback.diagonal_fst, Category.comp_id,
            CategoryTheory.Limits.pullback.lift_fst, p1s, pairP]
        · simp only [Category.assoc, CategoryTheory.Limits.pullback.diagonal_snd, Category.comp_id,
            CategoryTheory.Limits.pullback.lift_snd, p1s, pairP]
          ext d x
          exact hs_eq x
      let l : s.pt ⟶ yoneda.obj Z := hpbZ.lift p1s s.snd hp1s
      refine ⟨l, ?_, hpbZ.lift_snd _ _ _, ?_⟩
      · ext d x
        apply hc0_inj
        calc c0.app d ((l ≫ fstW).app d x)
            = ((l ≫ fstW) ≫ c0).app d x := rfl
          _ = (l ≫ yoneda.map sndZ ≫ g).app d x := by rw [Category.assoc, hcommW]
          _ = (s.snd ≫ g).app d x := by rw [← Category.assoc, hpbZ.lift_snd]
          _ = (s.fst ≫ c0).app d x := by rw [s.condition]
          _ = c0.app d (s.fst.app d x) := rfl
      · intro l' _ hl2'
        have : Mono (yoneda.map sndZ) := inferInstance
        apply (cancel_mono (yoneda.map sndZ)).mp
        exact hl2'.trans (hpbZ.lift_snd _ _ _).symm
    exact ⟨Z, fstW, sndZ, hpbW, hsndZopen⟩
  -- Step 3: Induce `c : RW.isomSpace ⟶ RX.isomSpace` on equalizers.
  let eIsoW : RW.isomSpace ≅ CategoryTheory.Limits.equalizer RW.toSource RW.toBase :=
    eqToIso (SpaceRep.isomSpace_eq RW)
  let eIsoX : RX.isomSpace ≅ CategoryTheory.Limits.equalizer RX.toSource RX.toBase :=
    eqToIso (SpaceRep.isomSpace_eq RX)
  let ιW : RW.isomSpace ⟶ RW.space :=
    eIsoW.hom ≫ CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase
  let ιX : RX.isomSpace ⟶ RX.space :=
    eIsoX.hom ≫ CategoryTheory.Limits.equalizer.ι RX.toSource RX.toBase
  have hιW_cond : ιW ≫ RW.toSource = ιW ≫ RW.toBase := by
    simp only [ιW, Category.assoc, CategoryTheory.Limits.equalizer.condition]
  have hιX_cond : ιX ≫ RX.toSource = ιX ≫ RX.toBase := by
    simp only [ιX, Category.assoc, CategoryTheory.Limits.equalizer.condition]
  have hc0eq : (ιW ≫ c0) ≫ RX.toSource = (ιW ≫ c0) ≫ RX.toBase := by
    rw [Category.assoc ιW c0 RX.toSource, hc0Source, Category.assoc ιW c0 RX.toBase, hc0Base]
    exact hιW_cond
  let c : RW.isomSpace ⟶ RX.isomSpace :=
    CategoryTheory.Limits.equalizer.lift (ιW ≫ c0) hc0eq ≫ eIsoX.inv
  have hc_ι : c ≫ ιX = ιW ≫ c0 := by
    simp only [c, ιX, Category.assoc, Iso.inv_hom_id_assoc,
      CategoryTheory.Limits.equalizer.lift_ι]
  have hιW_toBase : RW.isomToBase = ιW ≫ RW.toBase := by
    have h1 := SpaceRep.isomToBase_eq RW
    have h2 : ∀ (P : SchemePresheaf.{u}) (hP : P = CategoryTheory.Limits.equalizer RW.toSource RW.toBase)
        (b : P ⟶ yoneda.obj U0),
        (b = eqToHom hP ≫ CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase ≫ RW.toBase) →
        b = eqToHom hP ≫ CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase ≫ RW.toBase :=
      fun _ _ _ h => h
    exact h1.trans (by
      change CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase ≫ RW.toBase =
        (eqToHom (SpaceRep.isomSpace_eq RW) ≫
          CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase) ≫ RW.toBase
      rw [Category.assoc]
      exact (Category.id_comp _).symm)
  have hιX_toBase : RX.isomToBase = ιX ≫ RX.toBase := by
    exact (SpaceRep.isomToBase_eq RX).trans (by
      change CategoryTheory.Limits.equalizer.ι RX.toSource RX.toBase ≫ RX.toBase =
        (eqToHom (SpaceRep.isomSpace_eq RX) ≫
          CategoryTheory.Limits.equalizer.ι RX.toSource RX.toBase) ≫ RX.toBase
      rw [Category.assoc]
      exact (Category.id_comp _).symm)
  have hc_base : c ≫ RX.isomToBase = RW.isomToBase := by
    rw [hιX_toBase, hιW_toBase, ← Category.assoc, hc_ι, Category.assoc, hc0Base]
  have hc_pb : CategoryTheory.IsPullback ιW c c0 ιX := by
    refine CategoryTheory.IsPullback.of_isLimit
      (CategoryTheory.Limits.PullbackCone.isLimitAux'
        (CategoryTheory.Limits.PullbackCone.mk ιW c hc_ι.symm)
        (fun s => ?_))
    have hs_eq : s.fst ≫ RW.toSource = s.fst ≫ RW.toBase := by
      calc s.fst ≫ RW.toSource = (s.fst ≫ c0) ≫ RX.toSource := by rw [Category.assoc, hc0Source]
        _ = (s.snd ≫ ιX) ≫ RX.toSource := by rw [s.condition]
        _ = s.snd ≫ (ιX ≫ RX.toSource) := Category.assoc _ _ _
        _ = s.snd ≫ (ιX ≫ RX.toBase) := by rw [hιX_cond]
        _ = (s.snd ≫ ιX) ≫ RX.toBase := (Category.assoc _ _ _).symm
        _ = (s.fst ≫ c0) ≫ RX.toBase := by rw [← s.condition]
        _ = s.fst ≫ RW.toBase := by rw [Category.assoc, hc0Base]
    let l : s.pt ⟶ RW.isomSpace :=
      CategoryTheory.Limits.equalizer.lift s.fst hs_eq ≫ eIsoW.inv
    have hl1 : l ≫ ιW = s.fst := by
      simp only [l, ιW, Category.assoc, Iso.inv_hom_id_assoc,
        CategoryTheory.Limits.equalizer.lift_ι]
    refine ⟨l, hl1, ?_, ?_⟩
    · apply (cancel_mono ιX).mp
      show (l ≫ c) ≫ ιX = s.snd ≫ ιX
      rw [Category.assoc, hc_ι, ← Category.assoc, hl1, s.condition]
    · intro l' hl1' _
      apply (cancel_mono ιW).mp
      exact hl1'.trans hl1.symm
  have hcopen : (@IsOpenImmersion).presheaf c := by
    refine MorphismProperty.relative.of_exists (fun {B} g => ?_)
    obtain ⟨Z, sndZ, fstZ, hpbZ⟩ := hc0open.rep (g ≫ ιX)
    have hsndZopen : IsOpenImmersion sndZ := hc0open.property _ fstZ sndZ hpbZ
    let lZ : yoneda.obj Z ⟶ RW.isomSpace := hc_pb.lift fstZ (yoneda.map sndZ ≫ g) (by
      rw [Category.assoc]; exact hpbZ.w)
    refine ⟨Z, lZ, sndZ, ?_, hsndZopen⟩
    refine CategoryTheory.IsPullback.of_isLimit
      (CategoryTheory.Limits.PullbackCone.isLimitAux'
        (CategoryTheory.Limits.PullbackCone.mk lZ (yoneda.map sndZ) (hc_pb.lift_snd _ _ _))
        (fun s => ?_))
    let ls := hpbZ.lift (s.fst ≫ ιW) s.snd (by
      rw [Category.assoc, ← hc_ι, ← Category.assoc, s.condition, Category.assoc])
    refine ⟨ls, ?_, hpbZ.lift_snd _ _ _, ?_⟩
    · apply (cancel_mono ιW).mp
      show (ls ≫ lZ) ≫ ιW = s.fst ≫ ιW
      rw [Category.assoc, hc_pb.lift_fst, hpbZ.lift_fst]
    · intro ls' _ hls2'
      have : Mono (yoneda.map sndZ) := inferInstance
      apply (cancel_mono (yoneda.map sndZ)).mp
      exact hls2'.trans (hpbZ.lift_snd _ _ _).symm
  refine ⟨c, hcopen, hc_base, ?_⟩
  intro S σ θ
  have hιinj : ∀ ξ η : RX.isomSpace.obj (op S),
      ιX.app (op S) ξ = ιX.app (op S) η → ξ = η := by
    intro ξ η hξη
    have hmap : yonedaEquiv.symm ξ ≫ ιX = yonedaEquiv.symm η ≫ ιX := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hξη
    have h2 := (cancel_mono ιX).mp hmap
    exact (Equiv.apply_symm_apply yonedaEquiv ξ).symm.trans
      ((congrArg yonedaEquiv h2).trans (Equiv.apply_symm_apply yonedaEquiv η))
  apply hιinj
  have h1 : ιX.app (op S) (c.app (op S) (isomPointOfIso RW σ θ)) =
      c0.app (op S) (ιW.app (op S) (isomPointOfIso RW σ θ)) :=
    congrArg (fun m : RW.isomSpace ⟶ RX.space => m.app (op S) (isomPointOfIso RW σ θ)) hc_ι
  have hιW_eq : ιW.app (op S) (isomPointOfIso RW σ θ) =
      (CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase).app (op S)
        (isomPointOfIso RW σ θ) := by
    change (CategoryTheory.Limits.equalizer.ι RW.toSource RW.toBase).app (op S)
      ((eqToHom (SpaceRep.isomSpace_eq RW)).app (op S) (isomPointOfIso RW σ θ)) = _
    congr 1
  have hιX_eq : ∀ ξ, ιX.app (op S) ξ =
      (CategoryTheory.Limits.equalizer.ι RX.toSource RX.toBase).app (op S) ξ := by
    intro ξ
    change (CategoryTheory.Limits.equalizer.ι RX.toSource RX.toBase).app (op S)
      ((eqToHom (SpaceRep.isomSpace_eq RX)).app (op S) ξ) = _
    congr 1
  rw [h1, hιW_eq, (isomPointOfIso_spec RW σ θ).1, hιX_eq, (isomPointOfIso_spec RX σ _).1]
  show RX.pointOf (mapObj (RW.objOf (RW.pointOf ⟨ULift.up (Discrete.mk σ),
      ULift.up (Discrete.mk σ), θ⟩))) =
    RX.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ),
      (f0.app ⟨op S⟩).toFunctor.mapIso θ⟩
  rw [RX.pointOf_eq_iff]
  obtain ⟨eW⟩ := (RW.pointOf_eq_iff).mp (RW.pointOf_objOf
    (RW.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩))
  let e1 : (RW.objOf (RW.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩)).fst ≅
      ULift.up (Discrete.mk σ) :=
    ⟨eW.hom.fst, eW.inv.fst,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eW.hom_inv_id,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eW.inv_hom_id⟩
  let e2 : (RW.objOf (RW.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩)).snd ≅
      ULift.up (Discrete.mk σ) :=
    ⟨eW.hom.snd, eW.inv.snd,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eW.hom_inv_id,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eW.inv_hom_id⟩
  refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso e1 e2 ?_⟩
  show (f0.app ⟨op S⟩).toFunctor.map ((a0.app ⟨op S⟩).toFunctor.map e1.hom) ≫
      (f0.app ⟨op S⟩).toFunctor.map θ.hom =
    (f0.app ⟨op S⟩).toFunctor.map
      (RW.objOf (RW.pointOf ⟨ULift.up (Discrete.mk σ), ULift.up (Discrete.mk σ), θ⟩)).iso.hom ≫
      (f0.app ⟨op S⟩).toFunctor.map ((a0.app ⟨op S⟩).toFunctor.map e2.hom)
  simpa only [CategoryTheory.Functor.map_comp] using
    congrArg (f0.app ⟨op S⟩).toFunctor.map eW.hom.w

/-- Given any morphism `a0 : h_U0 ⟶ W0` and a representable, etale morphism
`f0 : W0 ⟶ X` to an algebraic stack `X` with finite inertia, there is an open
subscheme `U` of `U0`, still open in an affine scheme, such that for every
scheme `T` and map `u : T ⟶ U0`, the map `u` factors through `U` if and only if
`f0` induces a bijection on the automorphism groups of the pullback to every
`S ⟶ T` of the object of `W0` obtained from `u` via `a0` (Stacks Project, Tag
0DUA, pulled back along `a0`). -/
@[blueprint "finite_inertia_slice_stabilizer_locus_characterization"]
theorem finiteInertia_sliceStabilizerLocus_characterization (X W0 : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (hU0open : ∃ (A : Scheme.{u}) (i : U0 ⟶ A), IsAffine A ∧ IsOpenImmersion i)
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (f0 : StackInGroupoids.Hom W0 X)
    (hf0et : IsRepresentableWith (HoldsViaSome @Etale) f0) :
    ∃ (U : Scheme.{u}) (o : U ⟶ U0) (A : Scheme.{u}) (i : U ⟶ A),
      IsOpenImmersion o ∧ IsAffine A ∧ IsOpenImmersion i ∧
      ∀ (T : Scheme.{u}) (u : T ⟶ U0),
        (∃ w : T ⟶ U, w ≫ o = u) ↔
        ∀ (S : Scheme.{u}) (g : S ⟶ T),
          Function.Bijective
            (fun (α : ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ⟶
              ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))) =>
              (f0.app ⟨op S⟩).toFunctor.map α) := by
  classical
  -- Step 1: Obtain `RW : SpaceRep a0 a0` and `RX : SpaceRep (a0.vcomp f0) (a0.vcomp f0)`.
  obtain ⟨RW, _⟩ := ((isRepresentableWith_iff a0).mp (hW0.diagonal U0 a0)).2.2 U0 a0
  obtain ⟨RX, _⟩ := ((isRepresentableWith_iff (a0.vcomp f0)).mp
    (hX.diagonal U0 (a0.vcomp f0))).2.2 U0 (a0.vcomp f0)
  -- Step 2: Obtain the open immersion `c : RW.isomSpace ⟶ RX.isomSpace` over `U0`.
  obtain ⟨c, hcopen, hcbase, hcpts⟩ := exists_isomComparison_open U0 a0 f0 hf0et RW RX
  -- Step 3: Represent `RX.isomSpace` by a scheme `Z` finite over `U0`.
  obtain ⟨Z, f, hfinf, ε, hε⟩ := exists_finiteScheme_isomSpace RX (hI U0 (a0.vcomp f0) RX)
  haveI : IsFinite f := hfinf
  haveI : UniversallyClosed f := inferInstance
  -- Step 4: Pull back `c` along `ε.hom : yoneda.obj Z ⟶ RX.isomSpace` to get an open `j : V ⟶ Z`.
  obtain ⟨V, j, fstV, hpbV⟩ := hcopen.rep ε.hom
  haveI : IsOpenImmersion j := hcopen.property ε.hom fstV j hpbV
  -- Step 5: `f` is a closed map, so `f((range j)ᶜ)` is closed; let `U` be its open complement.
  have hclMap : IsClosedMap f.base :=
    AlgebraicGeometry.UniversallyClosed.universally_isClosedMap (𝟙 Z) (𝟙 U0) f
      (CategoryTheory.IsPullback.of_id_snd)
  have hKclosed : IsClosed (Set.range j.base)ᶜ :=
    j.isOpenEmbedding.isOpen_range.isClosed_compl
  have hUopen : IsOpen (f.base '' (Set.range j.base)ᶜ)ᶜ :=
    (hclMap _ hKclosed).isOpen_compl
  let Uo : U0.Opens := ⟨(f.base '' (Set.range j.base)ᶜ)ᶜ, hUopen⟩
  let o : Uo.toScheme ⟶ U0 := Uo.ι
  obtain ⟨A, i0, hAaff, hi0open⟩ := hU0open
  have : IsOpenImmersion o := inferInstance
  have : IsOpenImmersion i0 := hi0open
  have : IsOpenImmersion (o ≫ i0) := inferInstance
  -- Key helper: `c.app (op S)` is surjective on the fiber over `σ : S ⟶ U0` iff every lift
  -- `z : S ⟶ Z` with `z ≫ f = σ` lands in `Set.range j`.
  have hFibSurjIff : ∀ (S : Scheme.{u}) (σ : S ⟶ U0),
      (∀ ξ : RX.isomSpace.obj (op S), RX.isomToBase.app (op S) ξ = σ →
        ∃ η : RW.isomSpace.obj (op S), c.app (op S) η = ξ) ↔
      (∀ z : S ⟶ Z, z ≫ f = σ → Set.range z.base ⊆ Set.range j.base) := by
    intro S σ
    constructor
    · intro hsurj z hzf
      let ξ : RX.isomSpace.obj (op S) := ε.hom.app (op S) (yonedaEquiv (yoneda.map z))
      have hξbase : RX.isomToBase.app (op S) ξ = σ := by
        have h1 : (yoneda.map z ≫ ε.hom ≫ RX.isomToBase).app (op S) (𝟙 S) =
            (yoneda.map (z ≫ f)).app (op S) (𝟙 S) := by
          rw [hε, Functor.map_comp]
        have h1 : (yoneda.map z ≫ ε.hom ≫ RX.isomToBase).app (op S) (𝟙 S) =
            (yoneda.map (z ≫ f)).app (op S) (𝟙 S) := by
          rw [hε, Functor.map_comp]
        rw [hzf] at h1
        exact h1.trans (Category.id_comp σ)
      obtain ⟨η, hη⟩ := hsurj ξ hξbase
      let l : yoneda.obj S ⟶ yoneda.obj V := hpbV.lift (yonedaEquiv.symm η) (yoneda.map z) (by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hη)
      let v : S ⟶ V := yoneda.preimage l
      have hvj : v ≫ j = z := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage]
        exact hpbV.lift_snd _ _ _
      rintro _ ⟨s, rfl⟩
      exact ⟨v.base s, by rw [← hvj]; rfl⟩
    · intro hrange ξ hξbase
      let z : S ⟶ Z := yoneda.preimage (yonedaEquiv.symm ξ ≫ ε.inv)
      have hzf : z ≫ f = σ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage, Category.assoc]
        have hinv : ε.inv ≫ yoneda.map f = RX.isomToBase := by
          rw [CategoryTheory.Iso.inv_comp_eq, hε]
        rw [hinv]
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hξbase]
        rfl
      let v : S ⟶ V := AlgebraicGeometry.IsOpenImmersion.lift j z (hrange z hzf)
      have hvj : v ≫ j = z := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
      let η : RW.isomSpace.obj (op S) := fstV.app (op S) v
      refine ⟨η, ?_⟩
      have h1 : yoneda.map v ≫ fstV ≫ c = yoneda.map z ≫ ε.hom := by
        rw [hpbV.w, ← Category.assoc, ← Functor.map_comp, hvj]
      have h2 := congrArg (fun m : yoneda.obj S ⟶ RX.isomSpace => m.app (op S) (𝟙 S)) h1
      have h3 : yoneda.map z ≫ ε.hom = yonedaEquiv.symm ξ := by
        rw [yoneda.map_preimage, Category.assoc, ε.inv_hom_id, Category.comp_id]
      have h4 : (yoneda.map z ≫ ε.hom).app (op S) (𝟙 S) = ξ := by
        rw [h3]; exact Equiv.apply_symm_apply yonedaEquiv ξ
      exact h2.trans h4
  -- Relate `Function.Bijective` on endomorphisms of the pulled-back object to fiber surjectivity of `c`.
  have hBijIff : ∀ (T : Scheme.{u}) (u : T ⟶ U0) (S : Scheme.{u}) (g : S ⟶ T),
      Function.Bijective
        (fun (α : ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ⟶
          ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))) =>
          (f0.app ⟨op S⟩).toFunctor.map α) ↔
      (∀ ξ : RX.isomSpace.obj (op S), RX.isomToBase.app (op S) ξ = g ≫ u →
        ∃ η : RW.isomSpace.obj (op S), c.app (op S) η = ξ) := by
    intro T u S g
    let σ : S ⟶ U0 := g ≫ u
    let obj1 := (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
        ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))
    let obj2 := (a0.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ))
    have hσeq : g ≫ (𝟙 T ≫ u) = σ := by rw [Category.id_comp]
    let eObj : obj1 ≅ obj2 :=
      ⟨(a0.naturality g.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T ≫ u))),
        (a0.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T ≫ u))),
        Cat.Hom.inv_hom_id_toNatTrans_app _ _,
        Cat.Hom.hom_inv_id_toNatTrans_app _ _⟩ ≪≫
      (a0.app ⟨op S⟩).toFunctor.mapIso (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hσeq))
    let feObj := (f0.app ⟨op S⟩).toFunctor.mapIso eObj
    -- Transfer `Function.Bijective` along `eObj` from `obj1` to `obj2`.
    have hTransf : Function.Bijective (fun α : obj1 ⟶ obj1 => (f0.app ⟨op S⟩).toFunctor.map α) ↔
        Function.Bijective (fun α : obj2 ⟶ obj2 => (f0.app ⟨op S⟩).toFunctor.map α) := by
      let φW : (obj1 ⟶ obj1) ≃ (obj2 ⟶ obj2) :=
        { toFun := fun α => eObj.inv ≫ α ≫ eObj.hom
          invFun := fun β => eObj.hom ≫ β ≫ eObj.inv
          left_inv := fun α => by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
            exact Iso.hom_inv_id_assoc eObj α
          right_inv := fun β => by
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
            exact Iso.inv_hom_id_assoc eObj β }
      let φX : ((f0.app ⟨op S⟩).toFunctor.obj obj1 ⟶ (f0.app ⟨op S⟩).toFunctor.obj obj1) ≃
          ((f0.app ⟨op S⟩).toFunctor.obj obj2 ⟶ (f0.app ⟨op S⟩).toFunctor.obj obj2) :=
        { toFun := fun α => feObj.inv ≫ α ≫ feObj.hom
          invFun := fun β => feObj.hom ≫ β ≫ feObj.inv
          left_inv := fun α => by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
            exact Iso.hom_inv_id_assoc feObj α
          right_inv := fun β => by
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
            exact Iso.inv_hom_id_assoc feObj β }
      have hsq : ∀ α : obj1 ⟶ obj1,
          φX ((f0.app ⟨op S⟩).toFunctor.map α) = (f0.app ⟨op S⟩).toFunctor.map (φW α) := by
        intro α
        show feObj.inv ≫ (f0.app ⟨op S⟩).toFunctor.map α ≫ feObj.hom =
          (f0.app ⟨op S⟩).toFunctor.map (eObj.inv ≫ α ≫ eObj.hom)
        simp only [Functor.map_comp, feObj, Functor.mapIso_inv, Functor.mapIso_hom]
      have hcomp := (Function.Bijective.of_comp_iff' φX.bijective
        (fun α : obj1 ⟶ obj1 => (f0.app ⟨op S⟩).toFunctor.map α)).symm
      rw [hcomp]
      have hfun : (φX ∘ fun α : obj1 ⟶ obj1 => (f0.app ⟨op S⟩).toFunctor.map α) =
          (fun β : obj2 ⟶ obj2 => (f0.app ⟨op S⟩).toFunctor.map β) ∘ φW :=
        funext hsq
      rw [hfun, Function.Bijective.of_comp_iff _ φW.bijective]
    rw [hTransf]
    -- Since `W0` and `X` are groupoid-valued, endomorphisms equal automorphisms.
    haveI : IsGroupoid (W0.toSchPseudofunctor.obj ⟨op S⟩) := W0.isGroupoid S
    haveI : IsGroupoid (X.toSchPseudofunctor.obj ⟨op S⟩) := X.isGroupoid S
    let isoEquivW : (obj2 ≅ obj2) ≃ (obj2 ⟶ obj2) :=
      { toFun := Iso.hom
        invFun := fun α => asIso α
        left_inv := fun θ => Iso.ext rfl
        right_inv := fun α => rfl }
    let isoEquivX : ((f0.app ⟨op S⟩).toFunctor.obj obj2 ≅ (f0.app ⟨op S⟩).toFunctor.obj obj2) ≃
        ((f0.app ⟨op S⟩).toFunctor.obj obj2 ⟶ (f0.app ⟨op S⟩).toFunctor.obj obj2) :=
      { toFun := Iso.hom
        invFun := fun α => asIso α
        left_inv := fun θ => Iso.ext rfl
        right_inv := fun α => rfl }
    have hIsoBij : Function.Bijective (fun α : obj2 ⟶ obj2 => (f0.app ⟨op S⟩).toFunctor.map α) ↔
        Function.Bijective (fun θ : obj2 ≅ obj2 => (f0.app ⟨op S⟩).toFunctor.mapIso θ) := by
      have h1 := (Function.Bijective.of_comp_iff' isoEquivX.bijective
        (fun θ : obj2 ≅ obj2 => (f0.app ⟨op S⟩).toFunctor.mapIso θ)).symm
      rw [h1]
      have h2 : (isoEquivX ∘ fun θ : obj2 ≅ obj2 => (f0.app ⟨op S⟩).toFunctor.mapIso θ) =
          (fun α : obj2 ⟶ obj2 => (f0.app ⟨op S⟩).toFunctor.map α) ∘ isoEquivW := rfl
      rw [h2, Function.Bijective.of_comp_iff _ isoEquivW.bijective]
    rw [hIsoBij]
    -- Helper: `c.app (op S)` is injective (pull back the open immersion `c` along a point).
    have hc_inj : Function.Injective (c.app (op S)) := by
      intro η₁ η₂ hη
      obtain ⟨Z', j', fst', hpb'⟩ := hcopen.rep (yonedaEquiv.symm (c.app (op S) η₁))
      have : IsOpenImmersion j' := hcopen.property _ fst' j' hpb'
      let l1 : yoneda.obj S ⟶ yoneda.obj Z' := hpb'.lift (yonedaEquiv.symm η₁) (𝟙 _) (by
        rw [Category.id_comp]
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      let l2 : yoneda.obj S ⟶ yoneda.obj Z' := hpb'.lift (yonedaEquiv.symm η₂) (𝟙 _) (by
        rw [Category.id_comp]
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hη])
      have hl12 : l1 = l2 := by
        have : Mono (yoneda.map j') := inferInstance
        apply (cancel_mono (yoneda.map j')).mp
        rw [hpb'.lift_snd, hpb'.lift_snd]
      have hfst : yonedaEquiv.symm η₁ = yonedaEquiv.symm η₂ := by
        have hh := congrArg (· ≫ fst') hl12
        simpa only [l1, l2, hpb'.lift_fst] using hh
      exact (Equiv.apply_symm_apply yonedaEquiv η₁).symm.trans
        ((congrArg yonedaEquiv hfst).trans (Equiv.apply_symm_apply yonedaEquiv η₂))
    constructor
    · intro hbij ξ hξbase
      obtain ⟨θX, hθX⟩ := (isomPointOfIso_spec RX σ (Iso.refl _)).2.2.2 ξ hξbase
      obtain ⟨θW, hθW⟩ := hbij.2 θX
      refine ⟨isomPointOfIso RW σ θW, ?_⟩
      rw [hcpts S σ θW]
      have hθW' : (show ((a0.vcomp f0).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ)) ≅
            ((a0.vcomp f0).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk σ)) from
            (f0.app ⟨op S⟩).toFunctor.mapIso θW) = θX := hθW
      rw [hθW', hθX]
    · intro hsurj
      refine ⟨?_, ?_⟩
      · intro θ₁ θ₂ hθ
        have h1 : c.app (op S) (isomPointOfIso RW σ θ₁) =
            c.app (op S) (isomPointOfIso RW σ θ₂) := by
          rw [hcpts, hcpts]
          exact congrArg (isomPointOfIso RX σ) hθ
        have h2 : isomPointOfIso RW σ θ₁ = isomPointOfIso RW σ θ₂ := hc_inj h1
        exact (isomPointOfIso_spec RW σ θ₂).2.2.1 θ₁ h2
      · intro θX
        have hξbase : RX.isomToBase.app (op S) (isomPointOfIso RX σ θX) = σ :=
          (isomPointOfIso_spec RX σ θX).2.1
        obtain ⟨η, hη⟩ := hsurj (isomPointOfIso RX σ θX) hξbase
        have hηbase : RW.isomToBase.app (op S) η = σ := by
          rw [← hcbase]
          change RX.isomToBase.app (op S) (c.app (op S) η) = σ
          rw [hη, hξbase]
        obtain ⟨θW, hθW⟩ := (isomPointOfIso_spec RW σ (Iso.refl _)).2.2.2 η hηbase
        refine ⟨θW, ?_⟩
        apply (isomPointOfIso_spec RX σ θX).2.2.1
        exact (hcpts S σ θW).symm.trans (by rw [hθW, hη])
  -- Step 6: Assemble the characterization of `U`.
  refine ⟨Uo.toScheme, o, A, o ≫ i0, inferInstance, hAaff, inferInstance, ?_⟩
  intro T u
  constructor
  · rintro ⟨w, hw⟩ S g
    rw [hBijIff, hFibSurjIff]
    intro z hzf
    rintro _ ⟨s, rfl⟩
    by_contra hs
    have hmem : f.base (z.base s) ∈ f.base '' (Set.range j.base)ᶜ := ⟨z.base s, hs, rfl⟩
    have hfz : f.base (z.base s) = o.base ((g ≫ w).base s) := by
      have hh : z ≫ f = (g ≫ w) ≫ o := by rw [hzf, Category.assoc, hw]
      exact congrArg (fun m : S ⟶ U0 => m.base s) hh
    have hin : f.base (z.base s) ∈ (Uo : Set U0) := by
      rw [hfz]
      exact ((g ≫ w).base s).2
    exact hin hmem
  · intro hall
    have hrange : Set.range u.base ⊆ Set.range o.base := by
      rintro _ ⟨t, rfl⟩
      rw [AlgebraicGeometry.Scheme.Opens.range_ι]
      rintro ⟨x, hxK, hfx⟩
      -- Consider the pullback `S := pullback f u` and its projection `g : S ⟶ T`.
      let S : Scheme.{u} := CategoryTheory.Limits.pullback f u
      let z : S ⟶ Z := CategoryTheory.Limits.pullback.fst f u
      let g : S ⟶ T := CategoryTheory.Limits.pullback.snd f u
      have hsub := ((hFibSurjIff S (g ≫ u)).mp ((hBijIff T u S g).mp (hall S g))) z
        (CategoryTheory.Limits.pullback.condition)
      -- There is a point `s ∈ S` mapping to `x ∈ Z` and `t ∈ T` (since `f(x) = u(t)`).
      obtain ⟨s, hsx, _⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x t hfx
      exact hxK (hsub ⟨s, hsx⟩)
    exact ⟨AlgebraicGeometry.IsOpenImmersion.lift o u hrange,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _⟩

end HodgeAtoms.Stack
