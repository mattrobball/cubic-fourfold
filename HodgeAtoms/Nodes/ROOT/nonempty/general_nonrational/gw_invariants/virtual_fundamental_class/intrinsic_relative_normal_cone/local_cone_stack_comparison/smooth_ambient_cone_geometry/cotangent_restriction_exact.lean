module

public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.pullback_locally_split
import StacksFrontier.AlgebraicGeometry.Modules.LocallySplitShortExact
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.vector_bundle_dual_exact

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On a commutative square `i' ≫ q = h ≫ i` with `i, i'` closed immersions, `h` étale,
and `q : P' ⟶ P` smooth over a smooth ambient map into an algebraic stack `S`, the
restricted degree-zero relative cotangent sequence `0 → h^* V --dq--> V' --rq--> Vq → 0`
on `U'` is short exact. -/
@[blueprint "cotangent_restriction_exact"]
theorem cotangentRestrictionExact
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' U U' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (_hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (eq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.toSchPseudofunctor)
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules) (Ωq : P'.Modules)
    (_hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
    (_hΩq : Scheme.Modules.isFiniteLocallyFree P' Ωq)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (modelq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Lq := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack P) (schemeStackMap q) hP' hArtinP AQ locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj Lq))
    (μ : (dmStackDerivedPullback (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP')
    (hμ : μ = (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS hS p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP locP').val)
    (Ωmap : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (_hΩmap :
      Ωmap = ((@flatSchemeDegreeZeroComparison P P' q inferInstance locP locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') Ω Ω' model model').choose_spec.choose_spec μ).exists.choose)
    (μq : (dmStackDerivedPullback (schemeStackMap (𝟙 P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
    (hμq : μq = (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) p' (schemeStackMap q) (schemeStackMap (𝟙 P')) p (whiskerRightIso (coneSchemeMapId P') p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP' locP').val)
    (Ωmapq : (Scheme.Modules.pullback (𝟙 P')).obj Ω' ⟶ Ωq)
    (_hΩmapq :
      Ωmapq = ((@flatSchemeDegreeZeroComparison P' P' (𝟙 P') inferInstance locP' locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP') Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose) :
    let dq : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj Ω) ⟶
        (Scheme.Modules.pullback i').obj Ω' :=
      (Scheme.Modules.pullbackComp h i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫
        (Scheme.Modules.pullback i').map Ωmap
    let rq : (Scheme.Modules.pullback i').obj Ω' ⟶ (Scheme.Modules.pullback i').obj Ωq :=
      (Scheme.Modules.pullback i').map
        ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq)
    ∃ (w : dq ≫ rq = 0), (ShortComplex.mk dq rq w).ShortExact := by
  obtain ⟨w₀, hEx⟩ :=
    cotangentSmoothExact (hS := hS) (p := p) (p' := p') (q := q) (overS := overS)
      (a := a) (atlasP := atlasP) (Ω := Ω) (Ω' := Ω') (Ωq := Ωq)
      (model := model) (model' := model') (modelq := modelq)
      (μ := μ) (_hμ := hμ) (Ωmap := Ωmap) (_hΩmap := _hΩmap)
      (μq := μq) (_hμq := hμq) (Ωmapq := Ωmapq) (_hΩmapq := _hΩmapq)
      (_hp := _hp) (_hp' := _hp') (_hΩ := _hΩ) (_hΩ' := _hΩ') (_hΩq := _hΩq)
  let S₀ : ShortComplex P'.Modules :=
    ShortComplex.mk Ωmap ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq) w₀
  have hEx' : (S₀.map (Scheme.Modules.pullback i')).ShortExact := by
    classical
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
        (R := P'.ringCatSheaf) S₀.X₃ :=
      (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff S₀.X₃).mp
        (isFiniteLocallyFree_stacks_of_tauCeti _hΩq)
    let U : ↥P' → P'.Opens := fun x =>
      (Stacks.AlgebraicGeometry.Scheme.Modules.exists_nonempty_splitting_restrict_of_isFiniteLocallyFree
        S₀ hEx x).choose
    have hU : TopologicalSpace.IsOpenCover U := by
      rw [TopologicalSpace.IsOpenCover]
      apply le_antisymm le_top
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr
        ⟨x, (Stacks.AlgebraicGeometry.Scheme.Modules.exists_nonempty_splitting_restrict_of_isFiniteLocallyFree
          S₀ hEx x).choose_spec.1⟩
    have hsplit : ∀ j,
        Nonempty ((S₀.map (Scheme.Modules.restrictFunctor (U j).ι)).Splitting) := fun j =>
      (Stacks.AlgebraicGeometry.Scheme.Modules.exists_nonempty_splitting_restrict_of_isFiniteLocallyFree
        S₀ hEx j).choose_spec.2
    exact HodgeAtoms.pullback_shortExact_of_locallySplit i' hU S₀ hEx hsplit
  let τ₁' : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj Ω) ⟶
      (Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback q).obj Ω) :=
    (Scheme.Modules.pullbackComp h i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' q).inv.app Ω
  haveI : IsIso τ₁' := by
    dsimp only [τ₁']
    infer_instance
  let dq : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj Ω) ⟶
      (Scheme.Modules.pullback i').obj Ω' :=
    (Scheme.Modules.pullbackComp h i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫
      (Scheme.Modules.pullback i').map Ωmap
  let rq : (Scheme.Modules.pullback i').obj Ω' ⟶ (Scheme.Modules.pullback i').obj Ωq :=
    (Scheme.Modules.pullback i').map
      ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq)
  have hdq : dq = τ₁' ≫ (S₀.map (Scheme.Modules.pullback i')).f := by
    simp only [dq, τ₁', S₀, ShortComplex.map, Category.assoc]
  have hrq : rq = (S₀.map (Scheme.Modules.pullback i')).g := rfl
  have hw : dq ≫ rq = 0 := by
    rw [hdq, hrq, Category.assoc, (S₀.map (Scheme.Modules.pullback i')).zero, comp_zero]
  let T : ShortComplex U'.Modules := ShortComplex.mk dq rq hw
  have hT : T.ShortExact :=
    ShortComplex.shortExact_of_iso
      (show S₀.map (Scheme.Modules.pullback i') ≅ T from
        ShortComplex.isoMk (asIso τ₁').symm (Iso.refl _) (Iso.refl _)
          (by dsimp only [T]; rw [hdq]; simp)
          (by dsimp only [T]; rw [hrq]; simp)) hEx'
  exact ⟨hw, hT⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
