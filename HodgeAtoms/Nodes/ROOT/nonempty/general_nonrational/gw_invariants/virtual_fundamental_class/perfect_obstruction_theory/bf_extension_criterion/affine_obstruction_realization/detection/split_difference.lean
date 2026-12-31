module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.retract_direct

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.base_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.diagonal_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.diagonal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.change_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.change_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pull_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.initial_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalCotangent_isLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
local notation "EtaleRing" T:max => ringCatSheaf (structureSheafCommRing (Rep T))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Delta" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" f:max g:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" f:max g:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option backward.isDefEq.respectTransparency false in
/-- A derivation into the actual ideal factors along a second retraction
after pulling back to the closed subscheme. -/
theorem affineObstruction_split_factor
    {U T : Scheme.{u}} [IsAffine U] [IsAffine T]
    (i : U ⟶ T) (hi : IsSquareZeroThickening i) (p : T ⟶ U) (hp : i ≫ p = 𝟙 U)
    (S : StackInGroupoids.{u}) (q : Rep U ⟶ S.toSchPseudofunctor)
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    (δ : A.cotangentObject (SchemeDM U) hS ⟶ (DerivedCategory.singleFunctor _ 0).obj (comparisonIdeal i)) :
    ∃ (a : T ⟶ U) (_ : i ≫ a = 𝟙 U)
      (ha' : (schemeStackMap i).vcomp (schemeStackMap a) = Pseudofunctor.StrongTrans.id (Rep U))
      (epsQ : (show Rep T ⟶ S.toSchPseudofunctor from (schemeStackMap a).vcomp q) ≅ schemeStackMap p ≫ q)
      (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack U) (schemeStackMap p)),
      let z := (RelativeDmCotangentDescent (SchemeDM U) (SchemeDM T) hS (SchemeDM U).isAlgebraicStack
        q (schemeStackMap p) (schemeStackMap a) q epsQ A B).val
      let F := dmStackDerivedPullback (schemeStackMap i) (SchemeDM T) (SchemeDM U)
      ∃ β : F.obj (B.cotangentObject (SchemeDM T) (SchemeDM U).isAlgebraicStack) ⟶
          (DerivedCategory.singleFunctor _ 0).obj (comparisonIdeal i),
        (dmDerivedPullbackSectionIso (SchemeDM U) (SchemeDM T) (d := schemeStackMap i)
          (g := schemeStackMap a) ha' (A.cotangentObject (SchemeDM U) hS)).hom ≫ δ = F.map z ≫ β := by
  let I : Rep U ⟶ Rep T := schemeStackMap i
  let P : Rep T ⟶ Rep U := schemeStackMap p
  let hU := SchemeDM U
  let hT := SchemeDM T
  let g := 𝟙 (Rep U)
  let h : Rep U ⟶ Rep U := schemeStackMap (𝟙 U)
  let eh : h ≅ g := eqToIso schemeStackMap_id_eq
  let j : h ≫ g ≅ g := (ρ_ h) ≪≫ eh
  let eg : I ≫ P ≅ g := eqToIso ((schemeStackMap_comp_eq i p).symm.trans
    ((congrArg (fun f : U ⟶ U => schemeStackMap f) hp).trans schemeStackMap_id_eq))
  let Y := twoFibreProductStack (X := schemeStack U) (Y := S) (Z := schemeStack T) q (P ≫ q)
  let l : Y.toSchPseudofunctor ⟶ Rep U := Fst q (P ≫ q)
  let r : Y.toSchPseudofunctor ⟶ Rep T := Snd q (P ≫ q)
  let hq := hasSeparatedUnramifiedDiagonal_schemeStack (S := S) q hS
  let hy := squareZeroBaseChange_isDeligneMumford hU.isAlgebraicStack hS q hq (P ≫ q)
  let hY : IsDeligneMumford Y := hy.1
  let := smallEtaleHasDerivedCategory Y
  obtain ⟨u,lu,ru,hu⟩ := (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u})
    q (P ≫ q) (Rep T)).1 P (𝟙 _) (λ_ (P ≫ q)).symm
  obtain ⟨γ,⟨tu⟩⟩ := affineObstruction_point_cell (X := schemeStack U) (S := S) i q
    (P ≫ q) g (I ≫ u) ((α_ I u l) ≪≫ Bicategory.whiskerLeftIso I lu ≪≫ eg)
    ((α_ I u r) ≪≫ Bicategory.whiskerLeftIso I ru ≪≫ (ρ_ I))
  let pt := squareZeroBaseChangedPoint (X := schemeStack U) (S := S) i q g (P ≫ q) γ
  let t := pt.1
  let α : t ≫ l ≅ g := pt.2.1
  let D := twoFibreProductStack (X := Y) (Y := schemeStack T) (Z := Y) r r
  let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford r r hY hT hY
  let C₁ : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T) r :=
    .ofSmoothAtlas hY hT.isAlgebraicStack hT.isAlgebraicStack.nonempty_smoothAtlas.some
  let A₁ : RelativeDmCotangentPresentation (X := Y) (S := D) (Delta r) :=
    .ofSmoothAtlas hY hD.isAlgebraicStack hD.isAlgebraicStack.nonempty_smoothAtlas.some
  let B₀ : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack T) I :=
    .ofSmoothAtlas hU hT.isAlgebraicStack hT.isAlgebraicStack.nonempty_smoothAtlas.some
  let F := dmStackDerivedPullback t hY hU
  let L := A.cotangentObject hU hS
  let y := (RelativeDmCotangentDescent hU hY hS hT.isAlgebraicStack q r l (P ≫ q)
    (twoFibreProductComm.{u,u+1} q (P ≫ q)) A C₁).val ≫ (dmCotangentPresentationIso hY hT r C₁).inv
  have hL := relativeDmCotangent_isLE A hU hS
  have ht := (dmStackDerivedPullback_isTriangulated_isLE t hY hU).2
  have hK := ht 0 _ (dmEtaleCotangentComplex_isLE r hY hT)
  have hΔ := ht (-1) _ (dmEtaleDiagonalCotangent_isLE hY r hy.2 hD)
  let G := dmStackDerivedPullback h hU hU
  let E := (dmEtaleDerivedTwoMorphism hU hU j).app L ≪≫ (dmDerivedPullbackIdentityIso _ hU).app L
  let V := (dmDerivedPullbackCompIso g h hU hU hU).app L ≪≫ G.mapIso
    ((dmEtaleDerivedTwoMorphism hU hU α.symm).app L ≪≫ (dmDerivedPullbackCompIso l t hU hY hU).app L)
  obtain ⟨b₀,hb₀⟩ := affineObstruction_initial_difference
    (dmEtaleDerivedTwoMorphism hU hU eh ≪≫ dmDerivedPullbackIdentityIso _ hU)
    E V (F.map y) hL hK (affineObstruction_base_top hU hS i q hq g (P ≫ q) γ A C₁) δ
  obtain ⟨k,σ,⟨kl⟩,hk⟩ := affineObstruction_diagonal_witness hU.isAlgebraicStack hS i hi
    q hq g (P ≫ q) γ u tu ru hD A₁ B₀ hK hΔ b₀
  let x := k ≫ Snd r r
  obtain ⟨⟨tx⟩,⟨rx⟩⟩ := affineObstruction_diagonal_section (Y := Y) r I t k σ u kl ru
  obtain ⟨a,ha,⟨lx⟩⟩ := affineObstruction_section_restrict (Y := Y) i p hp l x u lu (tx.symm ≪≫ tu)
  let A' : Rep T ⟶ Rep U := schemeStackMap a
  have ha' : I ≫ A' = g := (schemeStackMap_comp_eq i a).symm.trans
    ((congrArg (fun f : U ⟶ U => schemeStackMap f) ha).trans schemeStackMap_id_eq)
  obtain ⟨epsQ,s,k',m,lm,rm,hm,⟨σ'⟩,⟨sd⟩,⟨sm⟩,⟨zm⟩,⟨wm⟩⟩ :=
    affineObstruction_change_pair (S := S) I q P A' eg x u (tx.symm ≪≫ tu) lx rx lu ru hu
  let Z := twoFibreProductStack (X := schemeStack T) (Y := schemeStack U) (Z := schemeStack T) P P
  let d₀ : Z.toSchPseudofunctor ⟶ Rep T := Fst P P
  let b : Z.toSchPseudofunctor ⟶ Rep T := Snd P P
  let hP := hasSeparatedUnramifiedDiagonal_schemeStack (S := schemeStack U) P hU.isAlgebraicStack
  let hz := squareZeroBaseChange_isDeligneMumford hT.isAlgebraicStack hU.isAlgebraicStack P hP P
  let hZ : IsDeligneMumford Z := hz.1
  let := smallEtaleHasDerivedCategory Z
  let D' := twoFibreProductStack (X := Z) (Y := schemeStack T) (Z := Z) b b
  let hD' : IsDeligneMumford D' := dmStackFibreProduct_isDeligneMumford b b hZ hT hZ
  let C₂ : RelativeDmCotangentPresentation (X := Z) (S := schemeStack T) b :=
    .ofSmoothAtlas hZ hT.isAlgebraicStack hT.isAlgebraicStack.nonempty_smoothAtlas.some
  let A₂ : RelativeDmCotangentPresentation (X := Z) (S := D') (Delta b) :=
    .ofSmoothAtlas hZ hD'.isAlgebraicStack hD'.isAlgebraicStack.nonempty_smoothAtlas.some
  let B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack U) P :=
    .ofSmoothAtlas hT hU.isAlgebraicStack hU.isAlgebraicStack.nonempty_smoothAtlas.some
  let et : (show Rep T ⟶ Rep T from schemeStackMap (𝟙 T)) ≅ 𝟙 _ := eqToIso schemeStackMap_id_eq
  let θ := sm ≪≫ tx.symm ≪≫ (λ_ t).symm ≪≫ Bicategory.whiskerRightIso eh.symm t
  let hf := zm ≪≫ kl.symm ≪≫ (λ_ (k ≫ Fst r r)).symm ≪≫ Bicategory.whiskerRightIso et.symm _
  let hs := wm ≪≫ (λ_ x).symm ≪≫ Bicategory.whiskerRightIso et.symm x
  obtain ⟨b',hb'⟩ := affineObstruction_diagonal_factor hi hY hZ r hy.2 hD b hz.2 hD'
    m (𝟙 _) (rm ≪≫ (ρ_ b).symm) t k σ s k' σ' θ
    (affineObstruction_product_thin q (P ≫ q) (Rep U)) hf hs C₁ C₂ A₁ A₂ B₀ hK hΔ
  have hf' := hk.symm.trans hb'
  have hc := affineObstruction_change_descent hU hT hS hY hZ (q := q) (p := P) (a := A')
    (l := l) (r := r) (d := d₀) (b := b) (m := m) epsQ (twoFibreProductComm.{u,u+1} P P)
    (twoFibreProductComm.{u,u+1} q (P ≫ q)) lm rm hm A B C₁ C₂
  let z := (RelativeDmCotangentDescent hU hT hS hU.isAlgebraicStack q P A' q epsQ A B).val
  obtain ⟨β,hβ⟩ := affineObstruction_pull_factor hU hT hY hZ
    (i := I) (a := A') (d := d₀) (s := s) (g := g) (h := h) (l := l) (t := t) (m := m)
    ha' sd j α lm θ (schemeStack_twoCell_eq (Rep U)) y _ _ z δ b' hc (by
      rw [hf'] at hb₀
      simpa only [E, V, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc] using! hb₀)
  exact ⟨a,ha,ha',epsQ,B,β,hβ⟩

set_option backward.isDefEq.respectTransparency false in
/-- A factorization on a section through the cotangent square evaluates
through the two component cotangent maps for any choice of presentation. -/
theorem affineObstruction_evaluate_factor
    {U T S : StackInGroupoids.{u}} (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u+1} (DifferentialStackModules U)]
    [HasDerivedCategory.{u+1} (DifferentialStackModules T)]
    (i : U.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (a p : T.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (ha : i ≫ a = 𝟙 _) (epsQ : a ≫ q ≅ p ≫ q)
    (A : RelativeDmCotangentPresentation q)
    (B : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (X := T) (S := S) (a ≫ q))
    {N : DifferentialStackModules U}
    (d : A.cotangentObject hU hS ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (b : (dmStackDerivedPullback i hT hU).obj (B.cotangentObject hT hU.isAlgebraicStack) ⟶
      (DerivedCategory.singleFunctor _ 0).obj N)
    (hb : (dmDerivedPullbackSectionIso hU hT (d := i) (g := a) ha (A.cotangentObject hU hS)).hom ≫ d =
      (dmStackDerivedPullback i hT hU).map
        (RelativeDmCotangentDescent hU hT hS hU.isAlgebraicStack q p a q epsQ A B).val ≫ b) :
      let φ := inducedEtaleRingedToposMorphism a hU hT
      let P : DerivedCategory (DifferentialStackModules U) ⥤ DerivedCategory (DifferentialStackModules T) := Sheaf.ringedToposTotalLeftPullback _ _ φ
      let z := (RelativeDmCotangentDescent hU hT hS hS q
        (a ≫ q) a (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (a := T.toSchPseudofunctor) (b := S.toSchPseudofunctor)
          (a ≫ q)).symm A C).val
      let u := (dmDerivedPullbackIdentityIso T hT).inv.app
          (C.cotangentObject hT hS) ≫
        (RelativeDmCotangentDescent hT hT hS hU.isAlgebraicStack
          (a ≫ q) p (𝟙 (T.toSchPseudofunctor)) q
          (Bicategory.leftUnitor (a := T.toSchPseudofunctor) (b := S.toSchPseudofunctor)
            (a ≫ q) ≪≫ epsQ) C B).val
      let G := Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism i hT hU)
      ∀ v : (Sheaf.modulePullback _ _ φ).obj N ⟶ G.obj N,
        ∃ ω : B.cotangentObject hT hU.isAlgebraicStack ⟶
          (DerivedCategory.singleFunctor _ 0).obj (G.obj N),
          P.map d ≫ ringedToposSinglePullbackComparison φ 0 N ≫
            (DerivedCategory.singleFunctor _ 0).map v = (z ≫ u) ≫ ω := by
  intro φ P z u G v
  have hz := relativeDmCotangentDescent_unit_comp hU hT hS hU.isAlgebraicStack
    (g := a) (f := q) (i := p) (k := q) epsQ A C B
  obtain ⟨ω,hω⟩ := affineObstruction_section_transpose hU hT i a ha
    (relativeDmCotangent_isLE A hU hS) (relativeDmCotangent_isLE B hT hU.isAlgebraicStack)
    _ d b hb v
  exact ⟨ω, hω.trans (congrArg (· ≫ ω) hz.symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed relative derivation can be evaluated through the cotangent map
of the resulting change of retraction over the base stack. -/
theorem affineObstruction_split_difference
    {U T : Scheme.{u}} [IsAffine U] [IsAffine T]
    (i : U ⟶ T) (hi : IsSquareZeroThickening i) (p : T ⟶ U) (hp : i ≫ p = 𝟙 U)
    (S : StackInGroupoids.{u}) (q : Rep U ⟶ S.toSchPseudofunctor)
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    (N : SheafOfModules.{u+1} (EtaleRing U)) (e : comparisonIdeal i ≅ N)
    (d : A.cotangentObject (SchemeDM U) hS ⟶ (DerivedCategory.singleFunctor _ 0).obj N) :
    ∃ (a : T ⟶ U) (_ : i ≫ a = 𝟙 U)
      (εq : (show Rep T ⟶ S.toSchPseudofunctor from (schemeStackMap a).vcomp q) ≅ schemeStackMap p ≫ q)
      (C : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) ((schemeStackMap a).vcomp q))
      (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack U) (schemeStackMap p)),
      let φ := inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM U) (SchemeDM T)
      let P : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing U)) ⥤ DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)) := Sheaf.ringedToposTotalLeftPullback _ _ φ
      let z := (RelativeDmCotangentDescent (SchemeDM U) (SchemeDM T) hS hS q
        ((schemeStackMap a).vcomp q) (schemeStackMap a) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (a := Rep T) (b := S.toSchPseudofunctor)
          ((schemeStackMap a).vcomp q)).symm A C).val
      let u := (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
          (C.cotangentObject (SchemeDM T) hS) ≫
        (RelativeDmCotangentDescent (SchemeDM T) (SchemeDM T) hS (SchemeDM U).isAlgebraicStack
          ((schemeStackMap a).vcomp q) (schemeStackMap p) (𝟙 (Rep T)) q
          (Bicategory.leftUnitor (a := Rep T) (b := S.toSchPseudofunctor)
            ((schemeStackMap a).vcomp q) ≪≫ εq) C B).val
      let G := Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T) (SchemeDM U))
      ∀ v : (Sheaf.modulePullback _ _ φ).obj N ⟶ G.obj N,
        ∃ ω : B.cotangentObject (SchemeDM T) (SchemeDM U).isAlgebraicStack ⟶
          (DerivedCategory.singleFunctor _ 0).obj (G.obj N),
          P.map d ≫ ringedToposSinglePullbackComparison φ 0 N ≫
            (DerivedCategory.singleFunctor _ 0).map v = (z ≫ u) ≫ ω := by
  let δ := d ≫ (DerivedCategory.singleFunctor _ 0).map e.inv
  obtain ⟨a,ha,ha',epsQ,B,β,hβ⟩ := affineObstruction_split_factor i hi p hp S q hS A δ
  obtain ⟨C⟩ : Nonempty (RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((schemeStackMap a).vcomp q)) := ⟨.ofSmoothAtlas (SchemeDM T) hS A.base⟩
  let e' := (DerivedCategory.singleFunctor _ 0).mapIso e
  have he := congrArg (fun k => k ≫ e'.hom) hβ
  dsimp only [δ] at he
  rw [Category.assoc, Category.assoc, Category.assoc, show
    (DerivedCategory.singleFunctor _ 0).map e.inv ≫ e'.hom = 𝟙 _ from e'.inv_hom_id,
    Category.comp_id] at he
  exact ⟨a,ha,epsQ,C,B,affineObstruction_evaluate_factor (SchemeDM U) (SchemeDM T) hS
    (schemeStackMap i) (schemeStackMap a) (schemeStackMap p) q ha' epsQ A B C d (β ≫ e'.hom) he⟩

end HodgeAtoms.Stack
