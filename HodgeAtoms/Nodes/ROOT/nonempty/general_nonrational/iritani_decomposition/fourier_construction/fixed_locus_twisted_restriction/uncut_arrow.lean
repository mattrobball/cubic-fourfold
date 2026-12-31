module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh

public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent.api.ofRingedTopos_eq_unboundedTotalDirectImage_obj
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Descend an isomorphism between augmented objects together with a comparison of arrows. -/
theorem bigJFixed_uncut_mate
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {V : D ⥤ E} {R : E ⥤ D} (A : V ⊣ R) (H : C ⥤ D) (J : C ⥤ E)
    (θ : H ⋙ V ≅ J) {X K : C} {Y : E} {L : D}
    [IsIso (A.unit.app (H.obj K))] [IsIso (A.unit.app L)] [IsIso (A.counit.app Y)]
    (a : X ⟶ K) (b : R.obj Y ⟶ L) (m : J.obj X ⟶ Y) (i : J.obj K ≅ V.obj L)
    (hi : J.map a ≫ i.hom = m ≫ inv (A.counit.app Y) ≫ V.map b) :
    ∃ j : H.obj K ≅ L, H.map a ≫ j.hom =
      A.homEquiv _ _ (θ.hom.app X ≫ m) ≫ b := by
  let j := asIso (A.unit.app (H.obj K)) ≪≫ R.mapIso (θ.app K ≪≫ i) ≪≫
    (asIso (A.unit.app L)).symm
  refine ⟨j, ?_⟩
  apply (cancel_mono (A.unit.app L)).mp
  have h : j.hom ≫ A.unit.app L = A.unit.app (H.obj K) ≫ R.map (θ.hom.app K ≫ i.hom) := by
    simp [j]
  have e : A.unit.app (R.obj Y) = R.map (inv (A.counit.app Y)) := by
    apply (cancel_mono (R.map (A.counit.app Y))).mp
    rw [A.right_triangle_components, ← R.map_comp, IsIso.inv_hom_id, R.map_id]
    rfl
  have hn {M N : D} (f : M ⟶ N) : f ≫ A.unit.app N = A.unit.app M ≫ R.map (V.map f) :=
    A.unit.naturality f
  rw [Category.assoc, h, ← Category.assoc, hn, Category.assoc, Category.assoc _ b, hn b, e,
    Adjunction.homEquiv_unit]
  simp only [Category.assoc, ← R.map_comp]
  rw [← Category.assoc, show V.map (H.map a) ≫ θ.hom.app K = θ.hom.app X ≫ J.map a from
    θ.hom.naturality a, Category.assoc, hi]


section DescendedMapApply

variable {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R')
  (p : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  (d : RingedToposMorphism.Iso (F.comp p) (q.comp F'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

/-- An isomorphism respecting the cotangent square after augmentation
descends compatibly with the cotangent comparison on the original sites. -/
theorem bigJFixed_uncut_ringed
    (K₀ : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))
    (L₀ : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R')))
    (a : (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F) ⟶ K₀)
    (b : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{w} F') ⟶ L₀) :
    let A := (derivedPullbackDirectImageAdjunction.{w} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{w} R' B' ε').derivedAdj
    let H := ringedToposTotalLeftPullback R R' η
    let U := ringedToposTotalLeftPullback R B ε
    let V := ringedToposTotalLeftPullback R' B' ε'
    let W := ringedToposTotalLeftPullback B B' p
    let v := A'.counit.app (ringedToposCotangentComplex.{w} F')
    let m := ringedToposCotangentBaseChange.{w} F F' q p d
    ∀ (_ : IsIso (A'.unit.app (H.obj K₀))) (_ : IsIso (A'.unit.app L₀)) (_ : IsIso v),
    (∃ i : W.obj (U.obj K₀) ≅ V.obj L₀,
      W.map (U.map a) ≫ i.hom = W.map (A.counit.app (ringedToposCotangentComplex.{w} F)) ≫
        m ≫ inv v ≫ V.map b) →
    ∃ j : H.obj K₀ ≅ L₀, H.map a ≫ j.hom =
      ringedToposCotangentDescendedMap ε ε' η p q F F' e d ≫ b := by
  intro A A' H U V W v m hK hL hv hi
  refine hi.elim fun i hi => ?_
  rw [ringedToposCotangentDescendedMap_apply]
  exact bigJFixed_uncut_mate A' H (U ⋙ W) (ringedToposDerivedPullbackSquareIso ε ε' η p e)
    (Y := ringedToposCotangentComplex.{w} F') a b
    (W.map (A.counit.app (ringedToposCotangentComplex.{w} F)) ≫ m) i
    (by rw [Category.assoc]; exact hi)

end DescendedMapApply

attribute [local irreducible] ringedToposCotangentComplex unboundedTotalDirectImage
  ringedToposTotalLeftPullback ringedToposCotangentDescendedMap
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
/-- Descend the uncut comparison together with its map from the cotangent complex. -/
theorem bigJFixed_uncut_arrow
    {X Y B : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B}
    {f : StackInGroupoids.Hom Y B}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (τ : StackInGroupoids.Hom Y X)
    (G : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation f)
    {c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor}
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 B.toSchPseudofunctor) c)
    (K : DerivedCategory (DifferentialStackModules X))
    (L : DerivedCategory (DifferentialStackModules Y))
    (hK : PerfectAmplitudeComplex X hX K) (hL : PerfectAmplitudeComplex Y hY L)
    (a : G.cotangentObject hX hB ⟶ K) (b : F.cotangentObject hY hB ⟶ L) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY
    let p := smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
      P.sourceMap P.sourceComm
    let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
    let U := ringedToposTotalLeftPullback _ _ ε
    let V := ringedToposTotalLeftPullback _ _ ε'
    let T := ringedToposTotalLeftPullback _ _ (Ringed p)
    let d := Ringed (presentationCechMap hX hB G)
    let d' := Ringed (presentationCechMap hY hB F)
    let u := (derivedPullbackDirectImageAdjunction.{1} _ _ ε).derivedAdj.counit.app
      (ringedToposCotangentComplex.{1} d)
    let v := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj.counit.app
      (ringedToposCotangentComplex.{1} d')
    letI : IsIso v := relativeDmCotangentDescent_counit_isIso F hY hB
    let m := ringedToposCotangentBaseChange.{1} d d' (Ringed q) (Ringed p)
      (P.totalSquares hX hY hB hB).1.choose_spec.choose
    (∃ i : T.obj (U.obj K) ≅ V.obj L,
      T.map (U.map a) ≫ i.hom = T.map u ≫ m ≫ inv v ≫ V.map b) →
    ∃ j : (dmStackDerivedPullback τ hX hY).obj K ≅ L,
      (dmStackDerivedPullback τ hX hY).map a ≫ j.hom =
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ b := by
  intro ε ε' p q U V T d d' u v m hi
  let A := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  let H := dmStackDerivedPullback τ hX hY
  let η := inducedEtaleRingedToposMorphism τ hX hY
  have hM := perfectAmplitudeComplex_dmPullback τ hX hY hK
  have h₁ : IsIso (A.unit.app (H.obj K)) := relativeDmCotangentUnitIso F hY hB _ 0
    (perfectAmplitudeComplex_isLE_zero hY _ hM) (perfectAmplitudeComplex_qc_bounded hY _ hM).1 A
  have h₂ : IsIso (A.unit.app L) := relativeDmCotangentUnitIso F hY hB _ 0
    (perfectAmplitudeComplex_isLE_zero hY _ hL) (perfectAmplitudeComplex_qc_bounded hY _ hL).1 A
  let idCell := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).trans
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  have hd := (relativeDmCotangent_pasting hX hY hY hB hB hB τ (𝟙 _) (𝟙 _) (𝟙 _) c idCell G F F).2.2 P
  rw [hd]
  rw [P.cotangentMap_def hX hY hB hB]
  have t := bigJFixed_uncut_ringed
    (B := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack G.source))
    (B' := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech Y hY.isAlgebraicStack F.source))
    (T := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB G.base))
    (T' := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB F.base))
    ε ε' η (Ringed p) (Ringed q) d d'
    (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    (P.totalSquares hX hY hB hB).1.choose_spec.choose K L a b
  have tt := t h₁ h₂ (relativeDmCotangentDescent_counit_isIso F hY hB)
  dsimp only [u,v,m,U,V,T,d,d',ε,ε',RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, presentationCechMap, representedSmoothCech,
    cechSiteHasDerivedCategory] at hi tt
  apply tt
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact hi

end HodgeAtoms.Stack
