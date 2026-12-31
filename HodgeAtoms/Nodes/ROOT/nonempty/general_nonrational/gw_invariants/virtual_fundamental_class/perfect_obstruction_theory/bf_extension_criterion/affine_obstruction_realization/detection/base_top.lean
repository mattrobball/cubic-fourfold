module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.difference_class_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_endpoints
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.identity_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedCotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_source_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

open CategoryTheory.Limits

/-- The second leg of the diagonal square is again a section with the same reduction. -/
theorem affineObstruction_diagonal_section {U T : Scheme.{u}} {Y : StackInGroupoids.{u}}
    (q : Y.toSchPseudofunctor ⟶ Rep T) (i : Rep U ⟶ Rep T)
    (t : Rep U ⟶ Y.toSchPseudofunctor)
    (k : Rep T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q q)
    (σ : t ≫ StackDiagonal q ≅ i ≫ k) (r : Rep T ⟶ Y.toSchPseudofunctor)
    (kl : k ≫ Fst q ≅ r) (rr : r ≫ q ≅ 𝟙 (Rep T)) :
    Nonempty (t ≅ i ≫ k ≫ Snd q) ∧ Nonempty ((k ≫ Snd q) ≫ q ≅ 𝟙 (Rep T)) := by
  let D := (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) q q
    Y.toSchPseudofunctor).1 (𝟙 _) (𝟙 _) (Iso.refl _)
  let dr : StackDiagonal q ≫ Snd q ≅ 𝟙 _ := D.choose_spec.choose_spec.choose
  exact ⟨⟨(ρ_ t).symm ≪≫ Bicategory.whiskerLeftIso t dr.symm ≪≫ (α_ t _ _).symm ≪≫
    Bicategory.whiskerRightIso σ _ ≪≫ (α_ i k _)⟩,
    ⟨(α_ k _ _) ≪≫ Bicategory.whiskerLeftIso k (twoFibreProductComm.{u,u+1} q q).symm ≪≫
      (α_ k _ _).symm ≪≫ Bicategory.whiskerRightIso kl q ≪≫ rr⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Projecting a section with the prescribed closed fibre gives a retraction of schemes. -/
theorem affineObstruction_section_restrict {U T : Scheme.{u}} {Y : StackInGroupoids.{u}}
    (i : U ⟶ T) (p : T ⟶ U) (hp : i ≫ p = 𝟙 U)
    (l : Y.toSchPseudofunctor ⟶ Rep U) (x r : Rep T ⟶ Y.toSchPseudofunctor)
    (lr : r ≫ l ≅ schemeStackMap p) (h : schemeStackMap i ≫ x ≅ schemeStackMap i ≫ r) :
    ∃ a : T ⟶ U, i ≫ a = 𝟙 U ∧ Nonempty (x ≫ l ≅ schemeStackMap a) := by
  obtain ⟨a, ha⟩ := exists_schemeStackMap_eq_vcomp (X := Y) l x
  refine ⟨a, ?_, ⟨eqToIso ha.symm⟩⟩
  rw [← hp]
  apply eq_of_schemeStackMap_iso
  rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, ha]
  let j : Rep U ⟶ Rep T := schemeStackMap i
  exact (α_ j x l).symm ≪≫ Bicategory.whiskerRightIso h l ≪≫ (α_ j r l) ≪≫
    Bicategory.whiskerLeftIso j lr

set_option hygiene false in
set_option quotPrecheck false in
local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

/-- The base change comparison on the original derived pullback is invertible on H⁰. -/
theorem affineObstruction_base_top
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let Y := BaseChanged p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp h').1
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p h'
    let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p h'
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    let F := dmStackDerivedPullback t hY (SchemeDM T)
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (F.map
      ((RelativeDmCotangentDescent hX hY hS (SchemeDM T').isAlgebraicStack p q r h'
        (twoFibreProductComm.{u,u+1} p h') A C).val ≫ (dmCotangentPresentationIso hY (SchemeDM T') q C).inv))) := by
  intro Y hY q r t F
  obtain ⟨e,he⟩ := relativeDmCotangentSourceModel hX hS hY (SchemeDM T').isAlgebraicStack
    p q r h' (twoFibreProductComm.{u,u+1} p h') A C
  rw [← he, Category.assoc, F.map_comp, Functor.map_comp]
  apply IsIso.comp_isIso'
  · infer_instance
  · exact (squareZeroBaseChangedCotangent_top hX.isAlgebraicStack hS i p hp g h' γ A C).2

end HodgeAtoms.Stack
