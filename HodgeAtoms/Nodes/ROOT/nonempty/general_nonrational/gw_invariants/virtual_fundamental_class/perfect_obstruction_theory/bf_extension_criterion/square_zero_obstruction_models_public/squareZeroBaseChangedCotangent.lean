module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChange_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cone_degree_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangent_pullback_to_dm_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))



set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor


namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]










end

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap


section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers








set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p

section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf τ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]



end

section

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end




section DerivedDifference

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end DerivedDifference

section TopDegreePullback

universe w

open CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]




end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem

set_option quotPrecheck false in
local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))







set_option maxHeartbeats 2200000 in
/-- Derived pullback, along the induced map from `T` to the base change `Y`, of the
cotangent comparison for that square. The morphism is transported through the
inverse of the relative Deligne--Mumford presentation isomorphism, so the target
is the derived pullback of the relative étale cotangent complex of `q`. -/
def squareZeroBaseChangedCotangent
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let Y := BaseChanged p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    Σ K : DerivedCategory (ModuleSheaves (schemeStack T)),
      K ⟶ (dmStackDerivedPullback t hY (SchemeDM T)).obj
        (dmEtaleCotangentComplex q hY (SchemeDM T')) := by
  let Y := BaseChanged p h'
  let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
  let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
  let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
  let t := (squareZeroBaseChangedPoint i p g h' γ).1
  let F := dmStackDerivedPullback t hY (SchemeDM T)
  let k := cotangentPullbackToDmOfSquare (Y := Y) (Z := schemeStack T') hX hS hY
    (SchemeDM T').isAlgebraicStack p q r h' (twoFibreProductComm.{u, u + 1} p h') A C
  exact ⟨F.obj k.1, F.map (k.2 ≫ (dmCotangentPresentationIso hY (SchemeDM T') q C).inv)⟩

/-- If a functor sends `f` to an epimorphism or a monomorphism, then it does the same to the
composite of `f` with the inverse of an isomorphism. -/
private lemma epi_mono_map_comp_iso_inv {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {A B E : C} (f : A ⟶ B) (g : E ≅ B) :
    (Epi (H.map f) → Epi (H.map (f ≫ g.inv))) ∧ (Mono (H.map f) → Mono (H.map (f ≫ g.inv))) := by
  rw [H.map_comp]
  exact ⟨fun _ => epi_comp _ _, fun _ => mono_comp _ _⟩

/-- A morphism into `F.obj L` that is the image of `k` followed by the inverse of an isomorphism is
the image of a morphism into `L` with the same epimorphism and monomorphism properties as `k`. -/
private lemma exists_map_eq_of_comp_iso_inv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (H : ℤ → C ⥤ E) (P : C → Prop) (a b : ℤ) {K K' L : C} (k : K ⟶ K') (e : L ≅ K')
    (s : Σ M : D, M ⟶ F.obj L) (hs : s = ⟨F.obj K, F.map (k ≫ e.inv)⟩) (hP : P K)
    (hE : ∀ j : ℤ, a < j → Epi ((H j).map k)) (hM : ∀ j : ℤ, b < j → Mono ((H j).map k)) :
    ∃ (N : C) (φ : N ⟶ L), P N ∧ (∀ j : ℤ, a < j → Epi ((H j).map φ)) ∧
      (∀ j : ℤ, b < j → Mono ((H j).map φ)) ∧ s = ⟨F.obj N, F.map φ⟩ :=
  ⟨K, k ≫ e.inv, hP, fun j hj => (epi_mono_map_comp_iso_inv (H j) k e).1 (hE j hj),
    fun j hj => (epi_mono_map_comp_iso_inv (H j) k e).2 (hM j hj), hs⟩

/-- The base-changed cotangent comparison is the derived pullback of the comparison for the base
change, read in the cotangent complex of `X ×_S T' ⟶ T'`. -/
private theorem squareZeroBaseChangedCotangent_eq
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
    let q : StackInGroupoids.Hom (BaseChanged p h') (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let F := dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1 hY (SchemeDM T)
    let kk := cotangentPullbackToDmOfSquare (Y := BaseChanged p h') (Z := schemeStack T') hX hS hY
      (SchemeDM T').isAlgebraicStack p q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h') h'
      (twoFibreProductComm.{u, u + 1} p h') A C
    squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C =
      ⟨F.obj kk.1, F.map (kk.2 ≫ (dmCotangentPresentationIso hY (SchemeDM T') q C).inv)⟩ := by
  rfl

/-- The comparison for the base change `X ×_S T' ⟶ T'` has a source in degrees at most `0`, is an
epimorphism on homology in degrees at least `-1` and a monomorphism in degrees at least `0`. -/
private theorem baseChangedComparison_homology
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T' : Scheme.{u}}
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))] :
    let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
    let q : StackInGroupoids.Hom (BaseChanged p h') (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let kk := cotangentPullbackToDmOfSquare (Y := BaseChanged p h') (Z := schemeStack T') hX hS hY
      (SchemeDM T').isAlgebraicStack p q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h') h'
      (twoFibreProductComm.{u, u + 1} p h') A C
    kk.1.IsLE 0 ∧
      (∀ j : ℤ, -2 < j → Epi ((DerivedCategory.homologyFunctor _ j).map kk.2)) ∧
      (∀ j : ℤ, -2 + 1 < j → Mono ((DerivedCategory.homologyFunctor _ j).map kk.2)) := by
  intro hY q kk
  have hc := stackTwoFibreProductCartesianCell p h'
  exact cotangentPullbackToDmOfSquare_homology_epi_mono (Y := BaseChanged p h')
    (Z := schemeStack T') hX hS hY (SchemeDM T').isAlgebraicStack p q
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h') h' (twoFibreProductComm.{u, u + 1} p h')
    (HodgeAtoms.IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare p h')
      hc.2.1 (heq_of_eq hc.2.2.1) (heq_of_eq hc.2.2.2.1) (heq_of_eq hc.2.2.2.2.1)) A C

/-- The base-changed cotangent comparison is the derived pullback, along the point `T ⟶ X ×_S T'`,
of a map `φ` into the cotangent complex of `X ×_S T' ⟶ T'` whose source lies in degrees at most `0`;
`φ` is an epimorphism on homology in degrees at least `-1` and a monomorphism in degrees at least
`0`. -/
theorem squareZeroBaseChangedCotangent_eq_map
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
    let F := dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1 hY (SchemeDM T)
    ∃ (N : DerivedCategory (ModuleSheaves (BaseChanged p h')))
      (φ : N ⟶ dmEtaleCotangentComplex (X := BaseChanged p h') (S := schemeStack T')
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h') hY (SchemeDM T')), N.IsLE 0 ∧
      (∀ j : ℤ, -2 < j → Epi ((DerivedCategory.homologyFunctor _ j).map φ)) ∧
      (∀ j : ℤ, -2 + 1 < j → Mono ((DerivedCategory.homologyFunctor _ j).map φ)) ∧
      squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C = ⟨F.obj N, F.map φ⟩ := by
  have hkk := baseChangedComparison_homology hX hS p hp h' A C
  exact exists_map_eq_of_comp_iso_inv
    (dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
      (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T))
    (fun j => DerivedCategory.homologyFunctor _ j) (fun N => N.IsLE 0) (-2) (-2 + 1) _ _ _
    (squareZeroBaseChangedCotangent_eq hX hS i p hp g h' γ A C) hkk.1 hkk.2.1 hkk.2.2

/-- Although the full cotangent base-change map need not be an isomorphism
for the base change to the thickening, it is an isomorphism on zeroth
cohomology. The original test pullback has nonpositive cohomology. -/
theorem squareZeroBaseChangedCotangent_top
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let k := squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C
    k.1.IsLE 0 ∧ IsIso ((DerivedCategory.homologyFunctor _ 0).map k.2) := by
  let F := dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
    (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T)
  have hF := dmStackDerivedPullback_isTriangulated_isLE (squareZeroBaseChangedPoint i p g h' γ).1
    (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T)
  obtain ⟨hshift, htri⟩ := hF.1
  obtain ⟨N, φ, hN, hE, hM, hk⟩ := squareZeroBaseChangedCotangent_eq_map hX hS i p hp g h' γ A C
  have hFφ := homology_epi_mono_map_of_isLE F (-2) (hF.2 (-2)) φ hE hM
  have h1 := hFφ.1 0 (by lia)
  have h2 := hFφ.2 0 (by lia)
  intro k
  rw [show k = _ from hk]
  exact ⟨hF.2 0 _ hN, isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ 0).map (F.map φ))⟩

set_option maxHeartbeats 1900000 in
/-- The obstruction computed in the base-changed model is the cotangent map
of the pasted square followed by the canonical conormal truncation. -/
def squareZeroBaseChangedObstruction
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    (squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C).1 ⟶
      ((DerivedCategory.singleFunctor (ModuleSheaves (schemeStack T)) 0).obj
        (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)))⟦(1 : ℤ)⟧ :=
  let Y := BaseChanged p h'
  let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
  let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
  let t := squareZeroBaseChangedPoint i p g h' γ
  let f := Pseudofunctor.StrongTrans.id (Rep T')
  let cell := t.2.2 ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
    (schemeStackMap i)).symm
  let L := dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')
  (squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C).2 ≫
    dmSquareZeroCotangentMap (X := Y) (S := schemeStack T')
      hY (SchemeDM T') i q t.1 f cell C B ≫
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app L ≫
    (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i) (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom



set_option maxHeartbeats 1900000 in
/-- Let `K` be the source of `squareZeroBaseChangedCotangent`. Its degree-zero
homology is identified with the degree-minus-one homology of the derived
pullback, along the induced map to the base change, of the diagonal cotangent
complex. The first comparison is the canonical base-change map in degree zero;
the second uses the two projections and the signed polynomial cycle formula. -/
def squareZeroBaseChangedDiagonalHomologyIso
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (hD : IsDeligneMumford (twoFibreProductStack
      (X := BaseChanged p h') (Y := schemeStack T') (Z := BaseChanged p h')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let Y := BaseChanged p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    let D := twoFibreProductStack q q
    let F := dmStackDerivedPullback t hY (SchemeDM T)
    let comparison := squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C
    let K := comparison.1
    let diagonalCotangent :=
      F.obj (dmEtaleCotangentComplex (X := Y) (S := D) (StackDiagonal q) hY hD)
    (DerivedCategory.homologyFunctor _ 0).obj K ≅
      (DerivedCategory.homologyFunctor _ (-1)).obj
        diagonalCotangent := by
  let h := squareZeroBaseChange_isDeligneMumford hX hS p hp h'
  let Y := BaseChanged p h'
  let hY := h.1
  let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
  let t := (squareZeroBaseChangedPoint i p g h' γ).1
  let comparison := squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C
  letI : IsIso ((DerivedCategory.homologyFunctor _ 0).map comparison.2) :=
    (squareZeroBaseChangedCotangent_top hX hS i p hp g h' γ A C).2
  exact asIso ((DerivedCategory.homologyFunctor _ 0).map comparison.2) ≪≫
    dmEtaleTestDiagonalHomologyIso (W := Y) (V := schemeStack T') hY (SchemeDM T') q h.2 hD t

end BaseChangedLiftingProblem

end HodgeAtoms.Stack
