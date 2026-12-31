module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonal_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_base_change_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.structureMap_comp_dmEtaleStructureSection_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.ring_map_of_homology_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_lift_of_ring_lift

/-!
# Lifts with a prescribed cotangent map in degree -1

Let `W` be a Deligne-Mumford stack over a square-zero thickening `T'` of an affine scheme `T`, and `P₀` a
point of `W` over `T'` given by a ring map. Every map from the cohomology in degree `-1` of the pulled back
cotangent complex of the diagonal to that of `T ⟶ T'` is the cotangent map of the square of the pair of
`P₀` and another point of `W` over `T'`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
set_option hygiene false in
set_option quotPrecheck false in
local notation "SetSheaf" X:max =>
  sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor X)) (forget CommRingCat.{u + 1})
set_option quotPrecheck false in
/-- The inverse image of the structure sheaf along the morphism of étale topoi of `f`. -/
local notation "Inv" f:max hX:max hY:max X:max =>
  (ringedInverseImage (inducedEtaleRingedToposMorphism f hX hY).geometric).obj
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
set_option hygiene false in
set_option quotPrecheck false in
/-- The square `(s, θ)` to `δ`, followed by the retraction `a`, is the point `P` with its restriction `r`,
through `m₀`. -/
local notation "LiftPointBy" m₀:max a:max s:max θ:max w:max P:max r:max =>
    (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
        ((a).naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
          (restrict W i).map (Iso.hom m₀) ≫ (Iso.hom r) =
      ((w).hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T)
set_option hygiene false in
set_option quotPrecheck false in
/-- The base ring map of the square `(s, θ)` from `T ⟶ T'` to `δ`. -/
local notation "SquareRing" hD:max δ:max s:max θ:max =>
  (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism δ hD hW)
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
    (inducedEtaleRingedToposMorphism s hD (SchemeDM T'))
    (inducedEtaleRingedToposMorphism t hW (SchemeDM T))
    (RingedToposMorphism.Iso.trans
      (ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD hW (SchemeDM T)))
      (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hD (SchemeDM T) θ)
        (etaleRingedToposCompositionIso s (schemeStackMap i) hD (SchemeDM T') (SchemeDM T)))))
set_option hygiene false in
set_option quotPrecheck false in
/-- `S` is the ring map given by the point `P` with its restriction `r`: it is the base ring map of every
square to a morphism `δ` with a retraction whose value on the square is `P`. -/
local notation "IsRingMapOfPoint" S:max P:max r:max =>
  ∀ {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
    (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
    (m₀ : (component a T').obj (TestPoint s T') ≅ P),
    LiftPointBy m₀ a s θ w P r →
    (SetSheaf (schemeStack T)).map
        ((ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
            (dmEtaleStructureSection hW hD δ a w) ≫ (SquareRing hD δ s θ).1) =
      (SetSheaf (schemeStack T)).map S

/-- A ring lift over `T'` is the ring map of a point of `W` over `T'`. -/
theorem exists_point_of_ringLift {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T') [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i))
    (q : W.toSchPseudofunctor ⟶ Rep T') (t : Rep T ⟶ W.toSchPseudofunctor)
    (γ : t ≫ q ≅ schemeStackMap i ≫ 𝟙 (Rep T'))
    (S : Inv t hW (SchemeDM T) W ⟶ Inv (schemeStackMap i) (SchemeDM T') (SchemeDM T) (schemeStack T'))
    (hS : (ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
        (inducedEtaleRingedToposMorphism q (SchemeDM T') hW).structureMap ≫ S =
      (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism q (SchemeDM T') hW)
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
        (inducedEtaleRingedToposMorphism (𝟙 (Rep T')) (SchemeDM T') (SchemeDM T'))
        (inducedEtaleRingedToposMorphism t hW (SchemeDM T))
        ((ringedToposIsoSymm (etaleRingedToposCompositionIso q t (SchemeDM T') hW (SchemeDM T))).trans
          ((etaleRingedToposTwoCellIso (SchemeDM T') (SchemeDM T) γ).trans
            (etaleRingedToposCompositionIso (𝟙 (Rep T')) (schemeStackMap i) (SchemeDM T')
              (SchemeDM T') (SchemeDM T))))).1)
    (hS' : S ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).structureMap =
      (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).structureMap) :
    ∃ (P : Fibre W T') (r : (restrict W i).obj P ≅ TestPoint t T),
      Nonempty ((component q T').obj P ≅ (ULift.up (Discrete.mk (𝟙 T')) : Fibre (schemeStack T') T')) ∧
        IsRingMapOfPoint S P r := by
  obtain ⟨M, ρ, hq, hρ⟩ := exists_liftCell_of_ringLift hW i hi q t γ S hS hS'
  obtain ⟨r, hr⟩ := exists_liftRingMap_of_cell hW i t M ρ
  exact ⟨TestPoint M T', r, hq, fun {D} hD δ a w s θ m₀ hc => (hr hD δ a w s θ m₀ hc).trans hρ.symm⟩

/-- Let `S₁` and `S₂` be the ring maps of two points `P₁` and `P₂` of `W` over `T'` with the same restriction
to `T`. If the cotangent map in degree `-1` of every ring map with sections `S₁` and `S₂` is `f`, then so is
that of every square to `δ` with projections `P₁` and `P₂`. -/
theorem cotangentMap_homology_eq_of_ringMaps {W D : StackInGroupoids.{u}}
    (hW : IsDeligneMumford W) (hD : IsDeligneMumford D) (p₁ p₂ : StackInGroupoids.Hom D W)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (w₁ : δ ≫ p₁ ≅ 𝟙 W.toSchPseudofunctor) (w₂ : δ ≫ p₂ ≅ 𝟙 W.toSchPseudofunctor)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    [HasDerivedCategory.{u + 1} (ModuleSheaves W)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (t : Rep T ⟶ W.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation (X := W) (S := D) δ)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    (P₁ P₂ : Fibre W T') (r₁ : (restrict W i).obj P₁ ≅ TestPoint t T)
    (r₂ : (restrict W i).obj P₂ ≅ TestPoint t T)
    (S₁ S₂ : Inv t hW (SchemeDM T) W ⟶
      Inv (schemeStackMap i) (SchemeDM T') (SchemeDM T) (schemeStack T'))
    (h₁ : IsRingMapOfPoint S₁ P₁ r₁) (h₂ : IsRingMapOfPoint S₂ P₂ r₂)
    (f : (DerivedCategory.homologyFunctor _ (-1)).obj
        ((dmStackDerivedPullback t hW (SchemeDM T)).obj (dmEtaleCotangentComplex δ hW hD)) ⟶
      (DerivedCategory.homologyFunctor _ (-1)).obj
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')))
    (hf : ∀ (a : (ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).obj
          ((ringedInverseImage (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
            (structureSheafCommRing D.toSchPseudofunctor)) ⟶
          Inv (schemeStackMap i) (SchemeDM T') (SchemeDM T) (schemeStack T'))
      (c : (ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
          (inducedEtaleRingedToposMorphism δ hD hW).structureMap ≫
            (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).structureMap =
          a ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
            (SchemeDM T)).structureMap),
      (ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
          (dmEtaleStructureSection hW hD δ p₁ w₁) ≫ a = S₁ →
      (ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
          (dmEtaleStructureSection hW hD δ p₂ w₂) ≫ a = S₂ →
      (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap
        (inducedEtaleRingedToposMorphism δ hD hW).structureMap
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).structureMap
        (inducedEtaleRingedToposMorphism t hW (SchemeDM T)) a c) = f)
    (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
    (m₁ : (component p₁ T').obj (TestPoint s T') ≅ P₁) (c₁ : LiftPointBy m₁ p₁ s θ w₁ P₁ r₁)
    (m₂ : (component p₂ T').obj (TestPoint s T') ≅ P₂) (c₂ : LiftPointBy m₂ p₂ s θ w₂ P₂ r₂) :
    (DerivedCategory.homologyFunctor _ (-1)).map (dmSquareZeroCotangentMap hW hD i δ t s θ A B) = f := by
  rw [dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange, ringedToposCotangentBaseChange_def]
  exact hf (SquareRing hD δ s θ).1 (SquareRing hD δ s θ).2
    ((SetSheaf (schemeStack T)).map_injective (h₁ hD δ p₁ w₁ s θ m₁ c₁))
    ((SetSheaf (schemeStack T)).map_injective (h₂ hD δ p₂ w₂ s θ m₂ c₂))

/-- Let `T ⟶ T'` be a square-zero thickening with `T` affine, `W` a Deligne-Mumford stack over `T'`, and `D`
the self fibre product of `W` over `T'` with diagonal `δ`, whose structure map is surjective and whose
cotangent complex has cohomology in degrees at most `-1`. Let `P₀` be a point of `W` over `T'` given by a ring
map `S₀` over `T'`. For every map `f` from the cohomology in degree `-1` of the pulled back cotangent complex
of `δ` to that of `T ⟶ T'` there is a point `P` of `W` over `T'`, a section of `W`, with the same restriction
to `T`, such that the cotangent map in degree `-1` of every square to `δ` with projections `P₀` and `P` is
`f`. -/
theorem exists_point_of_homologyMap {W D : StackInGroupoids.{u}}
    (hW : IsDeligneMumford W) (hD : IsDeligneMumford D) {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (q : StackInGroupoids.Hom W (schemeStack T')) (p₁ p₂ : StackInGroupoids.Hom D W)
    (cart : IsTwoCartesian p₁ p₂ q q)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (w₁ : δ ≫ p₁ ≅ 𝟙 W.toSchPseudofunctor) (w₂ : δ ≫ p₂ ≅ 𝟙 W.toSchPseudofunctor)
    (e : (show D.toSchPseudofunctor ⟶ W.toSchPseudofunctor from p₁) ≫ q ≅
      (show D.toSchPseudofunctor ⟶ W.toSchPseudofunctor from p₂) ≫ q)
    (he : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) w₁ q =
      Pseudofunctor.StrongTrans.associator δ p₁ q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ e ≪≫
          (Pseudofunctor.StrongTrans.associator δ p₂ q).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) w₂ q)
    [HasDerivedCategory.{u + 1} (ModuleSheaves W)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (hK : (dmEtaleCotangentComplex (X := W) (S := D) δ hW hD).IsLE (-1))
    (hδ : Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism δ hD hW).structureMap)
    (t : Rep T ⟶ W.toSchPseudofunctor) (γ : t ≫ q ≅ schemeStackMap i ≫ 𝟙 (Rep T'))
    (A : RelativeDmCotangentPresentation (X := W) (S := D) δ)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    (S₀ : Inv t hW (SchemeDM T) W ⟶
      Inv (schemeStackMap i) (SchemeDM T') (SchemeDM T) (schemeStack T'))
    (hS₀ : (ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
        (inducedEtaleRingedToposMorphism q (SchemeDM T') hW).structureMap ≫ S₀ = (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism q (SchemeDM T') hW)
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
        (inducedEtaleRingedToposMorphism (𝟙 (Rep T')) (SchemeDM T') (SchemeDM T'))
        (inducedEtaleRingedToposMorphism t hW (SchemeDM T))
        ((ringedToposIsoSymm (etaleRingedToposCompositionIso q t (SchemeDM T') hW (SchemeDM T))).trans
          ((etaleRingedToposTwoCellIso (SchemeDM T') (SchemeDM T) γ).trans
            (etaleRingedToposCompositionIso (𝟙 (Rep T')) (schemeStackMap i) (SchemeDM T')
              (SchemeDM T') (SchemeDM T))))).1)
    (hS₀' : S₀ ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).structureMap =
      (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).structureMap)
    (P₀ : Fibre W T') (r₀ : (restrict W i).obj P₀ ≅ TestPoint t T) (h₀ : IsRingMapOfPoint S₀ P₀ r₀)
    (f : (DerivedCategory.homologyFunctor _ (-1)).obj
        ((dmStackDerivedPullback t hW (SchemeDM T)).obj (dmEtaleCotangentComplex δ hW hD)) ⟶
      (DerivedCategory.homologyFunctor _ (-1)).obj
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T'))) :
    ∃ (P : Fibre W T') (r : (restrict W i).obj P ≅ TestPoint t T),
      Nonempty ((component q T').obj P ≅ (ULift.up (Discrete.mk (𝟙 T')) : Fibre (schemeStack T') T')) ∧
      ∀ (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₁ : (component p₁ T').obj (TestPoint s T') ≅ P₀) (_ : LiftPointBy m₁ p₁ s θ w₁ P₀ r₀)
        (m₂ : (component p₂ T').obj (TestPoint s T') ≅ P) (_ : LiftPointBy m₂ p₂ s θ w₂ P r),
        (DerivedCategory.homologyFunctor _ (-1)).map (dmSquareZeroCotangentMap hW hD i δ t s θ A B) =
          f := by
  have hci : IsClosedImmersion i := hi.1
  have hnil : IsNilpotent (Scheme.Hom.ker i) := ⟨2, hi.2⟩
  obtain ⟨surj, sq⟩ := squareZeroEtaleQuotient i hi
  obtain ⟨m, hm, -⟩ := cotangentSquareZeroKernel_existsUnique _ surj sq
  have hsq : ∀ (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (x y : (Inv (schemeStackMap i) (SchemeDM T') (SchemeDM T) (schemeStack T')).obj.obj (op U)),
      x ∈ Stacks.Sites.Conormal.kernelIdeal (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (SchemeDM T') (SchemeDM T)).structureMap.hom (op U) →
      y ∈ Stacks.Sites.Conormal.kernelIdeal (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (SchemeDM T') (SchemeDM T)).structureMap.hom (op U) → x * y = 0 := by
    intro U x y hx hy
    obtain ⟨x', rfl⟩ := (hm.2.2.1 U x).1 (RingHom.mem_ker.mp hx)
    obtain ⟨y', rfl⟩ := (hm.2.2.1 U y).1 (RingHom.mem_ker.mp hy)
    exact hm.2.2.2 U x' y'
  obtain ⟨S, hS', hlin, hval⟩ := exists_ringMap_of_homology_map
    (inducedEtaleRingedToposMorphism δ hD hW).structureMap
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).structureMap
    (inducedEtaleRingedToposMorphism t hW (SchemeDM T)) hK (hφ := hδ) (hφ' := surj)
    (dmEtaleStructureSection hW hD δ p₁ w₁) (dmEtaleStructureSection hW hD δ p₂ w₂)
    (dmEtaleStructureSection_comp_structureMap hW hD δ p₁ w₁)
    (dmEtaleStructureSection_comp_structureMap hW hD δ p₂ w₂)
    (fun N D₁ D₂ h X x =>
      (dmEtaleDiagonal_derivations hW (SchemeDM T') hD q p₁ p₂ cart δ w₁ w₂).2 N D₁ D₂ h X x)
    hsq S₀ hS₀' f
  have hS := (hlin _ (inducedEtaleRingedToposMorphism q (SchemeDM T') hW).structureMap
    (structureMap_comp_dmEtaleStructureSection_eq hW (SchemeDM T') hD q δ p₁ p₂ w₁ w₂ e he)).trans hS₀
  obtain ⟨P, r, hP, h⟩ := exists_point_of_ringLift hW i hnil q t γ S hS hS'
  exact ⟨P, r, hP, fun s θ m₁ c₁ m₂ c₂ => cotangentMap_homology_eq_of_ringMaps hW hD p₁ p₂ δ w₁ w₂ i t A B
    P₀ P r₀ r S₀ S h₀ h f hval s θ m₁ c₁ m₂ c₂⟩

end HodgeAtoms.Stack
