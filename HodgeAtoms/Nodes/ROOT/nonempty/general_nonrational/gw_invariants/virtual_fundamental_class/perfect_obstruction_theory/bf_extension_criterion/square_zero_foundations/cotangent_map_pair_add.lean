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

/-!
# Additivity of the cotangent maps of pairs of points

Let `D` be the self fibre product of `q : W ⟶ V` and `δ` its diagonal. Three points of `W` over a thickening
which restrict to the same point give three squares to `δ`. Their cotangent maps add up after every map to a
sheaf placed in degree `-1`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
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
/-- The square `(s, θ)` to `δ`, followed by the retraction `a`, is the point `P` with its restriction `r`. -/
local notation "LiftPoint" a:max s:max θ:max w:max P:max r:max =>
  ∃ m₀ : (component a T').obj (TestPoint s T') ≅ P,
    (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
        ((a).naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
          (restrict W i).map m₀.hom ≫ (r).hom =
      ((w).hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T)

/-- Let `D` be a self fibre product of `q : W ⟶ V` with projections `p₁`, `p₂` and diagonal `δ`, whose
structure map is surjective and whose cotangent complex has cohomology in degrees at most `-1`. Let
`P₁`, `P₂`, `P₃` over `T'` restrict to `t`, and let `s₁₂`, `s₂₃`, `s₁₃` be squares to `δ` with projections
`(P₁, P₂)`, `(P₂, P₃)`, `(P₁, P₃)`. The cotangent maps of the first two add up to that of the third after
every map to a sheaf placed in degree `-1`. -/
@[blueprint "square_zero_cotangent_map_pair_add"]
theorem dmSquareZeroCotangentMap_comp_add {W V D : StackInGroupoids.{u}}
    (hW : IsDeligneMumford W) (hV : IsDeligneMumford V) (hD : IsDeligneMumford D)
    (q : StackInGroupoids.Hom W V) (p₁ p₂ : StackInGroupoids.Hom D W) (cart : IsTwoCartesian p₁ p₂ q q)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (w₁ : δ ≫ p₁ ≅ 𝟙 W.toSchPseudofunctor) (w₂ : δ ≫ p₂ ≅ 𝟙 W.toSchPseudofunctor)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    [HasDerivedCategory.{u + 1} (ModuleSheaves W)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (hK : (dmEtaleCotangentComplex (X := W) (S := D) δ hW hD).IsLE (-1))
    (hδ : Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism δ hD hW).structureMap)
    (hi : Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
      (SchemeDM T)).structureMap)
    (t : Rep T ⟶ W.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation (X := W) (S := D) δ)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    (P₁ P₂ P₃ : Fibre W T') (r₁ : (restrict W i).obj P₁ ≅ TestPoint t T)
    (r₂ : (restrict W i).obj P₂ ≅ TestPoint t T) (r₃ : (restrict W i).obj P₃ ≅ TestPoint t T)
    (s₁₂ s₂₃ s₁₃ : Rep T' ⟶ D.toSchPseudofunctor)
    (θ₁₂ : t ≫ δ ≅ schemeStackMap i ≫ s₁₂) (θ₂₃ : t ≫ δ ≅ schemeStackMap i ≫ s₂₃)
    (θ₁₃ : t ≫ δ ≅ schemeStackMap i ≫ s₁₃)
    (h₁₂ : LiftPoint p₁ s₁₂ θ₁₂ w₁ P₁ r₁)
    (h₁₂' : LiftPoint p₂ s₁₂ θ₁₂ w₂ P₂ r₂)
    (h₂₃ : LiftPoint p₁ s₂₃ θ₂₃ w₁ P₂ r₂)
    (h₂₃' : LiftPoint p₂ s₂₃ θ₂₃ w₂ P₃ r₃)
    (h₁₃ : LiftPoint p₁ s₁₃ θ₁₃ w₁ P₁ r₁)
    (h₁₃' : LiftPoint p₂ s₁₃ θ₁₃ w₂ P₃ r₃)
    (N : ModuleSheaves (schemeStack T))
    (π : dmEtaleCotangentComplex (X := schemeStack T) (S := schemeStack T') (schemeStackMap i)
        (SchemeDM T) (SchemeDM T') ⟶
      ((DerivedCategory.singleFunctor (ModuleSheaves (schemeStack T)) 0).obj N)⟦(1 : ℤ)⟧) :
    dmSquareZeroCotangentMap hW hD i δ t s₁₂ θ₁₂ A B ≫ π +
        dmSquareZeroCotangentMap hW hD i δ t s₂₃ θ₂₃ A B ≫ π =
      dmSquareZeroCotangentMap hW hD i δ t s₁₃ θ₁₃ A B ≫ π := by
  obtain ⟨R₁, H₁⟩ := exists_liftRingMap hW i t P₁ r₁
  obtain ⟨R₂, H₂⟩ := exists_liftRingMap hW i t P₂ r₂
  obtain ⟨R₃, H₃⟩ := exists_liftRingMap hW i t P₃ r₃
  obtain ⟨m₁, c₁⟩ := h₁₂
  obtain ⟨m₂, c₂⟩ := h₁₂'
  obtain ⟨m₃, c₃⟩ := h₂₃
  obtain ⟨m₄, c₄⟩ := h₂₃'
  obtain ⟨m₅, c₅⟩ := h₁₃
  obtain ⟨m₆, c₆⟩ := h₁₃'
  rw [dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange,
    dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange,
    dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange]
  exact ringedToposCotangentBaseChange_comp_add (inducedEtaleRingedToposMorphism δ hD hW)
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
    (inducedEtaleRingedToposMorphism t hW (SchemeDM T)) hK hδ hi
    (dmEtaleStructureSection hW hD δ p₁ w₁) (dmEtaleStructureSection hW hD δ p₂ w₂)
    (dmEtaleStructureSection_comp_structureMap hW hD δ p₁ w₁)
    (dmEtaleStructureSection_comp_structureMap hW hD δ p₂ w₂)
    (fun N D₁ D₂ h X x =>
      (dmEtaleDiagonal_derivations hW hV hD q p₁ p₂ cart δ w₁ w₂).2 N D₁ D₂ h X x)
    _ _ _ _ _ _
    ((H₁ hD δ p₁ w₁ s₁₂ θ₁₂ m₁ c₁).trans (H₁ hD δ p₁ w₁ s₁₃ θ₁₃ m₅ c₅).symm)
    ((H₂ hD δ p₂ w₂ s₁₂ θ₁₂ m₂ c₂).trans (H₂ hD δ p₁ w₁ s₂₃ θ₂₃ m₃ c₃).symm)
    ((H₃ hD δ p₂ w₂ s₂₃ θ₂₃ m₄ c₄).trans (H₃ hD δ p₂ w₂ s₁₃ θ₁₃ m₆ c₆).symm) N π

end HodgeAtoms.Stack
