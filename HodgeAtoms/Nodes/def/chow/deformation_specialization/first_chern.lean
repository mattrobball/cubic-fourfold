module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every class on the open complement of a closed substack is the restriction of a class. -/
theorem rationalChow_openComplement_restriction_surjective {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (T : ClosedSubstack X.X)
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType (T.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (T.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (T.openComplement X).2.left 0) (k : ℤ)
    (z : rationalChowGroup (T.openComplement X).1.X k) :
    ∃ y : rationalChowGroup X.X k, rationalChowReindex (Int.add_zero k)
      (rationalChowFlatPullback hU hX (T.openComplement X).2 hj 0 hjdim k y) = z := by
  obtain ⟨hZ', hU', hi', hj', hjd', _, hloc⟩ := chowLocalizationSequence X T hX
  obtain ⟨hdesc, _, _, _, hsurj⟩ := hloc k
  have hcast : ∀ {m n : ℤ} (h : m = n)
      (f : rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup (T.openComplement X).1.X m)
      (y : rationalChowGroup X.X k), rationalChowReindex h (f y) =
        cast (congrArg (fun d => rationalChowGroup X.X k →ₗ[ℚ]
          rationalChowGroup (T.openComplement X).1.X d) h) f y := by
    intro m n h f y
    subst h
    rfl
  obtain ⟨y, hy⟩ := hsurj z
  exact ⟨y, (hcast _ _ y).trans hy⟩

/-- Restriction to the open part, pullback from the centre and the first Chern operation: if `y`
restricts to the pullback of `x`, then `c₁ ∩ y` restricts to the pullback of `c₁ ∩ x`. -/
private theorem specialization_lift_firstChern {K : Type u} [Field K]
    {U T Z : StackOver (Spec (CommRingCat.of K))} (hU : IsSeparatedDMFiniteType U)
    (hT : IsSeparatedDMFiniteType T) (hZ : IsSeparatedDMFiniteType Z)
    (j : StackOver.Hom U T) (hj : IsFlatMorphismDMStacks j.left)
    (hjdim : IsPureRelativeDimensionDMStacks j.left 0)
    (q : StackOver.Hom U Z) (hq : IsFlatMorphismDMStacks q.left)
    (hqdim : IsPureRelativeDimensionDMStacks q.left 1)
    (L : StackFiniteLocallyFreeModule Z.X) (BT : StackFiniteLocallyFreeModule T.X)
    (BU : StackFiniteLocallyFreeModule U.X)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf T.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale BT)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf U.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale BU)]
    (eT : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback j.left BT) ≅
      stackFiniteLocallyFree_toEtale BU))
    (eZ : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left L) ≅
      stackFiniteLocallyFree_toEtale BU))
    (b : ℤ) (x : rationalChowGroup Z.X (b + 1)) (y : rationalChowGroup T.X (b + 1 + 1))
    (hy : rationalChowReindex (Int.add_zero (b + 1 + 1))
        (rationalChowFlatPullback hU hT j hj 0 hjdim (b + 1 + 1) y) =
      rationalChowFlatPullback hU hZ q hq 1 hqdim (b + 1) x)
    (h₁ : b + 1 + 1 - 1 = b + 1) (h₂ : b + 1 - 1 = b) :
    rationalChowReindex (Int.add_zero (b + 1))
        (rationalChowFlatPullback hU hT j hj 0 hjdim (b + 1)
          (rationalChowReindex h₁
            (firstChernChowOperation T hT (stackFiniteLocallyFree_toEtale BT) (b + 1 + 1) y))) =
      rationalChowFlatPullback hU hZ q hq 1 hqdim b
        (rationalChowReindex h₂
          (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale L) (b + 1) x)) := by
  let c := firstChernChowOperation U hU (stackFiniteLocallyFree_toEtale BU)
  let v := rationalChowFlatPullback hU hT j hj 0 hjdim (b + 1 + 1) y
  let w := rationalChowFlatPullback hU hZ q hq 1 hqdim (b + 1) x
  have a₁ : b + 1 + 1 - 1 + ((0 : ℕ) : ℤ) = b + 1 + ((0 : ℕ) : ℤ) := by omega
  have a₂ : b + 1 + 1 - 1 + ((0 : ℕ) : ℤ) = b + 1 := by omega
  have a₃ : b + 1 + 1 + ((0 : ℕ) : ℤ) - 1 = b + 1 := by omega
  have a₄ : b + 1 + 1 + ((0 : ℕ) : ℤ) - 1 = b + 1 + 1 - 1 := by omega
  have a₅ : b + 1 - 1 + ((1 : ℕ) : ℤ) = b + ((1 : ℕ) : ℤ) := by omega
  have a₆ : b + 1 + ((1 : ℕ) : ℤ) - 1 = b + ((1 : ℕ) : ℤ) := by omega
  have s₁ := rationalChowFlatPullback_degree_transport hU hT j hj 0 hjdim h₁ a₁
    (firstChernChowOperation T hT (stackFiniteLocallyFree_toEtale BT) (b + 1 + 1) y)
  have s₂ := firstChernChowOperation_flatPullback_reindex hU hT j hj 0 hjdim BT BU eT a₃ a₂ y
  have s₃ : rationalChowReindex a₃ (c (b + 1 + 1 + ((0 : ℕ) : ℤ)) v) =
      rationalChowReindex h₁ (c (b + 1 + 1) (rationalChowReindex (Int.add_zero (b + 1 + 1)) v)) :=
    ((congrArg (rationalChowReindex h₁) (firstChernChowOperation_reindex U hU
      (stackFiniteLocallyFree_toEtale BU) (Int.add_zero (b + 1 + 1)) a₄ v)).trans
        (rationalChowReindex_trans a₄ h₁ _)).symm
  have t₁ := rationalChowFlatPullback_degree_transport hU hZ q hq 1 hqdim h₂ a₅
    (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale L) (b + 1) x)
  have t₂ := firstChernChowOperation_flatPullback_reindex hU hZ q hq 1 hqdim L BU eZ a₆ a₅ x
  calc
    _ = rationalChowReindex (Int.add_zero (b + 1)) (rationalChowReindex a₁
          (rationalChowFlatPullback hU hT j hj 0 hjdim (b + 1 + 1 - 1)
            (firstChernChowOperation T hT (stackFiniteLocallyFree_toEtale BT) (b + 1 + 1) y))) :=
        congrArg (rationalChowReindex (Int.add_zero (b + 1))) s₁
    _ = rationalChowReindex a₂ (rationalChowFlatPullback hU hT j hj 0 hjdim (b + 1 + 1 - 1)
          (firstChernChowOperation T hT (stackFiniteLocallyFree_toEtale BT) (b + 1 + 1) y)) :=
        rationalChowReindex_trans a₁ (Int.add_zero (b + 1)) _
    _ = rationalChowReindex a₃ (c (b + 1 + 1 + ((0 : ℕ) : ℤ)) v) := s₂.symm
    _ = rationalChowReindex h₁ (c (b + 1 + 1) (rationalChowReindex (Int.add_zero (b + 1 + 1)) v)) :=
        s₃
    _ = rationalChowReindex h₁ (c (b + 1 + 1) w) :=
        congrArg (fun z => rationalChowReindex h₁ (c (b + 1 + 1) z)) hy
    _ = _ := t₂.trans t₁.symm

/-- Specialization to the normal cone commutes with the first Chern operation of a rank-one module
`L` on the ambient stack: on the cone one uses the pullback of `L`. -/
theorem stackDeformationSpecialization_firstChern {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (L : StackFiniteLocallyFreeModule Z.X)
    (hL : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (L.pullback x).rank s = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    [hBC : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (D.zero.toStackOver D.total).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (D.zero.inclusionOver D.total).left (stackFiniteLocallyFree_pullback D.projection.left L)))]
    (b : ℤ) (x : rationalChowGroup Z.X (b + 1)) :
    stackDeformationSpecialization D hZ hD ht hp hpdim b
        (rationalChowReindex (by omega : b + 1 - 1 = b)
          (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale L) (b + 1) x)) =
      rationalChowReindex (by omega : b + 1 - 1 = b)
        (firstChernChowOperation (D.zero.toStackOver D.total) hC
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
            (D.zero.inclusionOver D.total).left
            (stackFiniteLocallyFree_pullback D.projection.left L))) (b + 1)
          (stackDeformationSpecialization D hZ hD ht hp hpdim (b + 1) x)) := by
  obtain ⟨hC', hU, hi, hj, hjdim, h₀⟩ := stackDeformationSpecialization_spec D hZ hD ht hp hpdim b
  obtain ⟨_, _, _, _, _, h₁⟩ := stackDeformationSpecialization_spec D hZ hD ht hp hpdim (b + 1)
  have e₁ : b + 1 + 1 - 1 = b + 1 := by omega
  have e₂ : b + 1 - 1 = b := by omega
  let j := (D.zero.openComplement D.total).2
  let BD : StackFiniteLocallyFreeModule D.total.X :=
    stackFiniteLocallyFree_pullback D.projection.left L
  let BU : StackFiniteLocallyFreeModule (D.zero.openComplement D.total).1.X :=
    stackFiniteLocallyFree_pullback j.left BD
  have hBD1 : ∀ (x : D.total.X.toSchPseudofunctor.CoGrothendieck) (s : x.base),
      (BD.pullback x).rank s = 1 := fun x s =>
    hL ((Pseudofunctor.CoGrothendieck.map D.projection.left).obj x) s
  have hBU1 : ∀ (x : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.CoGrothendieck)
      (s : x.base), (BU.pullback x).rank s = 1 := fun x s =>
    hBD1 ((Pseudofunctor.CoGrothendieck.map j.left).obj x) s
  have hBD : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf D.total.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale BD) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale BD)
      (stackFiniteLocallyFree_toEtale_hasRank hD.1 BD 1 hBD1)
  have hBU : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (D.zero.openComplement D.total).1.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale BU) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale BU)
      (stackFiniteLocallyFree_toEtale_hasRank hU.1 BU 1 hBU1)
  have eZ : Nonempty (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback D.openProjection.left L) ≅
        stackFiniteLocallyFree_toEtale BU) :=
    stackFiniteLocallyFree_toEtale_nonempty_iso
      (eqToIso (congrArg (fun q => (stackFiniteLocallyFree_pullback q L).carrier)
        D.openProjection_left) ≪≫
        (stackFiniteLocallyFree_pullbackCompIso j.left D.projection.left L).symm)
  have hBC' : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (D.zero.toStackOver D.total).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (D.zero.inclusionOver D.total).left BD)) := hBC
  obtain ⟨y, hy⟩ := rationalChow_openComplement_restriction_surjective D.total D.zero hD hU hj hjdim
    (b + 1 + 1) (rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim (b + 1) x)
  have hy' := specialization_lift_firstChern hU hD hZ j hj hjdim D.openProjection hp hpdim L BD BU
    ⟨Iso.refl _⟩ eZ b x y hy e₁ e₂
  refine (h₀ _ _ hy').trans ?_
  refine (principalCartierChowIntersection_firstChern hD D.zero hC' hi D.parameter ht
    (D.zero.toStackOver D.total).toBase D.zero_isFibre
    (fun a => (principalCartierChowIntersection_existsUnique hD D.zero hC' hi
      D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose)
    (fun a => (principalCartierChowIntersection_existsUnique hD D.zero hC' hi
      D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose_spec)
    BD hBD1 b y).trans ?_
  exact congrArg (fun v => rationalChowReindex e₂ (firstChernChowOperation
    (D.zero.toStackOver D.total) hC (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
      (D.zero.inclusionOver D.total).left BD)) (b + 1) v)) (h₁ x y hy).symm

end HodgeAtoms.Stack
