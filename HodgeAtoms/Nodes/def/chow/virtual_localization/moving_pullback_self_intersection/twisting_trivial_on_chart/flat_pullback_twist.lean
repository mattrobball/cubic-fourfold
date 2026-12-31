module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_top_chern_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso

/-!
# The top Chern class of a bundle twisted by a line bundle which becomes trivial after a flat pullback
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K]

/-- Iterated first Chern operation of a trivial invertible sheaf vanishes for every positive power
and is the identity (up to reindexing) at power `0`. -/
private lemma firstChernChowOperationIter_eq_zero_of_iso_unit
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : L ≅ SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor))
    (k : ℕ) (hk : 1 ≤ k) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    firstChernChowOperationIter Y hY L k m γ = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [firstChernChowOperationIter]
  have h1 : firstChernChowOperation Y hY L (m - (n : ℤ)) = 0 := by
    ext η
    have := TauCeti.SheafOfModules.IsInvertible.of_iso (M := L) (N := SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) e
    rw [firstChernChowOperation_iso Y hY L (SheafOfModules.unit _) e (m - (n : ℤ)),
      TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.AlgebraTensorModule.curry_apply]
    exact firstChernChowOperation_unit_eq_zero Y hY (m - (n : ℤ)) (1 ⊗ₜ[ℤ] η)
  simp [h1]

/-- A rational Chow class moved to an equal degree by the identity map is the same class. -/
private theorem rationalChow_eqRec_id_heq (Y : StackInGroupoids.{u}) {m m' : ℤ} (h : m = m')
    (γ : rationalChowGroup Y m) :
    HEq ((h ▸ (LinearMap.id : rationalChowGroup Y m →ₗ[ℚ] rationalChowGroup Y m) :
      rationalChowGroup Y m →ₗ[ℚ] rationalChowGroup Y m') γ) γ := by
  subst h
  rfl

/-- The zero class moved to an equal degree is zero. -/
private theorem rationalChow_cast_zero (Y : StackInGroupoids.{u}) {m m' : ℤ} (h : m = m')
    (hh : rationalChowGroup Y m = rationalChowGroup Y m') :
    cast hh (0 : rationalChowGroup Y m) = 0 := by
  subst h
  rfl

/-- The iterated first Chern operation at power `0` is the identity. -/
private theorem firstChernChowOperationIter_zero_heq (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (k : ℕ) (hk : k = 0) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    HEq (firstChernChowOperationIter Y hY L k m γ) γ := by
  subst hk
  simp only [firstChernChowOperationIter]
  exact rationalChow_eqRec_id_heq Y.X _ γ

/-- The top Chern operation of the tensor product of a bundle with a trivial line bundle is that of the
bundle. -/
private theorem topChern_tensor_of_trivial (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y) (A T G : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hA : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = r)
    (hT : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (T.pullback x).rank t = 1)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = r)
    (eG : stackFiniteLocallyFree_toEtale G ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor A T))
    (eT : stackFiniteLocallyFree_toEtale T ≅
      SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor))
    (m : ℤ) (β : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY G r hG r m β = chernOperationsDMStacks Y hY A r hA r m β := by
  let _ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale T) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1 hT)
  obtain ⟨eAT⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1 A T
  have hTwist := (chernOperationsPart3FTwistTopChernFormula Y hY A r hA
    (stackFiniteLocallyFree_toEtale T)).2 G hG ⟨eG ≪≫ eAT⟩ m β
  rw [hTwist, Finset.sum_eq_single (Fin.last r)]
  · exact eq_of_heq ((cast_heq _ _).trans
      (firstChernChowOperationIter_zero_heq Y hY _ _ (Nat.sub_self r) _ _))
  · intro i _ hi
    have hne : i.val ≠ r := fun h => hi (Fin.ext h)
    have hlt := i.isLt
    have hz := firstChernChowOperationIter_eq_zero_of_iso_unit Y hY
      (stackFiniteLocallyFree_toEtale T) eT (r - i.val) (by omega) (m - (i.val : ℤ))
      (chernOperationsDMStacks Y hY A r hA i.val m β)
    exact (congrArg (cast _) hz).trans (rationalChow_cast_zero Y.X (by omega) _)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The pullback of a tensor product of bundles is the tensor product of the pullbacks. -/
private theorem pullback_tensor_toEtale_iso {Z Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Z Y)
    (A B : StackFiniteLocallyFreeModule Y) :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_tensor A B)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p A) (stackFiniteLocallyFree_pullback p B))) := by
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_tensor A B))
    (M₁ := stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback p A) (stackFiniteLocallyFree_pullback p B))
    (fun y => Iso.refl _) (fun {y' y} f => by
      rw [Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl]
      exact (stackFiniteLocallyFree_trans_pullback_tensor p A B f).symm)
  exact ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIsoAux e⟩

/-- Chern operations on classes in equal degrees. -/
private theorem chernOperations_heq (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y) (A : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hA : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = r)
    (i : ℕ) {m m' : ℤ} (h : m = m') {β : rationalChowGroup Y.X m} {β' : rationalChowGroup Y.X m'}
    (hβ : HEq β β') :
    HEq (chernOperationsDMStacks Y hY A r hA i m β) (chernOperationsDMStacks Y hY A r hA i m' β') := by
  subst h
  obtain rfl := eq_of_heq hβ
  rfl

/-- Flat pullback of classes in equal degrees. -/
private theorem flatPullback_heq {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsFlatMorphismDMStacks f.left) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    {m m' : ℤ} (h : m = m') {β : rationalChowGroup Y.X m} {β' : rationalChowGroup Y.X m'}
    (hβ : HEq β β') :
    HEq (rationalChowFlatPullback hX hY f hf n hn m β)
      (rationalChowFlatPullback hX hY f hf n hn m' β') := by
  subst h
  obtain rfl := eq_of_heq hβ
  rfl

/-- The flat pullback along a composite of a morphism of relative dimension `0` with a morphism of relative
dimension `r`. -/
private theorem flatPullback_comp_heq {V P X : StackOver (Spec (CommRingCat.of K))}
    (hV : IsSeparatedDMFiniteType V) (hP : IsSeparatedDMFiniteType P) (hX : IsSeparatedDMFiniteType X)
    (j : StackOver.Hom V P) (q : StackOver.Hom P X) (π : StackOver.Hom V X)
    (hjq : CategoryStruct.comp (X := StackOver.toOver V) (Y := StackOver.toOver P)
      (Z := StackOver.toOver X) j q = π) (r : ℕ)
    (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
    (hq : IsFlatMorphismDMStacks q.left) (hqr : IsPureRelativeDimensionDMStacks q.left r)
    (hπ : IsFlatMorphismDMStacks π.left) (hπr : IsPureRelativeDimensionDMStacks π.left r)
    (d : ℤ) (α : rationalChowGroup X.X d) :
    HEq (rationalChowFlatPullback hV hP j hj 0 hj0 (d + (r : ℤ))
        (rationalChowFlatPullback hP hX q hq r hqr d α))
      (rationalChowFlatPullback hV hX π hπ r hπr d α) := by
  subst hjq
  obtain ⟨_, _, h⟩ := rationalChowFlatPullback_comp hV hP hX j q hj hq 0 r hj0 hqr d
  refine (heq_of_eq (h α).symm).trans ?_
  rw [← cast_eq_rationalChowReindex]
  exact cast_heq _ _

/-- Rank conditions are stable under pullback. -/
private theorem pullback_rank {Z Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Z Y)
    (A : StackFiniteLocallyFreeModule Y) (r : ℕ)
    (hA : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = r)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_pullback p A).pullback x).rank t = r :=
  hA ((Pseudofunctor.CoGrothendieck.map p).obj x) t

/-- For a line bundle `T` on `P` which becomes trivial after the flat pullback `j`, the pullback of the top
Chern class of `A ⊗ T` is the top Chern class of the pullback of `A`. -/
private theorem topChern_tensor_flatPullback {V P : StackOver (Spec (CommRingCat.of K))}
    (hV : IsSeparatedDMFiniteType V) (hP : IsSeparatedDMFiniteType P) (j : StackOver.Hom V P) (r : ℕ)
    (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
    (A T : StackFiniteLocallyFreeModule P.X)
    (hA : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = r)
    (hT : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (T.pullback x).rank t = 1)
    (hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor A T).pullback x).rank t = r)
    (eT : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback j.left T) ≅
      SheafOfModules.unit (structureSheaf V.X.toSchPseudofunctor))
    (m : ℤ) (γ : rationalChowGroup P.X m) :
    HEq (rationalChowFlatPullback hV hP j hj 0 hj0 (m - (r : ℤ))
        (chernOperationsDMStacks P hP (stackFiniteLocallyFree_tensor A T) r hF r m γ))
      (chernOperationsDMStacks V hV (stackFiniteLocallyFree_pullback j.left A) r
        (pullback_rank j.left A r hA) r (m + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hV hP j hj 0 hj0 m γ)) := by
  obtain ⟨eG⟩ := pullback_tensor_toEtale_iso j.left A T
  have h₁ := chernOperationsDMStacks_flatPullback P V hP hV j 0 hj hj0
    (stackFiniteLocallyFree_tensor A T) r hF (pullback_rank j.left _ r hF) m r γ
  have h₂ := topChern_tensor_of_trivial V hV _ (stackFiniteLocallyFree_pullback j.left T) _ r
    (pullback_rank j.left A r hA) (pullback_rank j.left T 1 hT) (pullback_rank j.left _ r hF) eG eT _
    (rationalChowFlatPullback hV hP j hj 0 hj0 m γ)
  exact (cast_heq _ _).symm.trans (heq_of_eq (h₁.trans h₂))

/-- The top Chern class of a bundle pulled back in two steps. -/
private theorem chern_pullback_comp_heq {V P X : StackOver (Spec (CommRingCat.of K))}
    (hV : IsSeparatedDMFiniteType V) (j : StackOver.Hom V P) (q : StackOver.Hom P X)
    (π : StackOver.Hom V X) (hjq : j.left.vcomp q.left = π.left) (r : ℕ)
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    {m m' : ℤ} (h : m = m') {β : rationalChowGroup V.X m} {β' : rationalChowGroup V.X m'}
    (hβ : HEq β β') :
    HEq (chernOperationsDMStacks V hV (stackFiniteLocallyFree_pullback j.left
        (stackFiniteLocallyFree_pullback q.left E)) r
        (pullback_rank j.left _ r (pullback_rank q.left E r hE)) r m β)
      (chernOperationsDMStacks V hV (stackFiniteLocallyFree_pullback π.left E) r
        (pullback_rank π.left E r hE) r m' β') := by
  obtain ⟨e⟩ : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback j.left
        (stackFiniteLocallyFree_pullback q.left E)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback π.left E)) := by
    rw [← hjq]
    exact ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIsoAux
      (stackFiniteLocallyFree_pullbackCompIso j.left q.left E)⟩
  exact (heq_of_eq (chernOperationsDMStacks_eq_of_toEtale_isoAux V hV _ _ r
    (pullback_rank j.left _ r (pullback_rank q.left E r hE)) (pullback_rank π.left E r hE) e r m β)).trans
    (chernOperations_heq V hV _ r (pullback_rank π.left E r hE) r h hβ)

/-- The top Chern class commutes with flat pullback, up to the identification of degrees. -/
private theorem topChern_flatPullback_heq {V X : StackOver (Spec (CommRingCat.of K))}
    (hV : IsSeparatedDMFiniteType V) (hX : IsSeparatedDMFiniteType X) (π : StackOver.Hom V X) (r : ℕ)
    (hπ : IsFlatMorphismDMStacks π.left) (hπr : IsPureRelativeDimensionDMStacks π.left r)
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (d : ℤ) (α : rationalChowGroup X.X d) :
    HEq (chernOperationsDMStacks V hV (stackFiniteLocallyFree_pullback π.left E) r
        (pullback_rank π.left E r hE) r (d + (r : ℤ)) (rationalChowFlatPullback hV hX π hπ r hπr d α))
      (rationalChowFlatPullback hV hX π hπ r hπr (d - (r : ℤ))
        (chernOperationsDMStacks X hX E r hE r d α)) :=
  (heq_of_eq (chernOperationsDMStacks_flatPullback X V hX hV π r hπ hπr E r hE
    (pullback_rank π.left E r hE) d r α).symm).trans (cast_heq _ _)

/-- **Twisting by a line bundle which becomes trivial.** Let `j : V ⟶ P` be flat of relative dimension `0`
and `q : P ⟶ X` flat of relative dimension `r`, with composite `π`, and let `T` be a line bundle on `P` whose
pullback to `V` is trivial. For a bundle `E` of rank `r` on `X` the pullback to `V` of the top Chern class of
`q^* E ⊗ T` applied to `q^* α` is the pullback along `π` of the top Chern class of `E` applied to `α`. -/
theorem topChern_twist_flatPullback_of_trivial {V P X : StackOver (Spec (CommRingCat.of K))}
    (hV : IsSeparatedDMFiniteType V) (hP : IsSeparatedDMFiniteType P) (hX : IsSeparatedDMFiniteType X)
    (j : StackOver.Hom V P) (q : StackOver.Hom P X) (π : StackOver.Hom V X)
    (hjq : CategoryStruct.comp (X := StackOver.toOver V) (Y := StackOver.toOver P)
      (Z := StackOver.toOver X) j q = π) (r : ℕ)
    (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
    (hq : IsFlatMorphismDMStacks q.left) (hqr : IsPureRelativeDimensionDMStacks q.left r)
    (hπ : IsFlatMorphismDMStacks π.left) (hπr : IsPureRelativeDimensionDMStacks π.left r)
    (E : StackFiniteLocallyFreeModule X.X) (T : StackFiniteLocallyFreeModule P.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (hT : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (T.pullback x).rank t = 1)
    (hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) T).pullback x).rank t = r)
    (eT : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback j.left T) ≅
      SheafOfModules.unit (structureSheaf V.X.toSchPseudofunctor)))
    (d : ℤ) (α : rationalChowGroup X.X d) :
    rationalChowFlatPullback hV hP j hj 0 hj0 d
        (cast (congrArg (rationalChowGroup P.X) (add_sub_cancel_right d (r : ℤ)))
          (chernOperationsDMStacks P hP
            (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) T) r hF r
            (d + (r : ℤ)) (rationalChowFlatPullback hP hX q hq r hqr d α))) =
      rationalChowReindex (by omega)
        (rationalChowFlatPullback hV hX π hπ r hπr (d - (r : ℤ))
          (chernOperationsDMStacks X hX E r hE r d α)) := by
  obtain ⟨eT⟩ := eT
  have hjql : j.left.vcomp q.left = π.left := congrArg CommaMorphism.left hjq
  have h₁ := topChern_tensor_flatPullback hV hP j r hj hj0 (stackFiniteLocallyFree_pullback q.left E) T
    (pullback_rank q.left E r hE) hT hF eT (d + (r : ℤ)) (rationalChowFlatPullback hP hX q hq r hqr d α)
  have h₂ := chern_pullback_comp_heq hV j q π hjql r E hE
    (by simp : d + (r : ℤ) + ((0 : ℕ) : ℤ) = d + (r : ℤ))
    (flatPullback_comp_heq hV hP hX j q π hjq r hj hj0 hq hqr hπ hπr d α)
  have h₃ := topChern_flatPullback_heq hV hX π r hπ hπr E hE d α
  have h₀ := flatPullback_heq hV hP j hj 0 hj0 (add_sub_cancel_right d (r : ℤ)).symm
    (cast_heq (congrArg (rationalChowGroup P.X) (add_sub_cancel_right d (r : ℤ)))
      (chernOperationsDMStacks P hP
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) T) r hF r
        (d + (r : ℤ)) (rationalChowFlatPullback hP hX q hq r hqr d α)))
  refine eq_of_heq (h₀.trans (h₁.trans (h₂.trans (h₃.trans ?_))))
  rw [← cast_eq_rationalChowReindex]
  exact (cast_heq _ _).symm

end HodgeAtoms.Stack
