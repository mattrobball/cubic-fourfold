module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_pullback_well_defined_proof
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.cap_comm_aux
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.cap_comm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)

/-- The pullback `A_v^T(X) ⟶ A_{v-s}^T(F_s)` given by `q`, for the open and closed substack `F_s`
of `F` where `N` has rank `s`. -/
@[blueprint "conormal_surjection_rank_pullback"]
def conormalSurjectionRankPullback {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ) (v : ℤ) :
    EquivariantChowGroup X v →ₗ[ℚ]
      EquivariantChowGroup (equivariantRankLocus F N s).locus (v - (s : ℤ)) :=
  let L := equivariantRankLocus F N s
  conormalSurjectionPullback (L.inclusion ≫ i)
    (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi)
    (L.restriction hi q) s L.rank_eq v

/-- The rank pullback, followed by pushforward to `F`, is independent of the rank-locus witness and
of the chosen restriction of `q`. -/
@[blueprint "conormal_surjection_rank_pullback_well_defined"]
theorem conormalSurjectionRankPullback_wellDefined {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ) (v : ℤ)
    (L : EquivariantRankLocus F N s)
    (q' : StackConormalSurjection (equivariantQuotientMap L.locus X (L.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N))
    (_ : q'.IsRestriction (equivariantQuotientMap L.locus F L.inclusion) q) :
    (equivariantChowPushforward L.locus F L.inclusion L.proper (v - (s : ℤ))).comp
        (conormalSurjectionPullback (L.inclusion ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi)
          q' s L.rank_eq v) =
      (equivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
        (v - (s : ℤ))).comp (conormalSurjectionRankPullback i hi q s v) := by
  rename_i hq'
  exact conormalSurjectionRankPullback_wellDefined_proof i hi q s v L
    (equivariantRankLocus F N s) q' hq'
    ((equivariantRankLocus F N s).restriction hi q)
    ((equivariantRankLocus F N s).restriction_isRestriction hi q)


/-- The pullback `A_*^T(X) ⟶ A_*^T(F)` given by a surjection `q` from the dual of `N` to the
conormal sheaf of `[F/T] ⟶ [X/T]`, for an equivariant closed immersion `F ⟶ X`: the sum over `s`
of the pullbacks to the open and closed substacks `F_s` where `N` has rank `s`, followed by
pushforward to `F`. It lowers the degree by the rank of `N` on each `F_s`; only finitely many `F_s`
are nonempty (`equivariantRankLocus_finite`). -/
@[blueprint "conormal_surjection_total_pullback"]
def conormalSurjectionTotalPullback {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) :
    CHT X →ₗ[ℚ] CHT F :=
  DirectSum.toModule ℚ ℤ (CHT F) fun v =>
    ∑ᶠ s : ℕ, (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (v - (s : ℤ))).comp
      ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
        (v - (s : ℤ))).comp (conormalSurjectionRankPullback i hi q s v))

/-- The pullback is linear over the equivariant coefficient ring. -/
@[blueprint "conormal_surjection_total_pullback_linear"]
theorem conormalSurjectionTotalPullback_cap {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (a : EquivariantChowCoefficients.{u} r) (x : CHT X) :
    conormalSurjectionTotalPullback i hi q
        (equivariantOpCap X (equivariantChowCoefficientMap X a) x) =
      equivariantOpCap F (equivariantChowCoefficientMap F a)
        (conormalSurjectionTotalPullback i hi q x) := by
  have hchar : ∀ (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
      (x : CHT X),
      conormalSurjectionTotalPullback i hi q
          (equivariantOpCap X (equivariantChowCoefficientMap X
            (equivariantChowCharacterGenerator χ)) x) =
        equivariantOpCap F (equivariantChowCoefficientMap F
            (equivariantChowCharacterGenerator χ))
          (conormalSurjectionTotalPullback i hi q x) := by
    intro χ x
    refine DirectSum.induction_on (motive := fun x : CHT X =>
      conormalSurjectionTotalPullback i hi q
          (equivariantOpCap X (equivariantChowCoefficientMap X
            (equivariantChowCharacterGenerator χ)) x) =
        equivariantOpCap F (equivariantChowCoefficientMap F
            (equivariantChowCharacterGenerator χ))
          (conormalSurjectionTotalPullback i hi q x)) x ?_ ?_ ?_
    · change conormalSurjectionTotalPullback i hi q
        (equivariantOpCap X (equivariantChowCoefficientMap X
          (equivariantChowCharacterGenerator χ)) 0) =
        equivariantOpCap F (equivariantChowCoefficientMap F
          (equivariantChowCharacterGenerator χ))
          (conormalSurjectionTotalPullback i hi q 0)
      simp only [map_zero]
    · intro v y
      obtain ⟨y', hy'⟩ := exists_equivariantOpCap_characterGenerator_lof X χ v y
      rw [← DirectSum.lof_eq_of ℚ, hy']
      unfold conormalSurjectionTotalPullback
      erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      have hfin : {s : ℕ | Nonempty (GeometricPoint
          (equivariantRankLocus F N s).locus.toStackOver.X)}.Finite :=
        equivariantRankLocus_finite F N
      have hsupp : ∀ (w : ℤ) (z : EquivariantChowGroup X w),
          Function.support (fun s : ℕ =>
            DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (w - (s : ℤ))
              ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
                (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
                (w - (s : ℤ))) (conormalSurjectionRankPullback i hi q s w z))) ⊆
          {s : ℕ | Nonempty (GeometricPoint
            (equivariantRankLocus F N s).locus.toStackOver.X)} := by
        intro w z s hs
        by_contra hne
        apply hs
        dsimp only
        have : Subsingleton (EquivariantChowGroup (equivariantRankLocus F N s).locus (w - (s : ℤ))) :=
          equivariantChowGroup_subsingleton _ _ hne
        rw [Subsingleton.elim (conormalSurjectionRankPullback i hi q s w z) 0, map_zero, map_zero]
      have hfin2 : (Function.support (fun s : ℕ =>
          DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (v - (s : ℤ))
            ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
              (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
              (v - (s : ℤ))) (conormalSurjectionRankPullback i hi q s v y)))).Finite :=
        hfin.subset (hsupp v y)
      have hfinMap : ∀ (w : ℤ),
          (Function.support (fun s : ℕ =>
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (w - (s : ℤ))).comp
              ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
                (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
                (w - (s : ℤ))).comp (conormalSurjectionRankPullback i hi q s w)))).Finite := by
        intro w
        refine hfin.subset fun s hs => ?_
        by_contra hne
        apply hs
        ext z
        have : Subsingleton (EquivariantChowGroup (equivariantRankLocus F N s).locus
            (w - (s : ℤ))) :=
          equivariantChowGroup_subsingleton _ _ hne
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        rw [Subsingleton.elim (conormalSurjectionRankPullback i hi q s w z) 0,
          map_zero, map_zero]
      have heval : ∀ (w : ℤ) (z : EquivariantChowGroup X w)
          (g : ℕ → (EquivariantChowGroup X w →ₗ[ℚ] CHT F)),
          (Function.support g).Finite → (∑ᶠ s, g s) z = ∑ᶠ s, g s z := fun w z g hg =>
        map_finsum (AddMonoidHom.mk' (fun f : EquivariantChowGroup X w →ₗ[ℚ] CHT F => f z)
          (fun _ _ => rfl)) hg
      rw [heval (v - 1) y' _ (hfinMap (v - 1)), heval v y _ (hfinMap v)]
      change (∑ᶠ s : ℕ,
          DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) ((v - 1) - (s : ℤ))
            ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
              (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
              ((v - 1) - (s : ℤ))) (conormalSurjectionRankPullback i hi q s (v - 1) y'))) =
        equivariantOpCap F (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ))
          (∑ᶠ s : ℕ,
            DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) (v - (s : ℤ))
              ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
                (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
                (v - (s : ℤ))) (conormalSurjectionRankPullback i hi q s v y)))
      refine Eq.trans ?_ (map_finsum (equivariantOpCap F
        (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ))) hfin2).symm
      refine finsum_congr fun s => ?_
      let L := equivariantRankLocus F N s
      let push := equivariantChowTotalMap L.locus F id
        (equivariantChowPushforward L.locus F L.inclusion L.proper)
      have hpush : ∀ (d : ℤ) (w : EquivariantChowGroup L.locus d),
          DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) d
            (equivariantChowPushforward L.locus F L.inclusion L.proper d w) =
            push (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup L.locus j) d w) := by
        intro d w
        exact (equivariantChowTotalMap_lof L.locus F id
          (equivariantChowPushforward L.locus F L.inclusion L.proper) d w).symm
      rw [hpush ((v - 1) - (s : ℤ)), hpush (v - (s : ℤ))]
      have hcap := equivariantChowProperCap L.locus F L.inclusion L.proper
        (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ))
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup L.locus j) (v - (s : ℤ))
          (conormalSurjectionRankPullback i hi q s v y))
      rw [equivariantChowCoefficientMap_pullback L.locus F L.inclusion] at hcap
      exact (congrArg push
        (conormalSurjectionPullback_cap_characterGenerator (L.inclusion ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi)
          (L.restriction hi q) s L.rank_eq χ v y y' hy')).trans hcap.symm
    · intro x₁ x₂ hx₁ hx₂
      erw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx₁, hx₂]
  revert x
  induction a using SymmetricAlgebra.induction with
  | algebraMap c =>
    intro x
    have hX : equivariantOpCap X (equivariantChowCoefficientMap X
        (algebraMap ℚ (EquivariantChowCoefficients.{u} r) c)) =
        algebraMap ℚ (Module.End ℚ (CHT X)) c :=
      ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).commutes c
    have hF : equivariantOpCap F (equivariantChowCoefficientMap F
        (algebraMap ℚ (EquivariantChowCoefficients.{u} r) c)) =
        algebraMap ℚ (Module.End ℚ (CHT F)) c :=
      ((equivariantOpCap F).comp (equivariantChowCoefficientMap F)).commutes c
    rw [hX, hF, Module.algebraMap_end_apply, Module.algebraMap_end_apply, LinearMap.map_smul]
  | «ι» z =>
    induction z using TensorProduct.inductionOn with
    | tmul c χ =>
      intro x
      have hsmul : (c ⊗ₜ[ℤ] χ : TensorProduct ℤ ℚ
            (Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))) =
          c • ((1 : ℚ) ⊗ₜ[ℤ] χ) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, map_smul, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul,
        ← equivariantChowCharacterGenerator_eq χ]
      exact congrArg (c • ·) (hchar χ x)
    | add z₁ z₂ hz₁ hz₂ =>
      intro x
      rw [map_add, map_add, map_add, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.map_add, hz₁ x, hz₂ x]
  | mul a b ha hb =>
    intro x
    rw [map_mul, map_mul, map_mul, map_mul]
    exact (ha _).trans (congrArg _ (hb x))
  | add a b ha hb =>
    intro x
    rw [map_add, map_add, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.map_add, ha x, hb x]

/-- The pullback on character-localized equivariant Chow homology, `b ⊗ x ↦ b ⊗ q^!(x)`. -/
@[blueprint "localized_conormal_surjection_pullback"]
def localizedConormalSurjectionPullback {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) :
    LocalizedEquivariantChow X →ₗ[Localization (equivariantChowDenominators.{u} r)]
      LocalizedEquivariantChow F := by
  letI := Module.compHom (CHT X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  letI := Module.compHom (CHT F)
    ((equivariantOpCap F).comp (equivariantChowCoefficientMap F)).toRingHom
  let pull := conormalSurjectionTotalPullback i hi q
  let pullR : CHT X →ₗ[EquivariantChowCoefficients.{u} r] CHT F :=
    { toFun := pull
      map_add' := pull.map_add
      map_smul' := fun a x => conormalSurjectionTotalPullback_cap i hi q a x }
  exact LocalizedEquivariantChow.baseChange X F pullR

end HodgeAtoms.Stack
