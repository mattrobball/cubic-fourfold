module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.cap_lift
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_c_proper_pushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem bigJFixed_localized_cap_lift
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    {Q : StackOver S} (hQ : IsSeparatedDMFiniteType Q)
    (p : StackOver.Hom Q (Base(H))) (hp : IsProperMorphismDMStacks hQ hH p)
    (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule Q.X)
    (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r) (hg : ∀ z t, (G.pullback z).rank t = r)
    (iso : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left E) ≅
      stackFiniteLocallyFree_toEtale G)
    (k : ℕ) {v w : ℤ} (hw : v - k = w)
    (a : rationalChowGroup Q.X v) (b : rationalChowGroup Q.X w)
    (he : DirectSum.lof ℚ ℤ _ _ (chernOperationsDMStacks Q hQ G r hg k v a) =
      DirectSum.lof ℚ ℤ _ _ b) :
    let lift := fun n (c : rationalChowGroup Q.X n) =>
      localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) n
        (trivialEquivariantChowLift 1 H hH hd n (chowProperPushforward ℂ n hQ hH p hp c))
    localizedEquivariantChernCap (trivialEquivariantDMStack H hH 1)
      (stackFiniteLocallyFree_pullback
        (trivialActionQuotientProjection Tgrp H desc hd).left E) k (lift v a) = lift w b := by
  subst w
  have hab : chernOperationsDMStacks Q hQ G r hg k v a = b :=
    DirectSum.of_injective (β := rationalChowGroup Q.X) _ he
  subst b
  let F : SmoothProjectiveComplexVariety := { scheme := S, structureMap := 𝟙 S, projective := complexSpecIdentity_isProjective }
  have h := bigJFixed_euler_cap_lift F (Wt := {0})
    (fun _ => FiniteLocallyFreeSheaf.free F.scheme Unit) H hH desc hd
    (fun _ => E) ⟨0, by simp⟩ k desc hd v (chowProperPushforward ℂ v hQ hH p hp a)
  rw [(Classical.choose_spec (equivariantChernOperations_compatible (K := ℂ))).1
    _ hH E k v r hr, ← chernOperationsPart3CProperPushforward (K := ℂ)
      _ hH E r hr v k Q hQ p hp a,
    chernOperationsDMStacks_eq_of_toEtale_iso Q hQ _ G r (stackFiniteLocallyFree_pullback_rank p.left E r hr) hg iso k v a] at h
  intro lift
  rw [localizedEquivariantChernCap_eq]
  refine Eq.trans ?_ h
  congr 2
  apply Subtype.ext
  exact (equivariantChowHomogeneousOperation_coe _ _ _).symm

end HodgeAtoms.Stack
