module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.natural_flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_commute
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj DirectSum Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "S" => Spec (CommRingCat.of k)
local notation "C" => Classical.choose (equivariantChernOperations_compatible (K := k))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Under the comparison for a quotient torsor the first equivariant Chern class
acts by the ordinary first Chern operation of a descended bundle. -/
theorem torsorComparison_chern {X : AffineEquivariantDMStack k r}
    (w : EquivariantChowTest X) (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (e : StackOver.Hom (stackActionQuotient T w.source.stack w.source.action) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (B : StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (G : StackFiniteLocallyFreeModule M.X)
    (hG : Nonempty ((stackFiniteLocallyFree_pullback e.left G).carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientMap T w.source.stack X.stack w.source.action X.action w.hom).left B).carrier))
    (n : ℤ) (z : rationalChowGroup M.X n) :
    let D := fun i => Classical.choose
      (equivariantChowTorsorComparison_exists w.source M hM hW e he i)
    (equivariantChowChernClass X B 1).val w (inc[w.source, n + r] (D n z)) =
      inc[w.source, n - 1 + r] (D (n - 1) (C M hM G 1 n z)) := by
  classical
  intro D
  let W := w.source
  let q := stackActionQuotientForget T W.stack W.action
  let f := stackActionQuotientMap T W.stack X.stack W.action X.action w.hom
  obtain ⟨b, hb⟩ := exists_stablePair_codim_gt (k := k) (r := r) (n + r)
    W.toStackOver.chowDimension
    (max (W.toStackOver.chowDimension - (n + r - 1)) (M.chowDimension - (n - 1)))
  have hb₀ : W.toStackOver.chowDimension - (n + r - 1) < (b.codim : ℤ) := by omega
  have hb₁ : W.toStackOver.chowDimension - (n - 1 + r) < (b.codim : ℤ) := by omega
  let b₀ : EdidinGrahamStablePair (K := k) r (n + r - 1) W.toStackOver.chowDimension :=
    ⟨b.codim, hb₀, b.pair, b.classifying, b.classifies⟩
  let b₁ : EdidinGrahamStablePair (K := k) r (n - 1 + r) W.toStackOver.chowDimension :=
    ⟨b.codim, hb₁, b.pair, b.classifying, b.classifies⟩
  let a := b.toQuotient q
  let p := @CategoryStruct.comp (Over (schemeStack S)) _
    (b.mixed q).toOver (stackActionQuotient T W.stack W.action).toOver M.toOver a e
  let hU := (W.comparisons (n + r)).mixedDM b
  let F := stackFiniteLocallyFree_pullback (a.left.vcomp f.left) B
  have hF : Nonempty (F.carrier ≅ (stackFiniteLocallyFree_pullback p.left G).carrier) :=
    ⟨(stackFiniteLocallyFree_pullbackCompIso a.left f.left B).symm ≪≫
      stackFiniteLocallyFree_pullbackCarrierIsoAux a.left hG.some.symm ≪≫
      stackFiniteLocallyFree_pullbackCompIso a.left e.left G⟩
  obtain ⟨hf, hd, h₀⟩ := Classical.choose_spec
    (equivariantChowTorsorComparison_exists W M hM hW e he n) b (by omega)
  obtain ⟨hf', hd', h₁⟩ := Classical.choose_spec
    (equivariantChowTorsorComparison_exists W M hM hW e he (n - 1)) b₁
      (by change M.chowDimension - (n - 1) < (b.codim : ℤ); omega)
  have hin : equivariantChowEval W (n + r) hW b (D n z) =
      rationalChowReindex (show n + b.pair.dimension = n + r + b.pair.dimension - r by omega)
        (rationalChowFlatPullback hU hM p hf b.pair.dimension hd n z) :=
    LinearMap.congr_fun h₀ z
  have hout : equivariantChowEval W (n - 1 + r) hW b₁ (D (n - 1) (C M hM G 1 n z)) =
      rationalChowReindex (show n - 1 + b.pair.dimension = n - 1 + r + b.pair.dimension - r by omega)
        (rationalChowFlatPullback hU hM p hf b.pair.dimension hd (n - 1) (C M hM G 1 n z)) :=
    LinearMap.congr_fun h₁ (C M hM G 1 n z)
  have ordinaryChern_flat_reindex {U Y : StackOver (Spec (CommRingCat.of k))}
      (hU : IsSeparatedDMFiniteType U) (hY : IsSeparatedDMFiniteType Y) (p : StackOver.Hom U Y)
      (hp : IsFlatMorphismDMStacks p.left) (d : ℕ)
      (hd : IsPureRelativeDimensionDMStacks p.left d) (F : StackFiniteLocallyFreeModule Y.X)
      (G : StackFiniteLocallyFreeModule U.X)
      (hG : Nonempty (G.carrier ≅ (stackFiniteLocallyFree_pullback p.left F).carrier))
      (j : ℕ) (m n m' n' : ℤ) (e0 : m - (j : ℤ) = n) (e1 : m + (d : ℤ) = m')
      (e2 : m' - (j : ℤ) = n') (e3 : n' = n + (d : ℤ)) (t : rationalChowGroup Y.X m) :
      rationalChowFlatPullback hU hY p hp d hd n
          (rationalChowReindex e0
            ((Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY F j m t)) =
        rationalChowReindex e3
          (rationalChowReindex e2
            ((Classical.choose (equivariantChernOperations_compatible (K := k))) U hU G j m'
              (rationalChowReindex e1 (rationalChowFlatPullback hU hY p hp d hd m t)))) := by
    subst e0 e1 e2
    have h := (Classical.choose_spec (equivariantChernOperations_compatible (K := k)))
    rw [rationalChowReindex_self, rationalChowReindex_self, rationalChowReindex_self,
      h.2.2.2.2 U hU G _ j _ hG]
    exact (LinearMap.congr_fun (h.2.2.1 U Y hU hY F j m p hp d hd) t).symm
  have hflat := ordinaryChern_flat_reindex hU hM p hf b.pair.dimension hd G F hF 1
    n (n - 1) (n + r + b.pair.dimension - r) (n + r - 1 + b.pair.dimension - r)
    rfl (by omega) (by omega) (by omega) z
  rw [rationalChowReindex_self, ← hin] at hflat
  refine (equivariantChowChernClass_apply_lof_of_rank_one B w (n + r) hW b hb₀ (D n z)).trans ?_
  refine lof_eq_lof_of_eval W hW (by omega) b₀ hb₁ _ _ ?_
  refine hout.trans ?_
  rw [hflat]
  erw [LinearEquiv.apply_symm_apply (equivariantChowEval W (n + r - 1) hW b₀)]
  erw [rationalChowReindex_trans, rationalChowReindex_trans]

end HodgeAtoms.Stack
