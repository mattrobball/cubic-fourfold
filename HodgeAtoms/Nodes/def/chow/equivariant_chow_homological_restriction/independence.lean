module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction_reduction
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction_reduction.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.common_refinement
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flat_comp
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.quotient_flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.quotient_point
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.stage_independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Quot" n:max A:max => stackActionQuotient (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Fn" X:max => StackInGroupoids.toSchPseudofunctor (StackOver.X X)
set_option quotPrecheck false in
local notation "lof[" W ", " n "]" =>
  DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) n

/-- Reindexing a class before the torsor comparison does not change the result in total Chow
homology. -/
private theorem lof_torsorComp_reindex (V : AffineEquivariantDMStack k r)
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (hV : Nonempty (GeometricPoint V.toStackOver.X)) (d : StackOver.Hom (Quot r V) M)
    (hd : ∀ x : Scheme.{u}ᵒᵖ, (d.left.app ⟨x⟩).toFunctor.IsEquivalence) {m n : ℤ} (e : m = n)
    (z : rationalChowGroup M.X m) :
    lof[V, n + r] (torsorComp V M hM hV d hd n (rationalChowReindex e z)) =
      lof[V, m + r] (torsorComp V M hM hV d hd m z) := by
  subst e
  rw [rationalChowReindex_self]

/-- The pullback of a tuple's class to a stack over the tuple: it is the flat pullback of `x`
from `Y`. -/
private theorem tuple_pullback (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)) (t : HRTuple ρ Y j hY)
    (x : EquivariantChowGroup Y j)
    (hf : IsFlatMorphismDMStacks (coherentActionUnderlyingMap (Torus r)
      t.w.source.stack t.w.source.action Y.stack Y.action t.w.hom).left)
    (hd : IsPureRelativeDimensionDMStacks (coherentActionUnderlyingMap (Torus r)
      t.w.source.stack t.w.source.action Y.stack Y.action t.w.hom).left t.dim)
    (V : AffineEquivariantDMStack k r) (hV : Nonempty (GeometricPoint V.toStackOver.X))
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (d : StackOver.Hom (Quot r V) M)
    (hd' : ∀ x : Scheme.{u}ᵒᵖ, (d.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (φ : V.action.action ⟶ t.w.source.action.action) (h : V.action.action ⟶ Y.action.action)
    (hh : Nonempty (φ ≫ t.w.hom ≅ h))
    (π : StackOver.Hom M (t.a.mixed (stackActionQuotientForget (Torus s)
      (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)))
    (hsq : Nonempty (@Iso (Fn (Quot r V) ⟶ Fn (t.a.mixed (stackActionQuotientForget (Torus s)
        (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action))) _
      ((stackActionQuotientMap (Torus r) V.stack t.w.source.stack V.action t.w.source.action
        φ).left ≫ t.e.left)
      (d.left ≫ π.left)))
    {n : ℕ} (hπ : IsFlatMorphismDMStacks π.left) (dπ : IsPureRelativeDimensionDMStacks π.left n)
    {m : ℕ} (hm : m = t.dim + n)
    (hhf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap (Torus r) V.stack V.action Y.stack Y.action h).left)
    (hhd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap (Torus r) V.stack V.action Y.stack Y.action h).left m) :
    lof[V, j + (t.a.pair.dimension : ℤ) - s + n + r]
        (torsorComp V M hM hV d hd' (j + (t.a.pair.dimension : ℤ) - s + n)
          (rationalChowFlatPullback hM (((Y.restrictGroup ρ).comparisons j).mixedDM t.a) π hπ n dπ
            (j + (t.a.pair.dimension : ℤ) - s)
            (equivariantChowEval (Y.restrictGroup ρ) j hY t.a ((HRTuple.F' t).symm
              (equivariantChowFlatPullback t.w.source Y t.w.hom hf t.dim hd j x))))) =
      lof[V, j + (m : ℤ)] (equivariantChowFlatPullback V Y h hhf m hhd j x) := by
  obtain ⟨uφ, dφ⟩ := flat_pure_of_quotient_square V t.w.source φ M _ d hd' t.e t.he π hsq hπ dπ
  obtain ⟨c⟩ := hh
  rw [← torsorComp_flatPullback V t.w.source M _ hM
    (((Y.restrictGroup ρ).comparisons j).mixedDM t.a) hV t.hW d hd' t.e t.he φ π uφ n dφ hπ dπ hsq,
    ← HRTuple.lof_F' t, LinearEquiv.apply_symm_apply]
  exact equivariantChowTotalFlat_triangle V t.w.source Y φ t.w.hom h c uφ dφ hf hd hhf hhd hm j x

/-- Any two induced tests at the same degree recover the same restricted class. -/
theorem hrIndep (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)) :
    HRIndep ρ Y j hY := by
  rw [hrIndep_iff]
  intro t₁ t₂ x hf₁ hd₁ hf₂ hd₂
  let Z := Y.restrictGroup ρ
  let z := stackActionQuotientForget (Torus s) Z.stack Z.action
  have hM : IsSeparatedDMFiniteType (t₁.a.common t₂.a z) :=
    (Z.comparisons j).comparisonDM t₁.a t₂.a
  obtain ⟨V, h, φ₁, φ₂, d, hd, hh₁, hh₂, sq₁, sq₂⟩ := exists_commonRefinement ρ Y j t₁.a t₂.a
    t₁.w t₂.w t₁.e t₂.e t₁.hind t₂.hind
  apply (equivariantChowEval Z j hY t₁.a).injective
  apply ((egPairPullbacksBijective s Z.stack Z.action Z.isDM j (Z.comparisons j) hY).1
    t₁.a t₂.a).1
  refine Eq.trans ?_ (equivariantChowEval_common Z j hY t₁.a t₂.a _).symm
  by_cases hV : Nonempty (GeometricPoint V.toStackOver.X)
  swap
  · have he : ¬ Nonempty (GeometricPoint (t₁.a.common t₂.a z).X) := by
      intro hc
      obtain ⟨d', -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d
        ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => hd (op U))
      exact hV (nonempty_geometricPoint_of_quotient V (nonempty_geometricPoint_of_hom d'.left hc))
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ he
    exact (rationalChowGroup_subsingleton_of_isEmpty (t₁.a.common t₂.a z).X _).elim _ _
  have fst₁ := (Z.comparisons j).fstFlat t₁.a t₂.a
  have fst₂ := (Z.comparisons j).fstDim t₁.a t₂.a
  have snd₁ := (Z.comparisons j).sndFlat t₁.a t₂.a
  have snd₂ := (Z.comparisons j).sndDim t₁.a t₂.a
  obtain ⟨uφ, dφ⟩ := flat_pure_of_quotient_square V t₁.w.source φ₁ _ _ d hd t₁.e t₁.he _ sq₁
    fst₁ fst₂
  obtain ⟨hhf, hhd⟩ := equivariant_flat_pure_of_comp V t₁.w.source Y φ₁ t₁.w.hom h hh₁.some
    uφ dφ hf₁ hd₁
  have k₁ := tuple_pullback ρ Y j hY t₁ x hf₁ hd₁ V hV _ hM d hd φ₁ h hh₁ _ sq₁ fst₁ fst₂ rfl
    hhf hhd
  have hdim : t₁.dim + t₂.a.pair.dimension = t₂.dim + t₁.a.pair.dimension := by
    have h₁ := t₁.dim_cast
    have h₂ := t₂.dim_cast
    omega
  have k₂ := tuple_pullback ρ Y j hY t₂ x hf₂ hd₂ V hV _ hM d hd φ₂ h hh₂ _ sq₂ snd₁ snd₂ hdim
    hhf hhd
  refine (LinearMap.congr_fun (EdidinGrahamChowComparisons.fstPullback_def (Z.comparisons j)
    t₁.a t₂.a) _).trans (Eq.trans ?_ (LinearMap.congr_fun
      (EdidinGrahamChowComparisons.sndPullback_def (Z.comparisons j) t₁.a t₂.a) _).symm)
  apply (torsorComp V _ hM hV d hd _).injective
  apply DirectSum.of_injective (β := fun v : ℤ => EquivariantChowGroup V v) _
  refine k₁.trans (k₂.symm.trans ?_)
  exact (lof_torsorComp_reindex V _ hM hV d hd (show j + (t₂.a.pair.dimension : ℤ) - s +
    t₁.a.pair.dimension = j + t₁.a.pair.dimension - s + t₂.a.pair.dimension by omega) _).symm

end HodgeAtoms.Stack
