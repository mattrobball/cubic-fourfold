module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.«def».chow.stack_div.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_branch
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
@[blueprint "stack_div_eq_nfc_of_anchor"]
theorem stack_div_eq_nfc_of_anchor {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (ξ : StackPoints X.X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (f : (substackFunctionField X W)ˣ) (η : StackPoints X.X)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
      (m : ℤ) = k)
    {F : Type u} [Field F]
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (hr₀ : StackPoints.ofScheme r₀ (IsLocalRing.closedPoint F) = η) :
    div X.X ξ (Units.map
      ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
      f) η =
    normalizationFiberCoefficient X k W hW (Classical.choice (dmStackNormalization_exists K X W)) f r₀ := by
  classical
  obtain ⟨m, hmη, hmk⟩ := hη
  have height_ptCast : ∀ (p q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : p = q)
      (θ : StackPoints p.1),
      @height _ (specializationPreorder (StackPoints q.1))
        (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          StackPoints t.1) θ E) =
      @height _ (specializationPreorder (StackPoints p.1)) θ := by
    rintro p q rfl θ
    rfl
  have ofScheme_ptCast : ∀ (p q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : p = q)
      (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) p.1) (t : T),
      StackPoints.ofScheme
        (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          StackInGroupoids.Hom (schemeStack T) w.1) r E) t =
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints w.1) (StackPoints.ofScheme r t) E := by
    rintro p q rfl T r t
    rfl
  refine div_eq_of_model_normalizationFiberCoefficient X.X ξ _ η _
    ⟨K, inferInstance, X, ξ, k, W, rfl, hk, hW, ⟨U₀, t₀, ht₀, hts₀, hξ⟩⟩ ?_
  intro K' hK' Y ζ k' W' hY hk' hW'' hζ'
  have hCheight : @height _ (specializationPreorder (StackPoints Y.X))
      (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints t.1) η hY.symm) = m :=
    (height_ptCast ⟨X.X, ξ⟩ ⟨Y.X, ζ⟩ hY.symm η).trans hmη
  have hCk : (m : ℤ) = k' :=
    hmk.trans (stackDivAnchorModelDimensionEq X hX k (le_trans (by norm_num) hk) W hW U₀ t₀
      ht₀ hts₀ ξ hξ Y ζ hY k' (le_trans (by norm_num) hk') W' hW'' hζ'.choose
      hζ'.choose_spec.choose hζ'.choose_spec.choose_spec.1
      hζ'.choose_spec.choose_spec.2.1 hζ'.choose_spec.choose_spec.2.2).2.symm
  have hr₀' : StackPoints.ofScheme
      (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm)
      (IsLocalRing.closedPoint F) =
      Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints t.1) η hY.symm := by
    rw [ofScheme_ptCast ⟨X.X, ξ⟩ ⟨Y.X, ζ⟩ hY.symm _ r₀ (IsLocalRing.closedPoint F), hr₀]
  refine ⟨⟨m, hCheight, hCk⟩, ⟨F, inferInstance,
    Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm, hr₀'⟩, ?_⟩
  intro ν' Fc hFc rc hrc
  exact stackDivAnchorModelBranch X hX k hk W hW U₀ t₀ ht₀ hts₀ ξ hξ f η r₀ hr₀
    K' hK' Y ζ k' hk' W' hW'' hζ' hY
    (Classical.choice (dmStackNormalization_exists K X W)) ν' rc hrc

end HodgeAtoms.Stack