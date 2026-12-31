module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_coefficient_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_rep
public import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Step of `stack_div_eq_nfc_of_anchor`: the normalization fibre coefficient computed with
the model presentation that the stack divisor picks (the canonical function-field
isomorphism of the model applied to the transported unit, at the representative the
definition chooses) equals the coefficient computed from the anchor presentation. -/
@[blueprint "stack_div_anchor_model_branch"]
theorem stackDivAnchorModelBranch {K F Fc : Type u} [Field K] [Field F] [Field Fc]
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
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (hr₀ : StackPoints.ofScheme r₀ (IsLocalRing.closedPoint F) = η)
    (K' : Type u) (hK' : Field K') (Y : StackOver (Spec (CommRingCat.of K')))
    (ζ : StackPoints Y.X) (k' : ℤ) (hk' : 0 ≤ k') (W' : IntegralClosedSubstack Y)
    (hW'' : W'.dimension = if 0 ≤ k' + 1 then ((k' + 1).toNat : WithBot ℕ∞) else ⊥)
    (hζ' : ∃ (Um : Scheme.{u}) (tm : StackInGroupoids.Hom (schemeStack Um) W'.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) tm ∧
      IsRepresentableWith (HoldsViaSome @Surjective) tm ∧
        closure {ζ} = Set.range (StackPoints.ofScheme
          (tm.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)))
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (ν : normalizationDatum X W) (ν' : normalizationDatum Y W')
    (rc : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Fc))) Y.X)
    (hrc : StackPoints.ofScheme rc (IsLocalRing.closedPoint Fc) =
      Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints t.1) η hY.symm) :
    normalizationFiberCoefficient Y k' W' hW'' ν' (Units.map
      ((coarseGenericFunctionField Y W' ζ hζ').exists.choose).symm.toMonoidHom (Units.map
        (RingEquiv.cast
          (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
          hY.symm).toMonoidHom (Units.map
          ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
          f))) rc =
    normalizationFiberCoefficient X k W hW ν f r₀ := by
  have ofScheme_ptCast : ∀ (p q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : p = q)
      (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) p.1) (t : T),
      StackPoints.ofScheme
        (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          StackInGroupoids.Hom (schemeStack T) w.1) r E) t =
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints w.1) (StackPoints.ofScheme r t) E := by
    rintro p q rfl T r t
    rfl
  have pair_ptCast : ∀ (p q : Σ Z : StackInGroupoids.{u}, StackPoints Z) (E : p = q)
      (θ : StackPoints p.1),
      (⟨q.1, Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints t.1) θ E⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨p.1, θ⟩ := by
    rintro p q rfl θ
    rfl
  -- the model's dimension agrees with the anchor's
  have hdim : k' = k :=
    (stackDivAnchorModelDimensionEq X hX k (le_trans (by norm_num) hk) W hW U₀ t₀ ht₀ hts₀ ξ hξ
      Y ζ hY k' (le_trans (by norm_num) hk') W' hW''
      hζ'.choose hζ'.choose_spec.choose hζ'.choose_spec.choose_spec.1
      hζ'.choose_spec.choose_spec.2.1 hζ'.choose_spec.choose_spec.2.2).2
  -- the anchor representative transported to the model presentation
  have hr₀' : StackPoints.ofScheme
      (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm)
      (IsLocalRing.closedPoint F) =
      Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackPoints t.1) η hY.symm := by
    rw [ofScheme_ptCast ⟨X.X, ξ⟩ ⟨Y.X, ζ⟩ hY.symm _ r₀ (IsLocalRing.closedPoint F), hr₀]
  have hCrep : Nonempty ((F₂ : Type u) × (hF₂ : Field F₂) ×
      {r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F₂))) Y.X //
        StackPoints.ofScheme r (IsLocalRing.closedPoint F₂) =
          Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints t.1) η hY.symm}) :=
    ⟨F, inferInstance,
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm, hr₀'⟩
  obtain ⟨F₂, hF₂, r₀'', hr₀''⟩ := hCrep
  have himages : StackPoints.ofScheme rc (IsLocalRing.closedPoint Fc) =
      StackPoints.ofScheme r₀'' (IsLocalRing.closedPoint F₂) := hrc.trans hr₀''.symm
  rw [stack_nfd_independent_rep (K := K') (F₁ := Fc) (F₂ := F₂) Y k' hk' W' hW'' ν'
    (Units.map ((coarseGenericFunctionField Y W' ζ hζ').exists.choose).symm.toMonoidHom
      (Units.map (RingEquiv.cast
        (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
        hY.symm).toMonoidHom (Units.map
        ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
        f))) rc r₀'' himages]
  exact stackDivAnchorModelCoefficientEq X Y ξ ζ hY k k' hdim W hW U₀ t₀ ht₀ hts₀ hξ W' hW''
    hζ'.choose hζ'.choose_spec.choose hζ'.choose_spec.choose_spec.1
    hζ'.choose_spec.choose_spec.2.1 hζ'.choose_spec.choose_spec.2.2 ν ν' f r₀ r₀''
    (by rw [hr₀'', hr₀]
        exact pair_ptCast ⟨X.X, ξ⟩ ⟨Y.X, ζ⟩ hY.symm η)

end HodgeAtoms.Stack
