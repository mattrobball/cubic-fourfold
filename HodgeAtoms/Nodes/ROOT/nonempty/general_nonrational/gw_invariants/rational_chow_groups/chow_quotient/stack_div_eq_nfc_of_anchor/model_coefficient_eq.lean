module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_negative_coeff_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_toStack_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_nfc_eq_weighted
public import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

@[blueprint "stack_div_anchor_model_coefficient_eq"]
theorem stackDivAnchorModelCoefficientEq {K K' F F' : Type u}
    [Field K] [Field K'] [Field F] [Field F']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (k k' : ℤ) (hDim : k' = k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (W' : IntegralClosedSubstack Y)
    (hW' : W'.dimension = if 0 ≤ k' + 1 then ((k' + 1).toNat : WithBot ℕ∞) else ⊥)
    (U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)
    (ht' : IsRepresentableWith (HoldsViaSome @Etale) t')
    (hts' : IsRepresentableWith (HoldsViaSome @Surjective) t')
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t'.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)))
    (ν : normalizationDatum X W) (ν' : normalizationDatum Y W')
    (f : (substackFunctionField X W)ˣ)
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (r' : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) Y.X)
    (hRep : (⟨Y.X, StackPoints.ofScheme r' (IsLocalRing.closedPoint F')⟩ :
        Σ Z : StackInGroupoids.{u}, StackPoints Z) =
      ⟨X.X, StackPoints.ofScheme r₀ (IsLocalRing.closedPoint F)⟩) :
    normalizationFiberCoefficient Y k' W' hW' ν'
      (Units.map
        ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
        (Units.map (RingEquiv.cast
          (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
          (Eq.symm hY)).toMonoidHom
          (Units.map
            ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
            f))) r' =
    normalizationFiberCoefficient X k W hW ν f r₀ := by
  subst hDim
  by_cases hk : 0 ≤ k'
  · -- nonnegative case: reduce to retargeting + rep/normalization independence
    have hToStack : W'.W.toStack = W.W.toStack :=
      (stackDivAnchorModelToStackEq X Y ξ ζ hY W U₀ t₀ ht₀ hts₀ hξ W' U' t' ht' hts' hζ).1
    obtain ⟨νY, hCoeff⟩ := stackDivAnchorModelRetargetCoeff X Y ξ ζ hY k' W hW U₀ t₀ ht₀ hts₀ hξ W' hW' U' t' ht' hts' hζ hToStack ν f r₀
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
    have hPt : StackPoints.ofScheme r' (IsLocalRing.closedPoint F') =
        StackPoints.ofScheme
          (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm)
          (IsLocalRing.closedPoint F) := by
      have h1 : (⟨Y.X, StackPoints.ofScheme r' (IsLocalRing.closedPoint F')⟩ :
            Σ Z : StackInGroupoids.{u}, StackPoints Z) =
          ⟨Y.X, StackPoints.ofScheme
            (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm)
            (IsLocalRing.closedPoint F)⟩ := by
        rw [hRep]
        rw [ofScheme_ptCast ⟨X.X, ξ⟩ ⟨Y.X, ζ⟩ hY.symm _ r₀ (IsLocalRing.closedPoint F)]
        exact (pair_ptCast ⟨X.X, ξ⟩ ⟨Y.X, ζ⟩ hY.symm
          (StackPoints.ofScheme r₀ (IsLocalRing.closedPoint F))).symm
      obtain ⟨_, hHEq⟩ := Sigma.mk.inj_iff.mp h1
      exact heq_iff_eq.mp hHEq
    have hRepIndep :
        normalizationFiberCoefficient Y k' W' hW' νY
          (Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) r' =
        normalizationFiberCoefficient Y k' W' hW' νY
          (Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm) :=
      stack_nfd_independent_rep Y k' hk W' hW' νY _ r' _ hPt
    have hNormIndep :
        normalizationFiberCoefficient Y k' W' hW' ν'
          (Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) r' =
        normalizationFiberCoefficient Y k' W' hW' νY
          (Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) r' := by
      have hQ := stack_nfd_independent_normalization Y k' hk W' hW' νY ν'
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))) r'
      have e1 := stack_div_nfc_eq_weighted Y k' hk W' hW' νY
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))) r'
      have e2 := stack_div_nfc_eq_weighted Y k' hk W' hW' ν'
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))) r'
      have hcast :
          (normalizationFiberCoefficient Y k' W' hW' ν'
            (Units.map
              ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
              (Units.map (RingEquiv.cast
                (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
                (Eq.symm hY)).toMonoidHom
                (Units.map
                  ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                  f))) r' : ℚ) =
          (normalizationFiberCoefficient Y k' W' hW' νY
            (Units.map
              ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
              (Units.map (RingEquiv.cast
                (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
                (Eq.symm hY)).toMonoidHom
                (Units.map
                  ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                  f))) r' : ℚ) := by
        rw [e2, e1]
        exact hQ.symm
      exact_mod_cast hcast
    rw [hNormIndep, hRepIndep, hCoeff]
  · have hk' : k' < 0 := by omega
    rw [stackDivAnchorNegativeCoeffZero Y k' hk' W' hW' ν' _ r', stackDivAnchorNegativeCoeffZero X k' hk' W hW ν f r₀]

end HodgeAtoms.Stack
