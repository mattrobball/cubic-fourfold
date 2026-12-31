module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_pull_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_fiber_degree

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- An equivalence between the sources of two normalization data of integral closed
substacks with the same underlying stack and with equal embedded closed substacks
under the identification of the ambient stacks, compatible with the normalization
morphisms, induces a bijection between the `k`-dimensional integral closed
substacks of the sources, corresponding objects being those matched by the inverse
equivalence, and the finite point fibre degrees of corresponding integral closed
substacks at a field-valued representative and at its transport to the second
model agree. -/
@[blueprint "stack_div_anchor_model_retarget_divisor_equiv"]
theorem stackDivAnchorModelRetargetDivisorEquiv {K K' F : Type u}
    [Field K] [Field K'] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (W' : IntegralClosedSubstack Y)
    (hToStack : W'.W.toStack = W.W.toStack)
    (hEmbedded : Eq.ndrec
      (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        ClosedSubstack w.1) W'.W hY = W.W)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (Ψ : StackInGroupoids.Hom νY.source.X ν.source.X)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _)))
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
      ν.nu.left))
    (hΨν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp ν.nu.left)
      (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack)))
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
    ∃ e : {D : IntegralClosedSubstack ν.source //
        D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k} ≃
      {D : IntegralClosedSubstack νY.source //
        D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k},
      (∀ (D : {D : IntegralClosedSubstack ν.source //
          D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k})
        (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (s : νY.source.X.toSchPseudofunctor.obj T),
        (e D).1.W.objects.prop T s ↔
          D.1.W.objects.prop T ((Ψ.app T).toFunctor.obj s)) ∧
      (∀ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k},
        finitePointFiberDegree
          ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp
            ((ν.nu ≫ ClosedSubstack.inclusionOver X W.W :
              ν.source.toOver ⟶ X.toOver).left)) r₀ =
        finitePointFiberDegree
          ((ClosedSubstack.inclusionOver νY.source (e D).1.W).left.vcomp
            ((νY.nu ≫ ClosedSubstack.inclusionOver Y W'.W :
              νY.source.toOver ⟶ Y.toOver).left))
          (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1)
            r₀ hY.symm)) := by
  classical
  obtain ⟨ηΦΨ⟩ := hΦΨ
  obtain ⟨ηΨΦ⟩ := hΨΦ
  obtain ⟨ηΦν⟩ := hΦν
  obtain ⟨ηΨν⟩ := hΨν
  let Idx₁ := {D : IntegralClosedSubstack ν.source //
    D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
  let Idx₂ := {D : IntegralClosedSubstack νY.source //
    D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
  have hExt : ∀ {B : Scheme.{u}} {S : StackOver B}
      {D D' : {D : IntegralClosedSubstack S //
        D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}},
      (∀ T s, D.1.W.objects.prop T s ↔ D'.1.W.objects.prop T s) → D = D' := by
    intro B S ⟨D, hD⟩ ⟨D', hD'⟩ hiff
    apply Subtype.ext
    cases D with | mk s1 f1 dm1 W1 ir1 ea1 er1 dim1 de1 =>
    cases D' with | mk s2 f2 dm2 W2 ir2 ea2 er2 dim2 de2 =>
    have hW : W1 = W2 := by
      cases W1 with | mk o1 _ _ _ _ =>
      cases W2 with | mk o2 _ _ _ _ =>
      congr 1
      cases o1
      cases o2
      congr 1
      funext T s
      exact propext (hiff T s)
    have hdim : dim1 = dim2 := hD.1.trans hD'.1.symm
    subst hW hdim
    rfl
  let toFun : Idx₁ → Idx₂ := fun D =>
    let h := stackDivAnchorModelRetargetPullIntegral νY.sourceWhole.isSeparated
      νY.sourceWhole.isFiniteType νY.sourceWhole.isDeligneMumford Φ Ψ ηΦΨ ηΨΦ D.1
    ⟨h.choose, by rw [h.choose_spec.1]; exact D.2.1, hk⟩
  let invFun : Idx₂ → Idx₁ := fun D =>
    let h := stackDivAnchorModelRetargetPullIntegral ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType ν.sourceWhole.isDeligneMumford Ψ Φ ηΨΦ ηΦΨ D.1
    ⟨h.choose, by rw [h.choose_spec.1]; exact D.2.1, hk⟩
  have hToSpec : ∀ (D : Idx₁) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : νY.source.X.toSchPseudofunctor.obj T),
      (toFun D).1.W.objects.prop T s ↔
        D.1.W.objects.prop T ((Ψ.app T).toFunctor.obj s) :=
    fun D T s => (stackDivAnchorModelRetargetPullIntegral νY.sourceWhole.isSeparated
      νY.sourceWhole.isFiniteType νY.sourceWhole.isDeligneMumford Φ Ψ ηΦΨ ηΨΦ
      D.1).choose_spec.2 T s
  have hInvSpec : ∀ (D : Idx₂) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : ν.source.X.toSchPseudofunctor.obj T),
      (invFun D).1.W.objects.prop T s ↔
        D.1.W.objects.prop T ((Φ.app T).toFunctor.obj s) :=
    fun D T s => (stackDivAnchorModelRetargetPullIntegral ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType ν.sourceWhole.isDeligneMumford Ψ Φ ηΨΦ ηΦΨ
      D.1).choose_spec.2 T s
  let e : Idx₁ ≃ Idx₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun D => by
        apply hExt
        intro T s
        erw [hInvSpec, hToSpec]
        let P₁ : ν.source.X.toSchPseudofunctor.ObjectProperty := D.1.W.objects
        have hIso : (P₁.prop T).IsClosedUnderIsomorphisms :=
          D.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        haveI : IsIso ((ηΦΨ.app T).toNatTrans.app s) := IsGroupoid.all_isIso _
        let iso := asIso ((ηΦΨ.app T).toNatTrans.app s)
        exact ⟨fun h => @ObjectProperty.prop_of_iso _ _ (P₁.prop T) hIso _ _ iso h,
          fun h => @ObjectProperty.prop_of_iso _ _ (P₁.prop T) hIso _ _ iso.symm h⟩
      right_inv := fun D => by
        apply hExt
        intro T s
        erw [hToSpec, hInvSpec]
        let P₂ : νY.source.X.toSchPseudofunctor.ObjectProperty := D.1.W.objects
        have hIso : (P₂.prop T).IsClosedUnderIsomorphisms :=
          D.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        haveI : IsIso ((ηΨΦ.app T).toNatTrans.app s) := IsGroupoid.all_isIso _
        let iso := asIso ((ηΨΦ.app T).toNatTrans.app s)
        exact ⟨fun h => @ObjectProperty.prop_of_iso _ _ (P₂.prop T) hIso _ _ iso h,
          fun h => @ObjectProperty.prop_of_iso _ _ (P₂.prop T) hIso _ _ iso.symm h⟩ }
  exact ⟨e, hToSpec, fun D =>
    stackDivAnchorModelRetargetFiberDegree X Y ξ ζ hY W W' hToStack hEmbedded ν νY Φ Ψ
      ηΦΨ ηΨΦ ηΦν ηΨν r₀ D.1 (e D).1 (hToSpec D)⟩

end HodgeAtoms.Stack
