module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_generic_evaluation_field_package_coarse_of_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_generic_evaluation_field_package_whole_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_generic_evaluation_field_package_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_generic_evaluation_field_package_field_compat

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The coarse-space package relating two normalization sources over different bases, and
the compatibility of the field isomorphisms with it: there is a morphism `Φw` between the
whole sources compatible with the inclusions and with `Φ`, an isomorphism of the selected
coarse spaces compatible with the coarse maps, a common scheme `C` with dense open
immersions into the selected dense affine opens compatible over that isomorphism, and a
function-field isomorphism `φ` of the whole sources pulling back along the two maps from
`C` to the same rational function, such that `φ` carries `ν.fieldIso x` to
`νY.fieldIso` of the transport of `x` along the canonical identifications of the function
fields of `W` and `W'` with the function fields at the identified points `ξ` and `ζ`. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation_field_package"]
theorem stackDivAnchorModelRetargetGenericEvaluationFieldPackage {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (W' : IntegralClosedSubstack Y)
    (hW' : W'.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)
    (ht' : IsRepresentableWith (HoldsViaSome @Etale) t')
    (hts' : IsRepresentableWith (HoldsViaSome @Surjective) t')
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t'.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)))
    (hToStack : W'.W.toStack = W.W.toStack)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.1]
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
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))) :
    ∃ (Φw : StackInGroupoids.Hom ν.sourceWhole.W.toStack νY.sourceWhole.W.toStack)
      (eM : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left ≅
        (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).1.left)
      (C : Scheme.{u})
      (pC₁ : C ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
      (pC₂ : C ⟶ (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.1)
      (φ : substackFunctionField ν.source ν.sourceWhole ≃+*
        substackFunctionField νY.source νY.sourceWhole),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Φw.vcomp (ClosedSubstack.inclusionOver νY.source νY.sourceWhole.W).left)
        ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp Φ)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom))
        (Φw.vcomp (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.1.left)) ∧
      (yoneda.map pC₂ ≫ (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.2.1 =
        yoneda.map pC₁ ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫
          eM.hom.hom) ∧
      IsOpenImmersion pC₁ ∧ IsOpenImmersion pC₂ ∧
      DenseRange pC₁ ∧ DenseRange pC₂ ∧
      (∀ [AlgebraicGeometry.IsIntegral C] [IsDominant pC₁] [IsDominant pC₂]
        (x : substackFunctionField ν.source ν.sourceWhole),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₂) (φ x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap pC₁) x) ∧
      ∀ x : substackFunctionField X W,
        φ (ν.fieldIso x) = νY.fieldIso
          ((((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose.trans
            (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY))).trans
            (coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose.symm) x) := by
  classical
  obtain ⟨Φw, Ψw, hΦw_incl, hΦΨw, hΨΦw⟩ :=
    stackDivAnchorModelRetargetGenericEvaluationFieldPackageWholeLift ν.source νY.source
      ν.sourceWhole.W νY.sourceWhole.W ν.source_is_whole νY.source_is_whole Φ Ψ hΦΨ hΨΦ
  let AS₁ := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole
  let AS₂ := selectedCoarseDenseAffineOpen νY.source νY.sourceWhole
  have hCoarse₂' := coarseModuliSpaceOfEquivTwoBases
    (ν.sourceWhole.W.toStackOver ν.source) (νY.sourceWhole.W.toStackOver νY.source)
    AS₁.2.2.2.2.1 AS₁.2.2.2.2.2.1 AS₁.2.2.2.2.2.2.1
    AS₂.2.2.2.2.1 AS₂.2.2.2.2.2.1 AS₂.2.2.2.2.2.2.1
    Φw Ψw hΦΨw hΨΦw AS₂.1.left AS₂.2.1.left AS₂.2.2.2.2.2.2.2.1
  obtain ⟨eM, C, pC₁, pC₂, φ, hModM, hCommM, hpC₁_open, hpC₂_open, hpC₁_dense, hpC₂_dense,
      hφ_pull⟩ :=
    coarsePairNativeComparison (ν.sourceWhole.W.toStackOver ν.source)
      AS₁.2.2.2.2.1 AS₁.2.2.2.2.2.1 AS₁.2.2.2.2.2.2.1
      AS₁.1.left AS₂.1.left AS₁.2.1.left (Φw.vcomp AS₂.2.1.left)
      AS₁.2.2.2.2.2.2.2.1 hCoarse₂'
      AS₁.2.2.1 AS₂.2.2.1 AS₁.2.2.2.1 AS₂.2.2.2.1
      AS₁.2.2.2.2.2.2.2.2.2.1 AS₂.2.2.2.2.2.2.2.2.2.1
      AS₁.2.2.2.2.2.2.2.2.2.2 AS₂.2.2.2.2.2.2.2.2.2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W').2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W').2.2
  obtain ⟨eWM, CW, pW₁, pW₂, φW, hModW, hCommW, hpW₁_open, hpW₂_open, hpW₁_dense, hpW₂_dense,
      hpullW, hφWtransport⟩ :=
    stackDivAnchorModelRetargetGenericEvaluationFieldPackageTransport X Y ξ ζ hY W U₀ t₀ ht₀ hts₀
      hξ W' U' t' ht' hts' hζ hToStack
  refine ⟨Φw, eM, C, pC₁, pC₂, φ, hΦw_incl, hModM, hCommM, hpC₁_open, hpC₂_open,
    hpC₁_dense, hpC₂_dense, hφ_pull, ?_⟩
  exact stackDivAnchorModelRetargetGenericEvaluationFieldPackageFieldCompat X Y W W' hToStack
    ν νY Φ hΦν Φw Ψw hΦw_incl hΦΨw hΨΦw eM C pC₁ pC₂ φ hModM hCommM hpC₁_open hpC₂_open
    hpC₁_dense hpC₂_dense hφ_pull eWM CW pW₁ pW₂ φW hModW hCommW hpW₁_open hpW₂_open
    hpW₁_dense hpW₂_dense hpullW
    ((((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose.trans
      (RingEquiv.cast
        (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          functionField p.1 p.2)
        (Eq.symm hY))).trans
      (coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose.symm))
    hφWtransport

end HodgeAtoms.Stack
