module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.normalization_chart_branch_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.div_height_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_field_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_height_support
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum

/-! # With a finite-type model, `div` on a scheme stack is the identity-chart order

Step of `def.chow.stack_chow_scheme.div_forward.coeff_eq`: when a finite-type integral
closed substack model exists, the normalization branch of `div` computes the same chart
order. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- If `(h_U, ξ)` admits a finite-type integral closed substack model over a field, with
the model stack Deligne-Mumford, separated and of finite type over the field (the explicit
conjunct below, supplied by the fields of the integral closed substack), with the model
integral closed substack of dimension `k + 1` for some `0 ≤ k` and an étale surjective
representable chart whose points have range the closure of the model point, then
`div (schemeStack U) ξ f` at the image of `y` is the identity-chart order `ordAtlas` of
`def.chow.stack_ord_atlas`. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model"]
theorem div_forward_coeff_eq_div_eq_ordAtlas_model (U : Scheme.{u})
    [IsLocallyNoetherian U] (ξ : StackPoints (schemeStack U))
    (f : (functionField (schemeStack U) ξ)ˣ) (y : U)
    (hmodel : ∃ (K : Type u) (hK : Field K),
      letI := hK
      ∃ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X)
        (k : ℤ) (W : IntegralClosedSubstack Y),
        (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) =
          ⟨schemeStack U, ξ⟩ ∧
        (IsDeligneMumford Y.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack Y) ∧
        0 ≤ k ∧
        W.dimension =
          (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        ∃ (U₀ : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t ∧
          IsRepresentableWith (HoldsViaSome @Surjective) t ∧
          closure {ζ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver Y W.W).left))) :
    div (schemeStack U) ξ f (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y) =
      ordAtlas (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y
        (f : functionField (schemeStack U) ξ) := by
  classical
  obtain ⟨K, hK, Y, ζ, k, W, hpair, hX, hk, hW, U₀, t₀, ht₀, hts₀, hζ⟩ := hmodel
  letI := hK
  set ηU : StackPoints (schemeStack U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y
    with hηUdef
  set ηY : StackPoints Y.X :=
    Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z => StackPoints t.1)
      ηU hpair.symm with hηYdef
  set fY : (functionField Y.X ζ)ˣ :=
    Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      (functionField t.1 t.2)ˣ) f hpair.symm with hfYdef
  set pY : StackInGroupoids.Hom (schemeStack U) Y.X :=
    Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      StackInGroupoids.Hom (schemeStack U) t.1)
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) hpair.symm with hpYdef
  have hdiv_trans : div (schemeStack U) ξ f ηU = div Y.X ζ fY ηY := by
    have gen : ∀ (s : Σ Z : StackInGroupoids.{u}, StackPoints Z)
        (h : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = s)
        (g : (functionField s.1 s.2)ˣ) (θ : StackPoints s.1),
        div s.1 s.2 g θ =
          div Y.X ζ
            (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              (functionField t.1 t.2)ˣ) g h.symm)
            (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              StackPoints t.1) θ h.symm) := by
      rintro s rfl g θ
      rfl
    exact gen ⟨schemeStack U, ξ⟩ hpair f ηU
  have hord_trans : ordAtlas
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y
        (f : functionField (schemeStack U) ξ) =
      ordAtlas pY y (fY : functionField Y.X ζ) := by
    have gen : ∀ (s : Σ Z : StackInGroupoids.{u}, StackPoints Z)
        (h : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = s)
        (g : (functionField s.1 s.2)ˣ)
        (p : StackInGroupoids.Hom (schemeStack U) s.1),
        ordAtlas p y (g : functionField s.1 s.2) =
          ordAtlas
            (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              StackInGroupoids.Hom (schemeStack U) t.1) p h.symm) y
            ((Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              (functionField t.1 t.2)ˣ) g h.symm) : functionField Y.X ζ) := by
      rintro s rfl g p
      rfl
    exact gen ⟨schemeStack U, ξ⟩ hpair f
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  have hpY_point : StackPoints.ofScheme pY y = ηY := by
    have gen : ∀ (s : Σ Z : StackInGroupoids.{u}, StackPoints Z)
        (h : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = s)
        (p : StackInGroupoids.Hom (schemeStack U) s.1) (θ : StackPoints s.1),
        StackPoints.ofScheme p y = θ →
        StackPoints.ofScheme
          (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackInGroupoids.Hom (schemeStack U) t.1) p h.symm) y =
          Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints t.1) θ h.symm := by
      rintro s rfl p θ hp
      exact hp
    exact gen ⟨schemeStack U, ξ⟩ hpair
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) ηU hηUdef.symm
  have hid : schemeStackMap (𝟙 U) =
      Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor := by
    rw [schemeStackMap_def]
    simp only [CategoryTheory.Functor.map_id]
    show Pseudofunctor.ofPresheafMap (𝟙 (yoneda.obj U)) =
      Pseudofunctor.StrongTrans.id (Pseudofunctor.ofPresheaf (yoneda.obj U))
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (CategoryTheory.Pseudofunctor.ofPresheafMapId _)
  have hetId : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) := by
    rw [← hid]
    exact schemeStackMap_openImmersion_representableEtale (𝟙 U)
  have hpY_etale : IsRepresentableWith (HoldsViaSome @Etale) pY := by
    have gen : ∀ (s : Σ Z : StackInGroupoids.{u}, StackPoints Z)
        (h : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = s)
        (p : StackInGroupoids.Hom (schemeStack U) s.1),
        IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Etale)
          (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackInGroupoids.Hom (schemeStack U) t.1) p h.symm) := by
      rintro s rfl p hp
      exact hp
    exact gen ⟨schemeStack U, ξ⟩ hpair
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) hetId
  have hζheight : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) ζ = m ∧
      (m : ℤ) = k + 1 := by
    rw [pointHeight_iff_substackDimension Y hX (k + 1) ζ]
    exact ⟨W, U₀, t₀, hW, ht₀, hts₀, hζ⟩
  by_cases hc : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) ηY = m ∧
      (m : ℤ) = k
  · obtain ⟨F, hF, r, hr⟩ := stack_chart_field_rep Y hX ηY
    letI := hF
    obtain ⟨a, ha, _hpoints, hbranches⟩ :=
      normalizationField_branchSum Y hX k hk W hW U₀ t₀ ht₀ hts₀ ζ hζ
    set ν := Classical.choice (dmStackNormalization_exists K Y W) with hνdef
    set f' : (substackFunctionField Y W)ˣ := Units.map a.symm.toMonoidHom fY with hf'def
    have hmap : Units.map a.toMonoidHom f' = fY := by
      apply Units.ext
      simp [hf'def]
    obtain ⟨_hfin, hbranch⟩ := hbranches ν f'
    have hηr : ∃ m : ℕ,
        @height _ (specializationPreorder (StackPoints Y.X))
          (StackPoints.ofScheme r (IsLocalRing.closedPoint F)) = m ∧ (m : ℤ) = k := by
      rw [hr]
      exact hc
    have hdivQ := hbranch F r hηr
    rw [hr, hmap] at hdivQ
    have hordQ := model_ordAtlas_eq_weightedBranchSum Y hX k hk W hW U₀ t₀ ht₀ hts₀ ζ hζ
      a ha ν f' pY hpY_etale y r (hr.trans hpY_point.symm) (hpY_point ▸ hc)
    rw [hmap] at hordQ
    have hQ : (div Y.X ζ fY ηY : ℚ) =
        (ordAtlas pY y (fY : functionField Y.X ζ) : ℚ) := by
      rw [hdivQ, ← hordQ]
    rw [hdiv_trans, hord_trans]
    exact_mod_cast hQ
  · have hdiv0 : div Y.X ζ fY ηY = 0 := by
      by_contra hne
      exact hc (div_height_support Y hX k ζ hζheight fY ηY hne)
    have hord0 : ordAtlas pY y (fY : functionField Y.X ζ) = 0 := by
      refine model_ordAtlas_eq_zero_of_height_ne Y hX k ζ hζheight pY hpY_etale y fY ?_
      rw [hpY_point]
      exact hc
    rw [hdiv_trans, hord_trans, hdiv0, hord0]

end HodgeAtoms.Stack
