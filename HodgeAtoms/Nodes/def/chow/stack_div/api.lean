module

public import HodgeAtoms.Nodes.«def».chow.stack_div
import all HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.div_height_support.ord_atlas_height_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- A nonzero principal divisor coefficient occurs at a point one specialization height
below the finite-height point whose closure carries the rational function. -/
theorem div_nonzero_height_succ {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (ξ η : StackPoints X.X)
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m)
    (f : (functionField X.X ξ)ˣ) (hne : div X.X ξ f η ≠ 0) :
    ∃ n : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = n ∧
      @height _ (specializationPreorder (StackPoints X.X)) ξ = ((n + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨m, hm⟩ := hξ
  have transport : ∀ (s₀ s : Σ Z : StackInGroupoids.{u}, StackPoints Z) (h : s₀ = s)
      (value : (functionField s₀.1 s₀.2)ˣ → StackPoints s₀.1 → ℤ) (k' : ℤ),
      (∀ g θ, value g θ ≠ 0 → ∃ m : ℕ,
        @height _ (specializationPreorder (StackPoints s₀.1)) θ = m ∧ (m : ℤ) = k') →
      (∃ m : ℕ, @height _ (specializationPreorder (StackPoints s₀.1)) s₀.2 = m ∧
        (m : ℤ) = k' + 1) →
      ∀ g θ, (@Eq.rec _ s₀ (fun t _ => (functionField t.1 t.2)ˣ → StackPoints t.1 → ℤ)
          value s h) g θ ≠ 0 →
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints s.1)) θ = m ∧
          (m : ℤ) = k') ∧
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints s.1)) s.2 = m ∧
          (m : ℤ) = k' + 1) := by
    rintro s₀ s rfl value k' hv hs g θ hne
    exact ⟨hv g θ hne, hs⟩
  unfold div at hne
  extract_lets Model at hne
  split at hne
  · rename_i hM
    generalize Classical.choice hM = M at hne
    obtain ⟨K', hK', Y, ζ, ⟨k', W⟩, hY, hk', hW, hζ⟩ := M
    dsimp only at hne
    have hs : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) ζ = m ∧
        (m : ℤ) = k' + 1 := by
      obtain ⟨U, t, he, hsu, hcl⟩ := hζ
      exact (pointHeight_iff_substackDimension Y
        ⟨W.isDeligneMumford, W.isSeparated, W.isFiniteType⟩ (k' + 1) ζ).mpr
        ⟨W, U, t, hW, he, hsu, hcl⟩
    obtain ⟨⟨m₁, h₁, h₁k⟩, ⟨m₂, h₂, h₂k⟩⟩ :=
      transport ⟨Y.X, ζ⟩ ⟨X.X, ξ⟩ hY _ k' (fun g θ h => by
        split at h
        · rename_i hθ
          exact hθ.1
        · exact absurd rfl h) hs f η hne
    have hsucc : m₂ = m₁ + 1 := by omega
    exact ⟨m₁, h₁, h₂.trans (congrArg (fun n : ℕ => (n : ℕ∞)) hsucc)⟩
  · rename_i hM
    by_cases hmpos : 0 < m
    · let k : ℤ := (m : ℤ) - 1
      have hk0 : 0 ≤ k := by dsimp [k]; omega
      have hmk : (m : ℤ) = k + 1 := by dsimp [k]; omega
      exfalso
      apply hM
      obtain ⟨W, U, t, hd, he, hsu, hcl⟩ :=
        (pointHeight_iff_substackDimension X hX (k + 1) ξ).mp ⟨m, hm, hmk⟩
      exact ⟨⟨K, inferInstance, X, ξ, ⟨(k, W), rfl, hk0, hd, U, t, he, hsu, hcl⟩⟩⟩
    · have hm0 : m = 0 := by omega
      have hξ0 : @height _ (specializationPreorder (StackPoints X.X)) ξ = 0 := by
        rw [hm, hm0]
        rfl
      exfalso
      apply hne
      split
      · rename_i h
        exact @ordAtlas_eq_zero_of_height_zero K _ X hX ξ hξ0 _ _
          (Classical.choice h.2).2.1 _ (Classical.choice h.2).2.2.1 _
      · rfl

/-- If `(X, ξ)` admits a finite-type integral closed substack model and, for every such model,
the transported point `η` has the model's codimension-one height and admits a field-valued
representative on which every normalization datum gives the same fibre coefficient `c`, then
`div X ξ f η = c`. -/
theorem div_eq_of_model_normalizationFiberCoefficient
    (X : StackInGroupoids.{u}) (ξ : StackPoints X)
    (f : (functionField X ξ)ˣ) (η : StackPoints X) (c : ℤ)
    (hmodel : ∃ (K : Type u) (hK : Field K),
      letI := hK
      ∃ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X)
        (k : ℤ) (W : IntegralClosedSubstack Y),
        (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X, ξ⟩ ∧
        0 ≤ k ∧
        W.dimension =
          (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t ∧
          IsRepresentableWith (HoldsViaSome @Surjective) t ∧
          closure {ζ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver Y W.W).left)))
    (heval : ∀ (K : Type u) (hK : Field K),
      letI := hK
      ∀ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X)
        (k : ℤ) (W : IntegralClosedSubstack Y)
        (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X, ξ⟩)
        (_hk : 0 ≤ k)
        (hW : W.dimension =
          (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥))
        (hζ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t ∧
          IsRepresentableWith (HoldsViaSome @Surjective) t ∧
          closure {ζ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver Y W.W).left))),
        let η' : StackPoints Y.X :=
          Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints t.1) η hY.symm
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) η' = m ∧ (m : ℤ) = k) ∧
        (∃ (F : Type u) (hF : Field F),
          letI := hF
          ∃ r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X,
            StackPoints.ofScheme r (IsLocalRing.closedPoint F) = η') ∧
        ∀ (ν : normalizationDatum Y W) (F : Type u) (hF : Field F),
          letI := hF
          ∀ (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X),
            StackPoints.ofScheme r (IsLocalRing.closedPoint F) = η' →
            normalizationFiberCoefficient Y k W hW ν
              (Units.map ((coarseGenericFunctionField Y W ζ hζ).exists.choose).symm.toMonoidHom
                (Units.map (RingEquiv.cast
                  (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
                  hY.symm).toMonoidHom f)) r = c) :
    div X ξ f η = c := by
  classical
  have diteEq : ∀ {P : Prop} {d : Decidable P} {t : P → ℤ} {e : ¬P → ℤ} {r : ℤ},
      P → (∀ h, t h = r) → @dite ℤ P d t e = r := by
    intro P d t e r hP h
    cases d with
    | isFalse hn => exact absurd hP hn
    | isTrue hP' => exact h hP'
  unfold div
  extract_lets Model
  split
  · rename_i hM
    generalize Classical.choice hM = M
    obtain ⟨K', hK', Y, ζ, ⟨k', W'⟩, hY, hk', hW'', hζ'⟩ := M
    dsimp +instances only
    have transportEq : ∀ (s : Σ Z : StackInGroupoids.{u}, StackPoints Z)
        (h : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = s)
        (value : (functionField Y.X ζ)ˣ → StackPoints Y.X → ℤ)
        (g : (functionField s.1 s.2)ˣ) (θ : StackPoints s.1) (rhs : ℤ),
        ((@Eq.ndrec _ (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z)
            (fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              (functionField t.1 t.2)ˣ → StackPoints t.1 → ℤ) value s h) g θ = rhs) ↔
        value (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            h.symm).toMonoidHom g)
          (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints t.1) θ h.symm) = rhs := by
      rintro s rfl value g θ rhs
      exact ⟨fun hval => hval, fun hval => hval⟩
    obtain ⟨hheight, ⟨F, hF, r₀, hr₀⟩, hcoeff⟩ :=
      heval K' hK' Y ζ k' W' hY hk' hW'' hζ'
    have hC : (∃ m' : ℕ, @height _ (specializationPreorder (StackPoints Y.X))
          (Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
            StackPoints t.1) η hY.symm) = m' ∧ (m' : ℤ) = k') ∧
        Nonempty ((Fc : Type u) × (hFc : Field Fc) ×
          {r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Fc))) Y.X //
            StackPoints.ofScheme r (IsLocalRing.closedPoint Fc) =
              Eq.ndrec (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
                StackPoints t.1) η hY.symm}) :=
      ⟨hheight, ⟨⟨F, hF, r₀, hr₀⟩⟩⟩
    refine (transportEq ⟨X, ξ⟩ hY _ _ _ _).mpr ?_
    refine diteEq hC (fun hθ => ?_)
    let R := Classical.choice hθ.2
    exact hcoeff (Classical.choice (dmStackNormalization_exists K' Y W'))
      R.1 R.2.1 R.2.2.1 R.2.2.2
  · rename_i hM
    exfalso
    apply hM
    obtain ⟨K, hK, Y, ζ, k, W, hY, hk, hW, hζ⟩ := hmodel
    exact ⟨⟨K, hK, Y, ζ, ⟨(k, W), hY, hk, hW, hζ⟩⟩⟩

/-- Without a finite-type integral closed substack model, the stack principal
coefficient on a scheme stack is the identity-chart order: the second branch of `div`
applies, and chart agreement identifies its chosen chart order with the identity chart. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_no_model"]
theorem div_forward_coeff_eq_div_eq_ordAtlas_no_model (U : Scheme.{u})
    [IsLocallyNoetherian U] (ξ : StackPoints (schemeStack U))
    (f : (functionField (schemeStack U) ξ)ˣ) (y : U)
    (hmodel : ¬ ∃ (K : Type u) (hK : Field K),
      letI := hK
      ∃ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X)
        (k : ℤ) (W : IntegralClosedSubstack Y),
        (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) =
          ⟨schemeStack U, ξ⟩ ∧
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
  have hid : schemeStackMap (𝟙 U) =
      Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor := by
    rw [schemeStackMap_def]
    simp only [CategoryTheory.Functor.map_id]
    show Pseudofunctor.ofPresheafMap (𝟙 (yoneda.obj U)) =
      Pseudofunctor.StrongTrans.id (Pseudofunctor.ofPresheaf (yoneda.obj U))
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (Pseudofunctor.ofPresheafMapId _)
  have het : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) := by
    rw [← hid]
    exact schemeStackMap_openImmersion_representableEtale (𝟙 U)
  have hDM : IsDeligneMumford (schemeStack U) := schemeStack_isDeligneMumford U
  unfold div
  extract_lets Model
  split
  · rename_i hm
    exfalso
    apply hmodel
    obtain ⟨K, hK, Y, ζ, ⟨k, W⟩, hY, hk, hW, hζ⟩ := Classical.choice hm
    exact ⟨K, hK, Y, ζ, k, W, hY, hk, hW, hζ⟩
  · rename_i hm
    split
    · rename_i hchart
      let c := Classical.choice hchart.2
      letI := c.2.1
      exact ordAtlas_eq_of_point_eq hDM ξ f c.1.2.1
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
        c.2.2.1 het c.1.2.2 y c.2.2.2
    · rename_i hchart
      exact absurd ⟨hDM, ⟨⟨⟨U,
        Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor, y⟩,
        inferInstance, het, rfl⟩⟩⟩ hchart

end HodgeAtoms.Stack
