module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.Induction

/-!
# The coproduct of affine opens around matching centres is an atlas in the site

Generic step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site`
(Stacks Project, Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): given an etale
atlas `E` of a presheaf `A` and a bounded set `I` of points of `E` such that every point of `E`
has, after a common field extension of residue fields, the same section of `A` as some point of
`I`, the coproduct of affine open neighbourhoods of the points of `I`, each of size below a
cardinal `κ0` below the cutoff of a big fppf site `B`, is an etale presentation of `A` by a
scheme contained in `B`. Surjectivity is checked after passage to residue fields, where the
matching hypothesis supplies the required point.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `A` be a presheaf of sets on all schemes in universe `u`, `E` a scheme with an etale
atlas map `aE : h_E ⟶ A`, `B` a big fppf site in universe `u`, and `κ0` a cardinal in universe
`u` with `ℵ₀ ≤ κ0 < B.cutoff`. Let `I` be a set of points of `E` of cardinal at most `κ0`, such
that every point of `I` lies in an affine open of `E` of size at most `κ0`, and such that for
every point `e0` of `E` there are a point `e` in `I`, a field `Ω` in universe `u`, and morphisms
`Spec Ω ⟶ Spec κ(e)` and `Spec Ω ⟶ Spec κ(e0)`, over which the sections of `A` given by the
atlas at `e` and at `e0` become equal. Then `A` has an etale presentation by a scheme contained
in `B`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_coproduct_atlas"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_coproductAtlas
    {A : SchemePresheaf.{u}} (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A)
    (haE : EtaleAtlas aE)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (κ0 : Cardinal.{u}) (hκ0 : Cardinal.aleph0 ≤ κ0)
    (hκ0B : κ0 < B.cutoff)
    (I : Set E) (hI : Cardinal.mk ↥I ≤ κ0)
    (hU : ∀ e ∈ I, ∃ U : E.affineOpens, e ∈ U.val ∧ (Stacks.AlgebraicGeometry.Scheme.size U.val.toScheme) ≤ κ0)
    (hmatch : ∀ e0 : E, ∃ e ∈ I, ∃ (Ω : Type u) (_ : Field Ω)
      (ψ : Spec (.of Ω) ⟶ Spec (E.residueField e))
      (ψ0 : Spec (.of Ω) ⟶ Spec (E.residueField e0)),
      A.map (Opposite.op ψ)
          (aE.app (Opposite.op (Spec (E.residueField e))) (E.fromSpecResidueField e)) =
        A.map (Opposite.op ψ0)
          (aE.app (Opposite.op (Spec (E.residueField e0))) (E.fromSpecResidueField e0))) :
    ∃ π : EtalePresentation A, B.Contains π.U := by
  classical
  -- Choose an affine open neighbourhood of each point of `I`.
  have hU' : ∀ e : ↥I, ∃ U : E.affineOpens, (e : E) ∈ U.val ∧ (Stacks.AlgebraicGeometry.Scheme.size U.val.toScheme) ≤ κ0 :=
    fun e ↦ hU e e.property
  choose U hUmem hUsize using hU'
  -- The open union `Dopen` of the chosen neighbourhoods (with an extra empty open
  -- so that the index type is nonempty even when `I` is empty).
  let V : Option ↥I → E.Opens := fun j ↦ match j with
    | none => ⊥
    | some e => (U e).val
  let Dopen : E.Opens := ⨆ j, V j
  have hmemD : ∀ e ∈ I, e ∈ Dopen := fun e he ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨e, he⟩, hUmem ⟨e, he⟩⟩
  -- A scheme with no points has size at most `ℵ₀`.
  have hsize_empty : ∀ {X : Scheme.{u}}, IsEmpty (↥X) → (Stacks.AlgebraicGeometry.Scheme.size X) ≤ Cardinal.aleph0 := by
    intro X hX
    have h1 : Subsingleton X.affineOpens :=
      ⟨fun U V ↦ Subtype.ext (SetLike.ext fun x ↦ (hX.false x).elim)⟩
    have h2 : ∀ U : X.affineOpens, Cardinal.mk Γ(X, U.val) ≤ Cardinal.aleph0 := by
      intro U
      have hU : U.val = ⊥ := SetLike.ext fun x ↦ (hX.false x).elim
      have hs : Subsingleton Γ(X, U.val) := by
        rw [hU]
        infer_instance
      exact (Cardinal.le_one_iff_subsingleton.mpr hs).trans Cardinal.one_le_aleph0
    unfold Stacks.AlgebraicGeometry.Scheme.size
    refine max_le le_rfl (max_le ?_ (ciSup_le' fun U ↦ h2 U))
    exact (Cardinal.le_one_iff_subsingleton.mpr h1).trans Cardinal.one_le_aleph0
  -- The size of `Dopen` is at most `κ0`, by the open-cover size bound applied to
  -- the preimages of the chosen opens.
  have hsizeD : (Stacks.AlgebraicGeometry.Scheme.size Dopen.toScheme) ≤ κ0 := by
    have hcov : (⨆ j, (Dopen.ι ⁻¹ᵁ V j)) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩
    have hle := Stacks.AlgebraicGeometry.Scheme.size_le_of_iSup_eq_top (fun j ↦ Dopen.ι ⁻¹ᵁ V j) hcov
    refine le_trans hle (max_le ?_ ?_)
    · calc Cardinal.mk (Option ↥I) = Cardinal.mk ↥I + 1 := Cardinal.mk_option
        _ ≤ κ0 + 1 := add_le_add hI le_rfl
        _ = κ0 := Cardinal.add_one_eq hκ0
    · refine ciSup_le' fun j ↦ ?_
      cases j with
      | none =>
        have hbot : (Dopen.ι ⁻¹ᵁ V none) = ⊥ := by
          ext x
          simp [show V none = ⊥ from rfl]
        rw [hbot]
        have hempty : IsEmpty (↥((⊥ : Dopen.toScheme.Opens).toScheme)) :=
          ⟨fun x ↦ by simpa using x.property⟩
        exact (hsize_empty hempty).trans hκ0
      | some e =>
        have hle' : (U e).val ≤ Dopen := le_iSup V (some e)
        calc (Stacks.AlgebraicGeometry.Scheme.size ((Dopen.ι ⁻¹ᵁ V (some e)).toScheme)) = (Stacks.AlgebraicGeometry.Scheme.size (U e).val.toScheme) :=
              Stacks.AlgebraicGeometry.Scheme.size_congr (Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage Dopen hle').symm
          _ ≤ κ0 := hUsize e
  -- The atlas map for `Dopen`, as a composite.
  let aD : yoneda.obj Dopen.toScheme ⟶ A := yoneda.map Dopen.ι ≫ aE
  have het : MorphismProperty.presheaf @Etale aD := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (show Etale Dopen.ι from inferInstance)) haE.etale
  let hrD : yoneda.relativelyRepresentable aD := het.rep
  let hrE : yoneda.relativelyRepresentable aE := haE.relativelyRepresentable
  -- Naturality of `aE` at the identity section.
  have hnat : ∀ {W : Scheme.{u}} (h : W ⟶ E),
      aE.app (Opposite.op W) h =
        A.map (Opposite.op h) (aE.app (Opposite.op E) (𝟙 E)) := by
    intro W h
    have hnat := NatTrans.naturality_apply aE (Opposite.op h) (𝟙 E)
    simpa using hnat
  -- The projection `R → E` from the pullback of `aD` along `aE` is surjective:
  -- a point of `R` over `e0` is supplied by the common field point of `hmatch`.
  have hsR : Surjective (hrD.snd aE) := by
    refine ⟨fun e0 ↦ ?_⟩
    obtain ⟨e, heI, Ω, hΩf, ψ, ψ0, heq⟩ := hmatch e0
    letI := hΩf
    let φE : Spec (CommRingCat.of Ω) ⟶ E := ψ ≫ E.fromSpecResidueField e
    let φ0 : Spec (CommRingCat.of Ω) ⟶ E := ψ0 ≫ E.fromSpecResidueField e0
    have hrange : Set.range φE ⊆ Set.range Dopen.ι := by
      intro y hy
      obtain ⟨t, rfl⟩ := hy
      have ht : φE t = e := Scheme.fromSpecResidueField_apply e (ψ t)
      rw [ht, Scheme.Opens.range_ι]
      exact hmemD e heI
    let φD : Spec (CommRingCat.of Ω) ⟶ Dopen.toScheme :=
      IsOpenImmersion.lift Dopen.ι φE hrange
    have hφD : φD ≫ Dopen.ι = φE := IsOpenImmersion.lift_fac Dopen.ι φE hrange
    have keyE : aE.app (Opposite.op (Spec (CommRingCat.of Ω))) φE =
        A.map (Opposite.op ψ)
          (aE.app (Opposite.op (Spec (E.residueField e))) (E.fromSpecResidueField e)) := by
      rw [hnat φE, hnat (E.fromSpecResidueField e)]
      show A.map (Opposite.op (E.fromSpecResidueField e) ≫ Opposite.op ψ) _ = _
      exact ConcreteCategory.congr_hom (A.map_comp _ _) _
    have key0 : aE.app (Opposite.op (Spec (CommRingCat.of Ω))) φ0 =
        A.map (Opposite.op ψ0)
          (aE.app (Opposite.op (Spec (E.residueField e0))) (E.fromSpecResidueField e0)) := by
      rw [hnat φ0, hnat (E.fromSpecResidueField e0)]
      show A.map (Opposite.op (E.fromSpecResidueField e0) ≫ Opposite.op ψ0) _ = _
      exact ConcreteCategory.congr_hom (A.map_comp _ _) _
    have compat : yoneda.map φD ≫ aD = yoneda.map φ0 ≫ aE := by
      have step1 : yoneda.map φD ≫ aD = yoneda.map φE ≫ aE := by
        show yoneda.map φD ≫ (yoneda.map Dopen.ι ≫ aE) = yoneda.map φE ≫ aE
        rw [← Category.assoc, ← yoneda.map_comp, hφD]
      rw [step1]
      have hye1 : yonedaEquiv (yoneda.map φE ≫ aE) =
          aE.app (Opposite.op (Spec (CommRingCat.of Ω))) φE := rfl
      have hye0 : yonedaEquiv (yoneda.map φ0 ≫ aE) =
          aE.app (Opposite.op (Spec (CommRingCat.of Ω))) φ0 := rfl
      apply (Equiv.apply_eq_iff_eq yonedaEquiv).mp
      rw [hye1, hye0, keyE, key0]
      exact heq
    let lam : Spec (CommRingCat.of Ω) ⟶ hrD.pullback aE := hrD.lift' φD φ0 compat
    refine ⟨lam (IsLocalRing.closedPoint Ω), ?_⟩
    calc hrD.snd aE (lam (IsLocalRing.closedPoint Ω))
        = (lam ≫ hrD.snd aE) (IsLocalRing.closedPoint Ω) := rfl
      _ = φ0 (IsLocalRing.closedPoint Ω) := by rw [hrD.lift'_snd φD φ0 compat]
      _ = e0 := Scheme.fromSpecResidueField_apply e0 (ψ0 (IsLocalRing.closedPoint Ω))
  -- Hence every base change of `aD` along a morphism from a scheme is surjective:
  -- the composite cover `P ×_E R → P → T` (with `P` the pullback for `aE` and `R`
  -- as above) supplies a lift to `D`, and therefore a point of the pullback over
  -- each point of `T`.
  have hs : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ A), Surjective (hrD.snd g) := by
    intro T g
    have : Surjective (hrD.snd aE) := hsR
    let S : Scheme.{u} := Limits.pullback (hrE.fst' g) (hrD.snd aE)
    let π : S ⟶ T := Limits.pullback.fst (hrE.fst' g) (hrD.snd aE) ≫ hrE.snd g
    let ℓ : S ⟶ Dopen.toScheme :=
      Limits.pullback.snd (hrE.fst' g) (hrD.snd aE) ≫ hrD.fst' aE
    have hwR := (hrD.isPullback' aE).w
    have hwP := (hrE.isPullback' g).w
    have hcond : yoneda.map (Limits.pullback.snd (hrE.fst' g) (hrD.snd aE)) ≫
          yoneda.map (hrD.snd aE) =
        yoneda.map (Limits.pullback.fst (hrE.fst' g) (hrD.snd aE)) ≫
          yoneda.map (hrE.fst' g) := by
      rw [← yoneda.map_comp, ← yoneda.map_comp, ← Limits.pullback.condition]
    have compat : yoneda.map ℓ ≫ aD = yoneda.map π ≫ g := by
      calc yoneda.map ℓ ≫ aD
          = yoneda.map (Limits.pullback.snd (hrE.fst' g) (hrD.snd aE)) ≫
              yoneda.map (hrD.snd aE) ≫ aE := by
            show yoneda.map (Limits.pullback.snd (hrE.fst' g) (hrD.snd aE) ≫
                hrD.fst' aE) ≫ aD = _
            simp only [yoneda.map_comp, Category.assoc, hwR]
        _ = yoneda.map (Limits.pullback.fst (hrE.fst' g) (hrD.snd aE)) ≫
              yoneda.map (hrE.fst' g) ≫ aE := by
            rw [← Category.assoc, hcond, Category.assoc]
        _ = yoneda.map π ≫ g := by
            show _ = yoneda.map (Limits.pullback.fst (hrE.fst' g) (hrD.snd aE) ≫
              hrE.snd g) ≫ g
            simp only [yoneda.map_comp, Category.assoc, hwP]
    let lam : S ⟶ hrD.pullback g := hrD.lift' ℓ π compat
    have : Surjective π := by
      have : Surjective (hrE.snd g) := haE.surjective_snd g
      show Surjective (Limits.pullback.fst (hrE.fst' g) (hrD.snd aE) ≫ hrE.snd g)
      infer_instance
    refine ⟨fun t ↦ ?_⟩
    obtain ⟨s, hs⟩ := Surjective.surj (f := π) t
    refine ⟨lam s, ?_⟩
    calc hrD.snd g (lam s) = (lam ≫ hrD.snd g) s := rfl
      _ = π s := by rw [hrD.lift'_snd ℓ π compat]
      _ = t := hs
  refine ⟨⟨Dopen.toScheme, aD, ⟨het, MorphismProperty.relative_of_snd hrD hs⟩⟩, ?_⟩
  exact lt_of_le_of_lt hsizeD hκ0B

end HodgeAtoms.Stack
