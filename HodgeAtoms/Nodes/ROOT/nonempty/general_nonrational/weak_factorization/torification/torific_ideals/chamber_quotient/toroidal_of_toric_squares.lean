module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_squares
import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre

/-!
# Toroidal morphisms from cartesian squares over toric morphisms
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A morphism which over an open `V` is the base change of a morphism that is an isomorphism over
an open `O` is an isomorphism over the preimage of `O` in `V`. -/
private theorem isIso_restrict_image {X Y A Z : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens) {b : A ⟶ Z}
    {θ : (f ⁻¹ᵁ V).toScheme ⟶ A} {κ : V.toScheme ⟶ Z} (h : IsPullback θ (f ∣_ V) b κ) (O : Z.Opens)
    [IsIso (b ∣_ O)] : IsIso (f ∣_ V.ι ''ᵁ κ ⁻¹ᵁ O) := by
  have h1 : IsIso ((f ∣_ V) ∣_ κ ⁻¹ᵁ O) := Stacks.isIso_morphismRestrict_of_isPullback h O
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f V (κ ⁻¹ᵁ O))).mp h1

/-- Let `f : W₁ ⟶ W₂` be a proper morphism of varieties which is an isomorphism over a nonempty open
of `W₂`. Suppose that every closed point of `W₂` has an open neighbourhood `V` with an étale
morphism to a toric variety `Y₂` over which `f` is the base change of a toric morphism `Y₁ ⟶ Y₂`,
and that the opens `U₁` and `U₂` are over `V` the preimages of the tori. Then `f` is a toroidal
morphism for `U₁` and `U₂`. -/
theorem isToroidalMorphism_of_toric_charts {W₁ W₂ : Over 𝐒} [IsIntegral W₁.left]
    [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom] [IsIntegral W₂.left]
    [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom] (U₁ : W₁.left.Opens)
    (U₂ : W₂.left.Opens) (f : W₁ ⟶ W₂) [IsProper f.left] (R : W₂.left.Opens)
    (hR : (R : Set W₂.left).Nonempty) [IsIso (f.left ∣_ R)]
    (H : ∀ q : W₂.left, IsClosed ({q} : Set W₂.left) →
      ∃ (V : W₂.left.Opens) (_ : q ∈ V) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
        (θ : (f.left ⁻¹ᵁ V).toScheme ⟶ Y₁.X.left) (κ : V.toScheme ⟶ Y₂.X.left),
        @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧ IsPullback θ (f.left ∣_ V) τ.left κ ∧
        Etale κ ∧ κ ≫ Y₂.X.hom = V.ι ≫ W₂.hom ∧
        (∀ x, x.1 ∈ U₂ ↔ κ x ∈ Set.range Y₂.embedding.left) ∧
        ∀ y, y.1 ∈ U₁ ↔ θ y ∈ Set.range Y₁.embedding.left) :
    IsToroidalMorphism U₁ U₂ f := by
  have key : ∀ q : W₂.left, IsClosed ({q} : Set W₂.left) →
      ∃ (V : W₂.left.Opens) (c_q : ToroidalChartAtPoint W₂ U₂ q), c_q.chart.V = V ∧
        ∀ p : W₁.left, f.left p = q → ∃ (c_p : ToroidalChartAtPoint W₁ U₁ p)
          (τ : c_p.chart.X.X ⟶ c_q.chart.X.X)
          (f_restrict : c_p.chart.V.toScheme ⟶ c_q.chart.V.toScheme),
          (c_p.chart.V : Set W₁.left) = f.left.base ⁻¹' (c_q.chart.V : Set W₂.left) ∧
          c_p.chart.V.ι ≫ f.left = f_restrict ≫ c_q.chart.V.ι ∧
          @IsToricMorphism c_p.chart.X.toComplex c_q.chart.X.toComplex τ ∧
          c_p.chart.eta ≫ τ.left = f_restrict ≫ c_q.chart.eta ∧
          IsPullback c_p.chart.eta f_restrict τ.left c_q.chart.eta := by
    intro q hq
    obtain ⟨V, hqV, Y₁, Y₂, τ, θ, κ, hτ, hP, hκ, hκS, hU₂, hU₁⟩ := H q hq
    have hθS : θ ≫ Y₁.X.hom = (f.left ⁻¹ᵁ V).ι ≫ W₁.hom := by
      rw [← Over.w τ, ← Category.assoc, hP.w, Category.assoc, hκS, ← Category.assoc,
        morphismRestrict_ι, Category.assoc, Over.w f]
    have hθ : Etale θ := MorphismProperty.of_isPullback (P := @Etale) hP.flip hκ
    refine ⟨V, ⟨⟨V, hqV, Y₂, κ, hκS, hκ⟩, hU₂⟩, rfl, fun p hp => ⟨⟨⟨f.left ⁻¹ᵁ V, ?_, Y₁, θ, hθS, hθ⟩,
      hU₁⟩, τ, f.left ∣_ V, rfl, (morphismRestrict_ι f.left V).symm, hτ, hP.w, hP⟩⟩
    exact (congrArg (· ∈ V) hp).mpr hqV
  obtain ⟨e, he, hfe⟩ := exists_partialIso_of_isIso_restrict f R (R.isOpen.dense hR)
    (TopologicalSpace.Opens.isOpen _ |>.dense (by
      obtain ⟨x, hx⟩ := hR
      obtain ⟨y, hy⟩ := (f.left ∣_ R).surjective ⟨x, hx⟩
      exact ⟨y.1, y.2⟩))
  refine ⟨fun p hp => ?_, fun q hq => ?_, inferInstance, e, he, hfe, fun q hq p _ hpq => ?_⟩
  · have h1 : IsClosed ({f.left p} : Set W₂.left) := by
      have h2 := f.left.isClosedMap _ hp
      rwa [Set.image_singleton] at h2
    obtain ⟨_, _, _, h3⟩ := key _ h1
    exact ⟨(h3 p rfl).choose⟩
  · exact ⟨(key q hq).choose_spec.choose⟩
  · obtain ⟨_, c_q, _, h3⟩ := key q hq
    obtain ⟨c_p, τ', r, h4⟩ := h3 p hpq
    exact ⟨c_q, c_p, τ', r, h4⟩

/-- Let `f : W₁ ⟶ W₂` be a proper morphism of varieties and `U₂` a nonempty open of `W₂`. Suppose
that every closed point of `W₂` has an open neighbourhood `V` with an étale morphism to a toric
variety `Y₂` such that `U₂` is the preimage of the torus and `f` over `V` is the base change of a
toric morphism `Y₁ ⟶ Y₂` which is an isomorphism over the torus. Then `f` is a toroidal morphism for
the open `U₂` and its preimage. -/
theorem isToroidalMorphism_of_toric_squares {W₁ W₂ : Over 𝐒} [IsIntegral W₁.left]
    [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom] [IsIntegral W₂.left]
    [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom] (U₁ : W₁.left.Opens)
    (U₂ : W₂.left.Opens) (f : W₁ ⟶ W₂) [IsProper f.left] (hne : (U₂ : Set W₂.left).Nonempty)
    (hU : ∀ x, x ∈ U₁ ↔ f.left x ∈ U₂)
    (H : ∀ q : W₂.left, IsClosed ({q} : Set W₂.left) →
      ∃ (V : W₂.left.Opens) (_ : q ∈ V) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
        (O : Y₂.X.left.Opens) (θ : (f.left ⁻¹ᵁ V).toScheme ⟶ Y₁.X.left)
        (κ : V.toScheme ⟶ Y₂.X.left),
        @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
        (O : Set Y₂.X.left) = Set.range Y₂.embedding.left ∧ IsIso (τ.left ∣_ O) ∧
        (∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O) ∧
        IsPullback θ (f.left ∣_ V) τ.left κ ∧ Etale κ ∧ κ ≫ Y₂.X.hom = V.ι ≫ W₂.hom ∧
        ∀ x, κ x ∈ O ↔ x.1 ∈ U₂) :
    IsToroidalMorphism U₁ U₂ f := by
  obtain ⟨q₀, hq₀⟩ : ∃ q : W₂.left, IsClosed ({q} : Set W₂.left) := by
    have : CompactSpace W₂.left := QuasiCompact.compactSpace_of_compactSpace W₂.hom
    obtain ⟨x, -, hx⟩ := IsClosed.exists_closed_singleton (isClosed_univ (X := W₂.left))
      (hne.mono (Set.subset_univ _))
    exact ⟨x, hx⟩
  obtain ⟨V, hqV, Y₁, Y₂, τ, O, θ, κ, -, -, hiso, -, hP, -, -, hκU⟩ := H q₀ hq₀
  have hres : IsIso (f.left ∣_ V.ι ''ᵁ κ ⁻¹ᵁ O) := isIso_restrict_image f.left V hP O
  have hdense : ((V.ι ''ᵁ κ ⁻¹ᵁ O : W₂.left.Opens) : Set W₂.left).Nonempty := by
    obtain ⟨x, hxV, hxU⟩ := nonempty_preirreducible_inter V.2 U₂.2 ⟨q₀, hqV⟩ hne
    exact ⟨x, ⟨x, hxV⟩, (hκU ⟨x, hxV⟩).mpr hxU, rfl⟩
  refine isToroidalMorphism_of_toric_charts U₁ U₂ f _ hdense fun q hq => ?_
  obtain ⟨V, hqV, Y₁, Y₂, τ, O, θ, κ, hτ, hO, -, hτO, hP, hκ, hκS, hκU⟩ := H q hq
  have h0 : ∀ x, x.1 ∈ U₂ ↔ κ x ∈ Set.range Y₂.embedding.left := fun x =>
    (hκU x).symm.trans (iff_of_eq (congrArg (κ x ∈ ·) hO))
  refine ⟨V, hqV, Y₁, Y₂, τ, θ, κ, hτ, hP, hκ, hκS, h0, fun x => ?_⟩
  have h1 : τ.left (θ x) = κ ((f.left ∣_ V) x) := by
    rw [← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply]
  have h2 : ((f.left ∣_ V) x).1 = f.left x.1 := by
    change V.ι ((f.left ∣_ V) x) = f.left ((f.left ⁻¹ᵁ V).ι x)
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  refine (hU x.1).trans (Iff.trans ?_ (hτO (θ x)).symm)
  rw [h1, hκU, h2]

end HodgeAtoms
