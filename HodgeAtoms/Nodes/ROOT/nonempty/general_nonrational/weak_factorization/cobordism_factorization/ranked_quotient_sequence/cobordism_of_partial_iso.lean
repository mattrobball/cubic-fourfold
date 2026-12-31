module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.of_geometric_quotients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

/-- A normal variety with an effective torus action is a birational cobordism for a partial
isomorphism `f` between geometric quotients of the two non-extension opens, as soon as `f` is
compatible with the quotient maps on their overlap. -/
theorem exists_birationalCobordism_of_partialIso [IsAlgClosed K] [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (effective : ∀ u : Kˣ, (translation v u).hom = 𝟙 (Over.mk v) → u = 1)
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ Spec (CommRingCat.of K)) (x₂ : X₂ ⟶ Spec (CommRingCat.of K))
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (f : X₁.PartialIso X₂) (hf : f.IsOver x₁ x₂)
    {U₁ U₂ : V.Opens}
    (hU₁ : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 false U₁)
    (hU₂ : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 true U₂)
    (hne₁ : (U₁ : Set V).Nonempty) (hne₂ : (U₂ : Set V).Nonempty)
    (stable₁ : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₁ → (u • x).val ∈ U₁)
    (stable₂ : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₂ → (u • x).val ∈ U₂)
    (p₁ : Over.mk (U₁.ι ≫ v) ⟶ Over.mk x₁) (p₂ : Over.mk (U₂.ι ≫ v) ⟶ Over.mk x₂)
    (hgeo₁ : (quotients v normal).2.2.1 U₁ stable₁ x₁ p₁)
    (hgeo₂ : (quotients v normal).2.2.1 U₂ stable₂ x₂ p₂)
    (hcomp : ∃ h : Set.range (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ p₁.left) =
          Set.range f.source.ι,
      Set.range (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ p₂.left) = Set.range f.target.ι ∧
      IsOpenImmersion.lift f.source.ι (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ p₁.left)
          (le_of_eq h) ≫ f.iso.hom ≫ f.target.ι =
        V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ p₂.left) :
    ∃ (cob : BirationalCobordism v normal x₁ x₂ f hf)
      (h₁ : cob.sourceOpen = U₁) (h₂ : cob.targetOpen = U₂),
      cob.piMinus.left ≫ cob.kappa1.hom = (V.isoOfEq h₁).hom ≫ p₁.left ∧
      cob.piPlus.left ≫ cob.kappa2.hom = (V.isoOfEq h₂).hom ≫ p₂.left := by
  have hopen₁ := geometricQuotient_stable_image_isOpen v normal U₁ stable₁ x₁ p₁ hgeo₁ U₂ stable₂
  have hopen₂ := geometricQuotient_stable_image_isOpen v normal U₂ stable₂ x₂ p₂ hgeo₂ U₁ stable₁
  let O₁ : X₁.Opens := ⟨p₁.left '' {x : U₁.toScheme | x.val ∈ U₂}, hopen₁⟩
  let O₂ : X₂.Opens := ⟨p₂.left '' {x : U₂.toScheme | x.val ∈ U₁}, hopen₂⟩
  have hf₁ : Set.range (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ p₁.left) ⊆ Set.range O₁.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE inf_le_left z,
      (congrArg (· ∈ U₂) (V.homOfLE_apply (inf_le_left : U₁ ⊓ U₂ ≤ U₁) z)).mpr z.2.2, rfl⟩
  have hf₂ : Set.range (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ p₂.left) ⊆ Set.range O₂.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE inf_le_right z,
      (congrArg (· ∈ U₁) (V.homOfLE_apply (inf_le_right : U₁ ⊓ U₂ ≤ U₂) z)).mpr z.2.1, rfl⟩
  let r₁ := IsOpenImmersion.lift O₁.ι _ hf₁
  let r₂ := IsOpenImmersion.lift O₂.ι _ hf₂
  have hr₁ : r₁ ≫ O₁.ι = V.homOfLE inf_le_left ≫ p₁.left := IsOpenImmersion.lift_fac _ _ _
  have hr₂ : r₂ ≫ O₂.ι = V.homOfLE inf_le_right ≫ p₂.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨θ, hθ⟩ := exists_overlap_iso v normal U₁ U₂ stable₁ stable₂ x₁ x₂ p₁ p₂ hgeo₁ hgeo₂
    O₁ rfl O₂ rfl r₁ hr₁ r₂ hr₂
  let overlap := (quotients v normal).2.2.2 U₁ U₂ hne₁ hne₂ stable₁ stable₂ x₁ x₂ p₁ p₂ hgeo₁ hgeo₂
    hopen₁ hopen₂ θ hθ
  have hsurj : Function.Surjective r₁ := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    let z : (U₁ ⊓ U₂).toScheme := ⟨u.val, ⟨u.property, hu⟩⟩
    have hz : O₁.ι (r₁ z) = p₁.left (V.homOfLE inf_le_left z) :=
      congrArg (fun k : (U₁ ⊓ U₂).toScheme ⟶ X₁ => k z) hr₁
    exact ⟨z, O₁.ι.isOpenEmbedding.injective
      (hz.trans (congrArg p₁.left (Subtype.ext (V.homOfLE_apply _ _))))⟩
  obtain ⟨hrange, -, hlift⟩ := hcomp
  have hO : O₁ = f.source := by
    apply TopologicalSpace.Opens.ext
    rw [← Scheme.Opens.range_ι O₁, ← Scheme.Opens.range_ι f.source, ← hrange, ← hr₁,
      Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
  have hov : overlap.1.toRationalMap = f.toRationalMap := by
    refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ?_
    refine ⟨O₁, overlap.1.dense_source, le_rfl, hO.le, ?_⟩
    change X₁.homOfLE le_rfl ≫ θ.hom.left ≫ O₂.ι = X₁.homOfLE hO.le ≫ f.iso.hom ≫ f.target.ι
    rw [Scheme.homOfLE_rfl, Category.id_comp]
    have hdom : IsDominant r₁ := ⟨hsurj.denseRange⟩
    have hsep : X₂.IsSeparated := by
      have h1 : IsSeparated (x₂ ≫ terminal.from (Spec (CommRingCat.of K))) := inferInstance
      exact ⟨by rwa [Subsingleton.elim (terminal.from X₂) (x₂ ≫ terminal.from _)]⟩
    have hO' : IsReduced (Over.mk (O₁.ι ≫ x₁)).left := inferInstanceAs (IsReduced O₁.toScheme)
    have hl : IsOpenImmersion.lift f.source.ι (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ p₁.left)
        (le_of_eq hrange) = r₁ ≫ X₁.homOfLE hO.le := by
      rw [← cancel_mono f.source.ι, IsOpenImmersion.lift_fac, Category.assoc, Scheme.homOfLE_ι,
        hr₁]
    refine ext_of_isDominant r₁ ?_
    calc r₁ ≫ θ.hom.left ≫ O₂.ι = (r₁ ≫ θ.hom.left) ≫ O₂.ι := (Category.assoc _ _ _).symm
      _ = r₂ ≫ O₂.ι := congrArg (· ≫ O₂.ι) hθ
      _ = r₁ ≫ X₁.homOfLE hO.le ≫ f.iso.hom ≫ f.target.ι := by
        rw [hr₂, ← hlift, hl, Category.assoc]
  let cob : BirationalCobordism v normal x₁ x₂ f hf :=
    { effective := effective
      sourceOpen := U₁
      targetOpen := U₂
      sourceOpen_nonempty := hne₁
      targetOpen_nonempty := hne₂
      sourceOpen_invariant := stable₁
      targetOpen_invariant := stable₂
      sourceOpen_represents_no_limit := hU₁
      targetOpen_represents_no_limit := hU₂
      Qminus := X₁
      qminus := x₁
      piMinus := p₁
      geometricMinus := hgeo₁
      Qplus := X₂
      qplus := x₂
      piPlus := p₂
      geometricPlus := hgeo₂
      overlapOpenMinus := hopen₁
      overlapOpenPlus := hopen₂
      theta := θ
      theta_compatible := hθ
      kappa1 := Iso.refl X₁
      kappa1_over := Category.id_comp _
      kappa2 := Iso.refl X₂
      kappa2_over := Category.id_comp _
      endpoint_compatibility := by
        intros
        exact (Scheme.RationalMap.comp_id _).trans
          (hov.trans (Scheme.RationalMap.id_comp _).symm) }
  refine ⟨cob, rfl, rfl, ?_, ?_⟩
  · change p₁.left ≫ 𝟙 X₁ = _
    simp
  · change p₂.left ≫ 𝟙 X₂ = _
    simp

end HodgeAtoms
