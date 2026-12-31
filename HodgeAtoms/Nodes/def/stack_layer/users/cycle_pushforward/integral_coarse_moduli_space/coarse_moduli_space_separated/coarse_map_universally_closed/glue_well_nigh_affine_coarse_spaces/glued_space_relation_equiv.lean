module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.AlgebraicGeometry.Cover.Open

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A morphism `r : T ⟶ ∐ M` restricts, on the members of an open cover of `T`, to a morphism
through a single component. This is the Sigma analogue of TauCeti's
`AlgebraicGeometry.Scheme.Hom.exists_openCover_coprod`, proved the same way, by pulling back
`AlgebraicGeometry.sigmaOpenCover`. -/
private theorem gluedSpace_exists_openCover_sigma {ι : Type u} {T : Scheme.{u}}
    {M : ι → Scheme.{u}} (r : T ⟶ ∐ M) :
    ∃ 𝒰 : T.OpenCover.{u}, ∀ i, ∃ (p : ι) (a : 𝒰.X i ⟶ M p),
      𝒰.f i ≫ r = a ≫ Sigma.ι M p :=
  ⟨(sigmaOpenCover M).pullback₁ r, fun i ↦
    ⟨i, pullback.snd _ _, by
      have h := pullback.condition (f := r) (g := (sigmaOpenCover M).f i)
      have h2 : (sigmaOpenCover M).f i = Sigma.ι M i := sigmaOpenCover_f M i
      rw [h2] at h
      exact h⟩⟩

/-- Distinct components of a coproduct of schemes are disjoint: a morphism factoring through
two distinct coprojections has empty source. -/
private theorem gluedSpace_isEmpty_of_sigmaι_comp_eq_of_ne {ι : Type u} {T : Scheme.{u}}
    {U : ι → Scheme.{u}} {i j : ι} (hij : i ≠ j) {a : T ⟶ U i} {b : T ⟶ U j}
    (h : a ≫ Sigma.ι U i = b ≫ Sigma.ι U j) : IsEmpty T := by
  refine ⟨fun x ↦ ?_⟩
  have hd := disjoint_opensRange_sigmaι U i j hij
  have h1 : (a ≫ Sigma.ι U i) x ∈ (Sigma.ι U i).opensRange :=
    Scheme.Hom.mem_opensRange.2 ⟨a x, by simp⟩
  have h2 : (a ≫ Sigma.ι U i) x ∈ (Sigma.ι U j).opensRange := by
    rw [h]; exact Scheme.Hom.mem_opensRange.2 ⟨b x, by simp⟩
  have hmem : (a ≫ Sigma.ι U i) x ∈
      (Sigma.ι U i).opensRange ⊓ (Sigma.ι U j).opensRange := ⟨h1, h2⟩
  have hle : (Sigma.ι U i).opensRange ⊓ (Sigma.ι U j).opensRange ≤ ⊥ :=
    disjoint_iff_inf_le.1 hd
  simpa using hle hmem

/-- The equivalence-relation part of the gluing theorem: the charts of the relation, with their
sections, flips and compositions, form an étale equivalence relation on the disjoint union of
the local coarse schemes. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_equiv"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_equiv {I : Type u}
    (U : I → Scheme.{u})
    (M : I → I → Scheme.{u})
    (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (e : ∀ i, U i ⟶ M i i) (σ : ∀ i j, M i j ⟶ M j i)
    (c : ∀ i j k, pullback (mj i j) (mi j k) ⟶ M i k)
    (he : ∀ i, e i ≫ mi i i = 𝟙 (U i) ∧ e i ≫ mj i i = 𝟙 (U i))
    (hσ : ∀ i j, σ i j ≫ mi j i = mj i j ∧ σ i j ≫ mj j i = mi i j)
    (hc : ∀ i j k, c i j k ≫ mi i k = pullback.fst (mj i j) (mi j k) ≫ mi i j ∧
      c i j k ≫ mj i k = pullback.snd (mj i j) (mi j k) ≫ mj j k) :
    EtaleEquivRel (Sigma.desc fun p : I × I => mj p.1 p.2 ≫ Sigma.ι U p.2)
      (Sigma.desc fun p : I × I => mi p.1 p.2 ≫ Sigma.ι U p.1) := by
  haveI : AlgebraicGeometry.IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have heT : Etale (Sigma.desc fun p : I × I => mi p.1 p.2 ≫ Sigma.ι U p.1) :=
    AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun p ↦ by
      haveI := (het p.1 p.2).1
      infer_instance
  have heS : Etale (Sigma.desc fun p : I × I => mj p.1 p.2 ≫ Sigma.ι U p.2) :=
    AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun p ↦ by
      haveI := (het p.1 p.2).2.1
      infer_instance
  have hjm : JointlyMono₂ (Sigma.desc fun p : I × I => mi p.1 p.2 ≫ Sigma.ι U p.1)
      (Sigma.desc fun p : I × I => mj p.1 p.2 ≫ Sigma.ι U p.2) := by
    refine ⟨fun T f g ht hs ↦ ?_⟩
    obtain ⟨𝒰, h𝒰⟩ := gluedSpace_exists_openCover_sigma f
    refine 𝒰.hom_ext _ _ fun i ↦ ?_
    obtain ⟨p, a, ha⟩ := h𝒰 i
    obtain ⟨𝒱, h𝒱⟩ := gluedSpace_exists_openCover_sigma (𝒰.f i ≫ g)
    refine 𝒱.hom_ext _ _ fun j ↦ ?_
    obtain ⟨q, b, hb⟩ := h𝒱 j
    have ht' := congr(𝒱.f j ≫ 𝒰.f i ≫ $ht)
    have hs' := congr(𝒱.f j ≫ 𝒰.f i ≫ $hs)
    simp only [reassoc_of% ha, reassoc_of% hb, Sigma.ι_comp_desc] at ht' hs'
    by_cases hα : p.1 = q.1
    · by_cases hβ : p.2 = q.2
      · have hpq : p = q := Prod.ext hα hβ
        subst hpq
        have hmi : (𝒱.f j ≫ a) ≫ mi p.1 p.2 = b ≫ mi p.1 p.2 :=
          (cancel_mono (Sigma.ι U p.1)).1 (by simpa [Category.assoc] using ht')
        have hmj : (𝒱.f j ≫ a) ≫ mj p.1 p.2 = b ≫ mj p.1 p.2 :=
          (cancel_mono (Sigma.ι U p.2)).1 (by simpa [Category.assoc] using hs')
        have hab : 𝒱.f j ≫ a = b :=
          (het p.1 p.2).2.2.right_cancellation (𝒱.f j ≫ a) b hmi hmj
        have e1 := congr(𝒱.f j ≫ $ha)
        rw [e1, hb, ← Category.assoc, hab]
      · have := gluedSpace_isEmpty_of_sigmaι_comp_eq_of_ne hβ
          (a := (𝒱.f j ≫ a) ≫ mj p.1 p.2) (b := b ≫ mj q.1 q.2)
          (by simpa [Category.assoc] using hs')
        exact isInitialOfIsEmpty.hom_ext _ _
    · have := gluedSpace_isEmpty_of_sigmaι_comp_eq_of_ne hα
        (a := (𝒱.f j ≫ a) ≫ mi p.1 p.2) (b := b ≫ mi q.1 q.2)
        (by simpa [Category.assoc] using ht')
      exact isInitialOfIsEmpty.hom_ext _ _
  haveI := hjm
  refine ⟨(TauCeti.CategoryTheory.isEquivalenceRelation_iff).2 ⟨hjm, fun T ↦ ?_⟩, heS, heT⟩
  refine ⟨fun a ↦ ?_, fun hr ↦ ?_, fun hr₁ hr₂ ↦ ?_⟩
  · obtain ⟨𝒰, h𝒰⟩ := gluedSpace_exists_openCover_sigma a
    refine TauCeti.CategoryTheory.Rel.ofPairHom_iff.2 ?_
    refine 𝒰.exists_lift_of_jointlyMono₂ fun i ↦ ?_
    obtain ⟨q, a', ha⟩ := h𝒰 i
    refine ⟨a' ≫ e q ≫ Sigma.ι (fun p : I × I => M p.1 p.2) (q, q), ?_, ?_⟩
    · simp only [Category.assoc, Sigma.ι_comp_desc, reassoc_of% (he q).1]
      exact ha.symm
    · simp only [Category.assoc, Sigma.ι_comp_desc, reassoc_of% (he q).2]
      exact ha.symm
  · obtain ⟨r, h₁, h₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 hr
    obtain ⟨𝒰, h𝒰⟩ := gluedSpace_exists_openCover_sigma r
    refine TauCeti.CategoryTheory.Rel.ofPairHom_iff.2 ?_
    refine 𝒰.exists_lift_of_jointlyMono₂ fun i ↦ ?_
    obtain ⟨p, x, hx⟩ := h𝒰 i
    obtain ⟨α, β⟩ := p
    refine ⟨x ≫ σ α β ≫ Sigma.ι (fun p : I × I => M p.1 p.2) (β, α), ?_, ?_⟩
    · simp only [Category.assoc, Sigma.ι_comp_desc, reassoc_of% (hσ α β).1]
      rw [← h₂]
      simp only [reassoc_of% hx, Sigma.ι_comp_desc]
    · simp only [Category.assoc, Sigma.ι_comp_desc, reassoc_of% (hσ α β).2]
      rw [← h₁]
      simp only [reassoc_of% hx, Sigma.ι_comp_desc]
  · obtain ⟨r₁, h₁, h₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 hr₁
    obtain ⟨r₂, h₁', h₂'⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 hr₂
    obtain ⟨𝒰, h𝒰⟩ := gluedSpace_exists_openCover_sigma r₁
    refine TauCeti.CategoryTheory.Rel.ofPairHom_iff.2 ?_
    refine 𝒰.exists_lift_of_jointlyMono₂ fun i ↦ ?_
    obtain ⟨p, x, hx⟩ := h𝒰 i
    obtain ⟨α, β⟩ := p
    obtain ⟨𝒱, h𝒱⟩ := gluedSpace_exists_openCover_sigma (𝒰.f i ≫ r₂)
    refine 𝒱.exists_lift_of_jointlyMono₂ fun j ↦ ?_
    obtain ⟨q, y, hy⟩ := h𝒱 j
    obtain ⟨β', γ⟩ := q
    have hb : 𝒱.f j ≫ x ≫ mj α β ≫ Sigma.ι U β = y ≫ mi β' γ ≫ Sigma.ι U β' := by
      have hbb := congr(𝒱.f j ≫ 𝒰.f i ≫ $(h₂.trans h₁'.symm))
      simpa only [reassoc_of% hx, reassoc_of% hy, Sigma.ι_comp_desc, Category.assoc] using hbb
    by_cases hβ : β = β'
    · subst hβ
      have hxy : (𝒱.f j ≫ x) ≫ mj α β = y ≫ mi β γ :=
        (cancel_mono (Sigma.ι U β)).1 (by simpa [Category.assoc] using hb)
      refine ⟨pullback.lift (𝒱.f j ≫ x) y hxy ≫ c α β γ
        ≫ Sigma.ι (fun p : I × I => M p.1 p.2) (α, γ), ?_, ?_⟩
      · simp only [Category.assoc, Sigma.ι_comp_desc, reassoc_of% (hc α β γ).1,
          reassoc_of% (pullback.lift_fst (𝒱.f j ≫ x) y hxy)]
        rw [← h₁]
        simp only [reassoc_of% hx, Sigma.ι_comp_desc]
      · simp only [Category.assoc, Sigma.ι_comp_desc, reassoc_of% (hc α β γ).2,
          reassoc_of% (pullback.lift_snd (𝒱.f j ≫ x) y hxy)]
        rw [← h₂']
        simp only [reassoc_of% hy, Sigma.ι_comp_desc]
    · have := gluedSpace_isEmpty_of_sigmaι_comp_eq_of_ne hβ
        (a := (𝒱.f j ≫ x) ≫ mj α β) (b := y ≫ mi β' γ) (by simpa [Category.assoc] using hb)
      exact ⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _,
        isInitialOfIsEmpty.hom_ext _ _⟩

end HodgeAtoms.Stack
