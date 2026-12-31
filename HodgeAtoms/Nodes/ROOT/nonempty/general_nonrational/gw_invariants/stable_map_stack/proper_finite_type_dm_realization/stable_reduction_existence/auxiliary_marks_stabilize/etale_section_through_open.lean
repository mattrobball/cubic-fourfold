module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.ZariskiRiemann.StalkTransitionSepClosedExtension

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms.Stack

universe u

/-- The trace on a fibre of an open subset of a geometric fibre: the image in `X` of an open
subset of the geometric fibre is cut out on the fibre by an open subset of `X`. -/
theorem exists_opens_image_geometricFiber {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) (O : Set ↥(pullback f s)) (hO : IsOpen O) :
    ∃ U : X.Opens, (∀ x ∈ O, pullback.fst f s x ∈ U) ∧
      ∀ x ∈ U, f x = s (IsLocalRing.closedPoint Ω) → ∃ o ∈ O, pullback.fst f s o = x := by
  let y := s (IsLocalRing.closedPoint Ω)
  let a : Spec (.of Ω) ⟶ Spec (S.residueField y) :=
    Spec.map (S.descResidueField (Scheme.stalkClosedPointTo s))
  have ha : a ≫ S.fromSpecResidueField y = s := by
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω S s
  let p : pullback f s ⟶ f.fiber y :=
    pullback.lift (pullback.fst f s) (pullback.snd f s ≫ a) (by
      rw [Category.assoc, ha, pullback.condition])
  have hp1 : p ≫ f.fiberι y = pullback.fst f s := pullback.lift_fst _ _ _
  have hp : IsPullback p (pullback.snd f s) (f.fiberToSpecResidueField y) a := by
    refine IsPullback.of_right (h₁₂ := f.fiberι y) (v₁₃ := f) (h₂₂ := S.fromSpecResidueField y)
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [hp1, ha]
    exact IsPullback.of_hasPullback _ _
  have hau : UniversallyOpen a := Stacks.AlgebraicGeometry.universallyOpen_of_field _ a
  have hpu : UniversallyOpen p := MorphismProperty.of_isPullback hp.flip hau
  have hopen : IsOpen (p '' O) := p.isOpenMap O hO
  obtain ⟨U, hU, hUO⟩ := (f.fiberι y).isEmbedding.isOpen_iff.mp hopen
  refine ⟨⟨U, hU⟩, fun x hx => ?_, fun x hx hxy => ?_⟩
  · have : p x ∈ (f.fiberι y) ⁻¹' U := hUO ▸ ⟨x, hx, rfl⟩
    rw [← hp1]
    exact this
  · obtain ⟨z, rfl⟩ : x ∈ Set.range (f.fiberι y) := by
      rw [Scheme.Hom.range_fiberι]
      exact hxy
    have : z ∈ p '' O := hUO ▸ hx
    obtain ⟨o, ho, rfl⟩ := this
    refine ⟨o, ho, ?_⟩
    rw [← hp1]
    rfl

/-- **An étale-local section through a prescribed open subset of a geometric fibre.** Let `f` be
locally of finite presentation, `s` a point of the base with values in a separably closed field
and `O` a nonempty open subset of the fibre at `s` lying in the smooth locus of `f`. After an
étale neighbourhood of `s` there is a section of `f` whose value at `s` lies in `O`. -/
theorem exists_etale_section_mem_open_geometricFiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (O : Set ↥(pullback f s)) (hO : IsOpen O) (hne : O.Nonempty)
    (hsm : ∀ x ∈ O, pullback.fst f s x ∈ f.smoothLocus) :
    ∃ (W : Scheme.{u}) (e : W ⟶ S) (_ : Etale e) (w : Spec (.of Ω) ⟶ W) (σ : W ⟶ X)
      (p : Spec (.of Ω) ⟶ pullback f s), w ≫ e = s ∧ σ ≫ f = e ∧
        p ≫ pullback.fst f s = w ≫ σ ∧ p ≫ pullback.snd f s = 𝟙 _ ∧
          p (IsLocalRing.closedPoint Ω) ∈ O := by
  obtain ⟨U, hU, hUO⟩ := exists_opens_image_geometricFiber f s O hO
  let V : X.Opens := U ⊓ f.smoothLocus
  have hV : Smooth (V.ι ≫ f) :=
    (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus f V).2 inf_le_right
  obtain ⟨x, hx⟩ := hne
  have hxs : f (pullback.fst f s x) = s (IsLocalRing.closedPoint Ω) := by
    have h : f (pullback.fst f s x) = s (pullback.snd f s x) := by
      simp only [← Scheme.Hom.comp_apply, pullback.condition]
    rw [h]
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨W, g, hg⟩ := Stacks.AlgebraicGeometry.exists_etaleNeighborhood_lift_of_smooth (V.ι ≫ f)
    (s (IsLocalRing.closedPoint Ω)) ⟨⟨_, hU x hx, hsm x hx⟩, hxs⟩
  let σ : W.scheme ⟶ X := g ≫ V.ι
  have hσ : σ ≫ f = W.toBase := by rw [Category.assoc, hg]
  have het : Etale W.toBase := W.etale_toBase
  have hσU : σ W.point ∈ U := (g W.point).2.1
  have hσs : f (σ W.point) = s (IsLocalRing.closedPoint Ω) := by
    rw [← Scheme.Hom.comp_apply, hσ, W.map_point]
  obtain ⟨o, hoO, ho⟩ := hUO _ hσU hσs
  let τ : pullback W.toBase s ⟶ pullback f s :=
    pullback.lift (pullback.fst _ _ ≫ σ) (pullback.snd _ _) (by
      rw [Category.assoc, hσ, pullback.condition])
  have hτ : IsPullback τ (pullback.fst W.toBase s) (pullback.fst f s) σ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f s) (v₁₃ := s) (h₂₂ := f) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f s).flip
    rw [pullback.lift_snd, hσ]
    exact (IsPullback.of_hasPullback W.toBase s).flip
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hτ o W.point ho
  obtain ⟨l, hl, hlz⟩ := Stacks.AlgebraicGeometry.etale_field_map_factors_of_isSepClosed Ω
    (pullback.snd W.toBase s) inferInstance
    ((pullback W.toBase s).residueField z) ((pullback W.toBase s).fromSpecResidueField z)
  refine ⟨W.scheme, W.toBase, het, l ≫ pullback.fst _ _, σ, l ≫ τ, ?_, hσ, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hl]
  · simp [τ]
  · simp [τ, hl]
  · have : l (IsLocalRing.closedPoint Ω) = z := by
      have h1 := (pullback W.toBase s).fromSpecResidueField_apply z (IsLocalRing.closedPoint _)
      have h2 := congr($hlz (IsLocalRing.closedPoint _))
      exact (congrArg l (Subsingleton.elim _ _)).trans
        ((Scheme.Hom.comp_apply _ _ _).symm.trans (h2.symm.trans h1))
    exact Set.mem_of_eq_of_mem
      ((Scheme.Hom.comp_apply _ _ _).trans ((congrArg τ this).trans hz)) hoO

end HodgeAtoms.Stack
