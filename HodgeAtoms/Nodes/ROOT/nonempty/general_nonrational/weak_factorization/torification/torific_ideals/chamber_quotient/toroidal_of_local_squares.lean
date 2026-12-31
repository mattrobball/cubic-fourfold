module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.toroidal_of_toric_squares

/-!
# A morphism that is locally a base change of proper toric morphisms is toroidal

The toroidal structure of the target is given as the image of an open subset of a scheme mapping
onto it.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A cartesian square over the source of an open immersion `j` gives a cartesian square over the
open image of `j`. -/
private theorem exists_square_on_opensRange {P P' Q QV Y₁ Y₂ : Scheme.{0}} {r : P ⟶ Q} {a : P' ⟶ QV}
    {k : P' ⟶ P} {j : QV ⟶ Q} [IsOpenImmersion j] (hk : IsPullback k a r j) {θ : P' ⟶ Y₁}
    {κ : QV ⟶ Y₂} {τ : Y₁ ⟶ Y₂} (h : IsPullback θ a τ κ) :
    ∃ θ' : (r ⁻¹ᵁ j.opensRange).toScheme ⟶ Y₁,
      IsPullback θ' (r ∣_ j.opensRange) τ (j.isoOpensRange.inv ≫ κ) := by
  have h1 : IsPullback (r ⁻¹ᵁ j.opensRange).ι (r ∣_ j.opensRange) r (j.isoOpensRange.inv ≫ j) :=
    (Scheme.Hom.isoOpensRange_inv_comp j).symm ▸ (isPullback_morphismRestrict r j.opensRange).flip
  let f := hk.lift (r ⁻¹ᵁ j.opensRange).ι ((r ∣_ j.opensRange) ≫ j.isoOpensRange.inv) (by
    rw [Category.assoc]
    exact h1.w)
  have h2 : IsPullback f (r ∣_ j.opensRange) a j.isoOpensRange.inv :=
    IsPullback.of_right (h₁₁ := f) (h₁₂ := k)
      (by rw [show f ≫ k = _ from hk.lift_fst _ _ _]; exact h1) (hk.lift_snd _ _ _) hk
  exact ⟨f ≫ θ, h2.paste_horiz h⟩

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let `r : P ⟶ Q` be a morphism of varieties over `ℂ`, let `q : X ⟶ Q` be surjective, and let `T`
be a nonempty open subset of `X`. Suppose every closed point of `Q` has an open neighbourhood `QV`
over which `r` is the base change along an étale morphism `κ` of a proper toric morphism that is an
isomorphism over the torus `O`, such that a point `x` of `X` over `QV` lies in `T` exactly when its
image in the toric variety lies in `O`. Then `T` is the preimage of its image in `Q`, this image is
open, and `r` is a toroidal morphism for this image and its preimage in `P`. -/
theorem isToroidalMorphism_of_local_squares {P Q : Over 𝐒} [IsIntegral P.left] [IsSeparated P.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (r : P ⟶ Q) {X : Scheme.{0}} (q : X ⟶ Q.left)
    [Surjective q] (T : X.Opens) (hT : (T : Set X).Nonempty)
    (H : ∀ y : Q.left, IsClosed ({y} : Set Q.left) →
      ∃ (P' QV : Over 𝐒) (a : P' ⟶ QV) (k : P' ⟶ P) (j : QV ⟶ Q) (_ : IsOpenImmersion j.left)
        (_ : y ∈ Set.range j.left) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
        (O : Y₂.X.left.Opens) (θ : P'.left ⟶ Y₁.X.left) (κ : QV.left ⟶ Y₂.X.left),
        IsPullback k.left a.left r.left j.left ∧
        @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
        (O : Set Y₂.X.left) = Set.range Y₂.embedding.left ∧ IsIso (τ.left ∣_ O) ∧
        (∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O) ∧
        IsProper τ.left ∧ IsPullback θ a.left τ.left κ ∧ Etale κ ∧ κ ≫ Y₂.X.hom = QV.hom ∧
        ∀ (x : X) (z : QV.left), j.left z = q x → (κ z ∈ O ↔ x ∈ T)) :
    (∀ x, q x ∈ q '' (T : Set X) ↔ x ∈ T) ∧
      ∃ hQ : IsOpen (q '' (T : Set X)),
        IsToroidalMorphism (r.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r := by
  -- every point lies in the open image of a chart
  have hcov : ∀ y : Q.left,
      ∃ (P' QV : Over 𝐒) (a : P' ⟶ QV) (k : P' ⟶ P) (j : QV ⟶ Q) (_ : IsOpenImmersion j.left)
        (_ : y ∈ Set.range j.left) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
        (O : Y₂.X.left.Opens) (θ : P'.left ⟶ Y₁.X.left) (κ : QV.left ⟶ Y₂.X.left),
        IsPullback k.left a.left r.left j.left ∧ IsProper τ.left ∧
        IsPullback θ a.left τ.left κ ∧
        ∀ (x : X) (z : QV.left), j.left z = q x → (κ z ∈ O ↔ x ∈ T) := by
    intro y
    have : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace Q.hom
    obtain ⟨c, hc, hc'⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := {y}))
      (Set.singleton_nonempty y).closure
    obtain ⟨P', QV, a, k, j, oj, hj, Y₁, Y₂, τ, O, θ, κ, h1, -, -, -, -, h2, h3, -, -, h4⟩ :=
      H c hc'
    exact ⟨P', QV, a, k, j, oj,
      (specializes_iff_mem_closure.2 hc).mem_open j.left.isOpenEmbedding.isOpen_range hj,
      Y₁, Y₂, τ, O, θ, κ, h1, h2, h3, h4⟩
  have hsurj : Function.Surjective q := q.surjective
  have hsat : ∀ x, q x ∈ q '' (T : Set X) ↔ x ∈ T := by
    refine fun x => ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨x', hx', hxx⟩
    obtain ⟨_, QV, _, _, j, _, ⟨z, hz⟩, _, _, _, O, _, κ, -, -, -, h⟩ := hcov (q x)
    exact (h x z hz).1 ((h x' z (hz.trans hxx.symm)).2 hx')
  have hopen : IsOpen (q '' (T : Set X)) := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, QV, _, _, j, _, ⟨z, hz⟩, _, _, _, O, _, κ, -, -, -, h⟩ := hcov (q x)
    refine ⟨j.left '' (κ ⁻¹ᵁ O : QV.left.Opens), ?_,
      j.left.isOpenEmbedding.isOpenMap _ (κ ⁻¹ᵁ O).isOpen, z, (h x z hz).2 hx, hz⟩
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨x', hx'⟩ := hsurj (j.left z')
    exact ⟨x', (h x' z' hx'.symm).1 hz', hx'⟩
  have hprop : IsProper r.left := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper) fun y => ?_
    obtain ⟨_, QV, a, k, j, _, hy, _, _, τ, O, θ, κ, h1, h2, h3, -⟩ := hcov y
    obtain ⟨θ', h4⟩ := exists_square_on_opensRange h1 h3
    exact ⟨j.left.opensRange, hy, MorphismProperty.of_isPullback (P := @IsProper) h4 h2⟩
  refine ⟨hsat, hopen, isToroidalMorphism_of_toric_squares _ _ r (hT.image q) (fun _ => Iff.rfl)
    fun y hy => ?_⟩
  obtain ⟨P', QV, a, k, j, _, hj, Y₁, Y₂, τ, O, θ, κ, h1, hτ, hO, hiso, hpre, -, h3, hκ, hκS, h4⟩ :=
    H y hy
  obtain ⟨θ', h5⟩ := exists_square_on_opensRange h1 h3
  refine ⟨j.left.opensRange, hj, Y₁, Y₂, τ, O, θ', j.left.isoOpensRange.inv ≫ κ, hτ, hO, hiso, hpre,
    h5, inferInstance, ?_, fun x => ?_⟩
  · rw [Category.assoc, hκS, ← Over.w j, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  · obtain ⟨x', hx'⟩ := hsurj x.1
    have h6 : j.left (j.left.isoOpensRange.inv x) = q x' := by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.isoOpensRange_inv_comp, hx']
      rfl
    rw [Scheme.Hom.comp_apply, h4 x' _ h6, ← hsat x', hx']
    rfl

end HodgeAtoms
