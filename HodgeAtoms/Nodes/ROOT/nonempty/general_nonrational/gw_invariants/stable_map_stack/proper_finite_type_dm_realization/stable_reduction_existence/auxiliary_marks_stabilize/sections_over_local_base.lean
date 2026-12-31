module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms.Stack

universe u

/-- Two sections of a separated morphism that send a field-valued point of the base to the same
point of the source agree on that field-valued point. -/
theorem comp_eq_comp_of_section_apply_eq {X S : Scheme.{u}} {f : X ⟶ S} [IsSeparated f]
    (a b : S ⟶ X) (ha : a ≫ f = 𝟙 S) (hb : b ≫ f = 𝟙 S) {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S)
    (h : a (s (IsLocalRing.closedPoint Ω)) = b (s (IsLocalRing.closedPoint Ω))) :
    s ≫ a = s ≫ b := by
  have : IsClosedImmersion a := a.isClosedImmersion_of_comp_eq_id ha
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := s ≫ b)
    (s (IsLocalRing.closedPoint Ω)) (IsLocalRing.closedPoint Ω)
    (h.trans (Scheme.Hom.comp_apply _ _ _).symm)
  have : Surjective (pullback.snd a (s ≫ b)) := ⟨fun y => ⟨z, Subsingleton.elim _ _⟩⟩
  have : IsIso (pullback.snd a (s ≫ b)) := isIso_of_isClosedImmersion_of_surjective _
  have h1 : (inv (pullback.snd a (s ≫ b)) ≫ pullback.fst a (s ≫ b)) ≫ a = s ≫ b := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  have h2 : inv (pullback.snd a (s ≫ b)) ≫ pullback.fst a (s ≫ b) = s := by
    have h3 := congrArg (· ≫ f) h1
    simpa only [Category.assoc, ha, hb, Category.comp_id] using h3
  rw [← h1, h2]

/-- Two sections of a separated morphism over the spectrum of a local ring with different values
at the closed point have disjoint images. -/
theorem disjoint_range_of_apply_closedPoint_ne {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)} [IsSeparated f] (a b : Spec (.of A) ⟶ X)
    (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _)
    (h : a (IsLocalRing.closedPoint A) ≠ b (IsLocalRing.closedPoint A)) :
    Disjoint (Set.range a) (Set.range b) := by
  have : IsClosedImmersion b := b.isClosedImmersion_of_comp_eq_id hb
  have hfa : ∀ x, f (a x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, ha]; rfl
  have hfb : ∀ x, f (b x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, hb]; rfl
  have hZ : IsClosed (a ⁻¹' Set.range b) :=
    b.isClosedEmbedding.isClosed_range.preimage a.continuous
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ hy
  obtain ⟨c, hc⟩ := (IsLocalRing.specializes_closedPoint y).mem_closed hZ hy
  have h1 : c = IsLocalRing.closedPoint A := (hfb c).symm.trans ((congrArg f hc).trans (hfa _))
  exact h (hc.symm.trans (congrArg b h1))

/-- A morphism from the spectrum of a local ring that sends the closed point into an open set
has its image in that open set. -/
theorem range_subset_of_apply_closedPoint_mem {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (a : Spec (.of A) ⟶ X) (U : X.Opens)
    (h : a (IsLocalRing.closedPoint A) ∈ U) : Set.range a ⊆ U := by
  rintro _ ⟨y, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint y).map a.continuous).mem_open U.isOpen h

end HodgeAtoms.Stack
