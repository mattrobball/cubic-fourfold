module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import StacksFrontier.AlgebraicGeometry.Chow.UniversalPrincipalDivisor.ZeroIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The section is Cartier over the open base where it lands in the smooth locus. -/
theorem section_cartier_near_smooth {X S : Scheme.{u}} (f : X ⟶ S) [PrestableFamily f]
    (δ : S ⟶ X) (hδ : δ ≫ f = 𝟙 S) :
    let V := δ ⁻¹ᵁ f.smoothLocus
    (δ.ker.comap (pullback.fst f V.ι)).IsEffectiveCartier := by
  let V := δ ⁻¹ᵁ f.smoothLocus
  let g := pullback.snd f V.ι
  let b := pullback.fst f V.ι
  let d := pullback.lift (V.ι ≫ δ) (𝟙 (V : Scheme))
    (show (V.ι ≫ δ) ≫ f = 𝟙 _ ≫ V.ι by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  have hd : d ≫ g = 𝟙 _ := pullback.lift_snd _ _ _
  have hb : d ≫ b = V.ι ≫ δ := pullback.lift_fst _ _ _
  have sq : IsPullback d V.ι b δ := by
    have outer : IsPullback (d ≫ g) V.ι V.ι (δ ≫ f) := by
      rw [hd, hδ]
      exact IsPullback.of_id_fst
    exact outer.of_right hb (IsPullback.of_hasPullback f V.ι).flip
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have : IsClosedImmersion d := d.isClosedImmersion_of_comp_eq_id hd
  have hs : Set.range d ⊆ g.smoothLocus := by
    rintro _ ⟨x, rfl⟩
    apply f.preimage_smoothLocus_le_smoothLocus_pullback_snd V.ι
    change b (d x) ∈ f.smoothLocus
    rw [← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply]
    exact x.property
  change (δ.ker.comap b).IsEffectiveCartier
  rw [← Stacks.AlgebraicGeometry.ker_eq_comap_ker_of_isPullback sq]
  exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_comp_eq_id (f := g) d hd g.smoothLocus hs).isEffectiveCartier

end HodgeAtoms.Stack
