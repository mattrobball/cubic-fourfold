module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
namespace HodgeAtoms

/-- For a proper family, an open covering all but finitely many points
of a fibre retains this property over a neighbourhood of that fibre. -/
theorem bigJFixed_finite_complement {X S : Scheme.{0}} (π : X ⟶ S) [IsProper π]
    {U : Set X} (ho : IsOpen U) (s : S) (hs : (π ⁻¹' {s} \ U).Finite) :
    ∃ V : S.Opens, s ∈ V ∧ ∀ y ∈ V, (π ⁻¹' {y} \ U).Finite := by
  let Z : TopologicalSpace.Closeds X := ⟨Uᶜ,ho.isClosed_compl⟩
  let i := (vanishingIdeal Z).subschemeι
  have hi : Set.range i = Uᶜ := by
    unfold i
    rw [range_subschemeι,support_vanishingIdeal]
    rfl
  let f := i ≫ π
  have fin : (f ⁻¹' {s}).Finite := by
    apply Set.Finite.of_finite_image (f := i) _ i.isClosedEmbedding.injective.injOn
    apply hs.subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx,show i x ∈ Uᶜ from hi ▸ Set.mem_range_self x⟩
  obtain ⟨V,hV,hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f s fin
  refine ⟨V,hV,?_⟩
  intro y hy
  have small := (f ∣_ V).finite_preimage_singleton ⟨y,hy⟩
  apply (small.image ((f ⁻¹ᵁ V).ι ≫ i)).subset
  rintro x ⟨(hx : π x = y),hu⟩
  obtain ⟨z,rfl⟩ := show x ∈ Set.range i from hi.symm ▸ hu
  have hz : f z = y := hx
  let t : (f ⁻¹ᵁ V).toScheme := ⟨z,show f z ∈ V from hz.symm ▸ hy⟩
  refine ⟨t,?_,rfl⟩
  apply V.ι.isOpenEmbedding.injective
  change V.ι ((f ∣_ V) t) = y
  rw [← Scheme.Hom.comp_apply,morphismRestrict_ι]
  exact hz

end HodgeAtoms
