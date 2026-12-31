module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- If `L ⊣ R` with `L` right exact, `S` a short exact short complex and `S.map R`
short exact, and the counit of the adjunction is invertible at the two ends of `S`,
then it is invertible at the middle term. -/
theorem isIso_counit_of_shortExact
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [R.Additive] [L.Additive]
    [PreservesFiniteColimits L] {S : ShortComplex C} (hS : S.ShortExact)
    (hR : (S.map R).ShortExact)
    (h₁ : IsIso (adj.counit.app S.X₁)) (h₃ : IsIso (adj.counit.app S.X₃)) :
    IsIso (adj.counit.app S.X₂) := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  let φ : (S.map R).map L ⟶ S :=
    { τ₁ := adj.counit.app S.X₁
      τ₂ := adj.counit.app S.X₂
      τ₃ := adj.counit.app S.X₃
      comm₁₂ := (adj.counit.naturality S.f).symm
      comm₂₃ := (adj.counit.naturality S.g).symm }
  have hExact : ((S.map R).map L).Exact := by
    have : Epi (S.map R).g := hR.epi_g
    have hPres : PreservesColimit (parallelPair (S.map R).f 0) L := inferInstance
    exact hR.exact.map_of_epi_of_preservesCokernel L hR.epi_g hPres
  have hMono : Mono ((S.map R).map L).f := by
    have : Mono S.f := hS.mono_f
    have : IsIso (adj.counit.app S.X₁) := h₁
    have hnat : (R ⋙ L).map S.f ≫ adj.counit.app S.X₂ =
        adj.counit.app S.X₁ ≫ S.f := adj.counit.naturality S.f
    have hcomp : Mono ((R ⋙ L).map S.f ≫ adj.counit.app S.X₂) := by
      rw [hnat]
      infer_instance
    have hmono : Mono ((R ⋙ L).map S.f) :=
      mono_of_mono ((R ⋙ L).map S.f) (adj.counit.app S.X₂)
    simpa only [ShortComplex.map_f, Functor.comp_map] using hmono
  have hEpi : Epi ((S.map R).map L).g := by
    have : Epi (S.map R).g := hR.epi_g
    have hepi : Epi (L.map (S.map R).g) := inferInstance
    simpa only [ShortComplex.map_g] using hepi
  have hS₁ : ((S.map R).map L).ShortExact :=
    { exact := hExact
      mono_f := hMono
      epi_g := hEpi }
  have : IsIso φ.τ₁ := h₁
  have : IsIso φ.τ₃ := h₃
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hS₁ hS

end HodgeAtoms.Stack
