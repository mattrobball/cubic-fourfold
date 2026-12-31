module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SheafificationAdjunctIso
import Mathlib.CategoryTheory.Triangulated.Adjunction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A local comparison of étale sections suffices to identify the restriction. -/
@[blueprint "native_test_module_restrict_to_etale"]
theorem stackFiniteLocallyFree_toEtale_of_localIso
    {Y : StackInGroupoids.{u}} (E : StackFiniteLocallyFreeModule Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :
    let J := etaleTopology Y.toSchPseudofunctor
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1}
    let R := structureSheaf Y.toSchPseudofunctor
    let α : R₀ ⟶ R.obj := CategoryTheory.toSheafify J R₀
    (∃ c : stackFiniteLocallyFree_etalePresheaf E.carrier ⟶
        (PresheafOfModules.restrictScalars α).obj L.val,
      Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map c) ∧
      Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map c)) →
    Nonempty (stackFiniteLocallyFree_toEtale E ≅ L) := by
  intro J R₀ R α
  rintro ⟨c, hc⟩
  haveI : Presheaf.IsLocallyInjective J α :=
    Presheaf.isLocallyInjective_toSheafify' (J := J) (D := RingCat.{u + 1}) R₀
  haveI : Presheaf.IsLocallySurjective J α :=
    Presheaf.isLocallySurjective_toSheafify' (J := J) (D := RingCat.{u + 1}) R₀
  let adj := PresheafOfModules.sheafificationAdjunction α
  let P := stackFiniteLocallyFree_etalePresheaf E.carrier
  haveI : IsIso ((adj.homEquiv P L).symm c) :=
    (Stacks.PresheafOfModules.isIso_sheafificationAdjunction_homEquiv_symm_iff α (G := L) c).mpr hc
  -- Compare the two left adjoints as in the étale tensor comparison.
  have hInj : Presheaf.IsLocallyInjective J (𝟙 R.obj) :=
    ⟨fun x y h => by
      have hxy : x = y := h
      subst hxy
      have htop : Presheaf.equalizerSieve (F := R.obj) x x = ⊤ := by
        ext W g
        simp [Presheaf.equalizerSieve]
      rw [htop]
      exact GrothendieckTopology.top_mem _ _⟩
  have hSurj : Presheaf.IsLocallySurjective J (𝟙 R.obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 R.obj) s = ⊤ := by
        ext W g
        simp [Presheaf.imageSieve]
      rw [htop]
      exact GrothendieckTopology.top_mem _ _⟩
  let pair := (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) α).comp
    (@PresheafOfModules.sheafificationAdjunction _ _ J R.obj R (𝟙 R.obj) hInj hSurj _ _)
  exact ⟨((adj.leftAdjointUniq (pair.ofNatIsoRight (Iso.refl _))).app P).symm ≪≫
    asIso ((adj.homEquiv P L).symm c)⟩

end HodgeAtoms.Stack
