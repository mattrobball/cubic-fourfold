module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_natural
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_connecting
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism_public.rightDerivedConnectingMorphism

/-!
For a topological space `X`, let `J` be its open-set Grothendieck topology and let `Γ` be
Mathlib's global sections functor on sheaves of abelian groups. The comparison is one coherent
family of natural isomorphisms `Sheaf.functorH J q ≅ Γ.rightDerived q` in every degree. Its
degree-zero component, after `ΓNatIsoSheafSections` identifies global sections with sections on
the terminal open, is exactly `Sheaf.H.equiv₀`. The family is canonical and independent of the
choice of injective resolution, and is natural for every coefficient-sheaf endomorphism. For every
short exact sequence, it commutes with the connecting morphisms using Mathlib's `Sheaf.H.δ` sign
convention and the canonical right-derived connecting morphism.
-/
@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-- Mathlib's Ext definition of sheaf cohomology agrees naturally with the right-derived global
sections functors in a coherent family over all degrees. The degree-zero comparison is normalized
by `Sheaf.H.equiv₀`; the family is independent of injective resolution, natural for coefficient
endomorphisms, and compatible with short-exact connecting morphisms with Mathlib's `Sheaf.H.δ`
sign. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections"]
theorem sheaf_cohomology_derived_sections (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive] :
    ∃ e : ∀ q : ℕ,
        Sheaf.functorH (Opens.grothendieckTopology X) q ≅
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerived q,
      (∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (x : (Sheaf.functorH (Opens.grothendieckTopology X) 0).obj F),
        (((e 0).hom.app F ≫
            (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedZeroIsoSelf.hom.app F) ≫
          (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}
            (T := (⊤ : Opens X)) Limits.isTerminalTop).hom.app F).hom x =
          Sheaf.H.equiv₀ F (T := (⊤ : Opens X)) Limits.isTerminalTop x) ∧
      (∀ (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
          (hS : S.ShortExact) (q : ℕ),
        AddCommGrpCat.ofHom (Sheaf.H.δ hS q (q + 1) rfl) ≫ (e (q + 1)).hom.app S.X₁ =
          (e q).hom.app S.X₃ ≫ HodgeAtoms.rightDerivedConnectingMorphism X S hS q) ∧
      (∀ (q : ℕ) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (f : F ⟶ F),
        (Sheaf.functorH (Opens.grothendieckTopology X) q).map f ≫ (e q).hom.app F =
          (e q).hom.app F ≫
            ((Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerived q).map f) := by
  classical
  let e : ∀ q : ℕ,
      Sheaf.functorH (Opens.grothendieckTopology X) q ≅
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerived q :=
    fun q => Classical.choose (HodgeAtoms.sheafCohomologyComparisonComponents_naturalIso X q)
  have he : ∀ q F, (e q).hom.app F =
      (HodgeAtoms.sheafCohomologyComparisonComponents X q F).hom := by
    intro q F
    exact Classical.choose_spec (HodgeAtoms.sheafCohomologyComparisonComponents_naturalIso X q) F
  refine ⟨e, ?_, ?_, ?_⟩
  · intro F x
    rw [he 0 F]
    exact HodgeAtoms.sheafCohomologyComparisonComponents_degreeZero X F x
  · intro S hS q
    rw [he (q + 1) S.X₁, he q S.X₃]
    exact HodgeAtoms.sheafCohomologyComparisonComponents_connecting X S hS q
  · intro q F f
    exact (e q).hom.naturality f

end
