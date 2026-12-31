module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.invariant_section
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public section
open CategoryTheory CategoryTheory.Preadditive AlgebraicGeometry Scheme.Modules

namespace HodgeAtoms

/-- Multiplication by a scalar whose difference from one is a unit
differs from the identity by an automorphism. -/
theorem globalSectionsSmulDifference {X : Scheme.{0}} (M : X.Modules) (r : Γ(X, ⊤))
    (hr : IsUnit (r - 1)) : IsIso (globalSectionsSmul M r - 𝟙 M) := by
  have h : globalSectionsSmul M r - 𝟙 M = globalSectionsSmul M (r - 1) := by
    apply sub_eq_iff_eq_add.mpr
    rw [← globalSectionsSmul_one M, ← globalSectionsSmul_add, sub_add_cancel]
  rw [h]
  obtain ⟨u, hu⟩ := hr
  rw [← hu]
  infer_instance

/-- A short exact sequence has an invariant section if one symmetry is
trivial on the quotient and has no eigenvalue one on the given summands
of the subobject. -/
theorem invariantSectionOfSummands {C : Type*} [Category C] [Preadditive C] [Balanced C]
    {S : ShortComplex C} (hS : S.ShortExact)
    {J : Type*} [Fintype J] (V : J → C)
    (m : ∀ j, V j ⟶ S.X₁) (r : ∀ j, S.X₁ ⟶ V j)
    (hm : ∀ j, m j ≫ r j = 𝟙 _) (hs : ∑ j, r j ≫ m j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (d : S.X₂ ⟶ S.X₂) (hg : d ≫ S.g = S.g)
    (a : ∀ j, V j ⟶ V j) (ha : ∀ j, IsIso (a j - 𝟙 _))
    (hd : ∀ j, m j ≫ S.f ≫ d = a j ≫ m j ≫ S.f) :
    ∃ b : S.Splitting, ∀ t : S.X₂ ⟶ S.X₂, t ≫ S.g = S.g → d ≫ t = t ≫ d → b.s ≫ t = b.s := by
  have := hS.mono_f
  obtain ⟨D, hD⟩ := hS.exact.lift' (S.f ≫ (d - 𝟙 _)) (by
    rw [Category.assoc, sub_comp, hg, Category.id_comp, sub_self, Limits.comp_zero])
  have hleft (j : J) : m j ≫ D = (a j - 𝟙 _) ≫ m j := by
    rw [← cancel_mono S.f, Category.assoc, hD, Category.assoc, comp_sub, Category.comp_id,
      comp_sub, hd, sub_comp, Category.id_comp]
  have hright (k : J) : D ≫ r k = r k ≫ (a k - 𝟙 _) := by
    have hh : ∀ j, m j ≫ D ≫ r k = m j ≫ r k ≫ (a k - 𝟙 _) := by
      intro j
      rw [← Category.assoc, hleft, Category.assoc, ← Category.assoc (m j)]
      by_cases hj : j = k
      · subst j
        rw [hm, Category.comp_id, Category.id_comp]
      · rw [ho j k hj, Limits.comp_zero, Limits.zero_comp]
    calc
      D ≫ r k = (∑ j, r j ≫ m j) ≫ D ≫ r k := by rw [hs, Category.id_comp]
      _ = (∑ j, r j ≫ m j) ≫ r k ≫ (a k - 𝟙 _) := by
        simp only [sum_comp, Category.assoc, hh]
      _ = _ := by rw [hs, Category.id_comp]
  have := isIsoOfDiagonalSummands V m r hs D (fun j => a j - 𝟙 _) hleft hright
  exact invariantSectionOfInvertibleDifference hS d hg D hD.symm

end HodgeAtoms
