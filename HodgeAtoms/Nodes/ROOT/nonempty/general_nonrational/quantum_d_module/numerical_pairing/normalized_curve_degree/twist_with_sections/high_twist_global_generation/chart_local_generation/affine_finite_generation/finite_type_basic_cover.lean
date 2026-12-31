module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover.pointwise_basic_generation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover"]
theorem finite_type_basic_cover
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent]
    (hF : ∀ y : X, ∃ (W : X.Opens) (_hy : (y : X) ∈ W) (r : ℕ)
      (s : Fin r → (F.restrict W.ι).sections),
      ∀ z : W,
        Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
            (AlgebraicGeometry.Scheme.Modules.Hom.mapPresheaf
              ((SheafOfModules.freeHomEquiv (F.restrict W.ι) (I := ULift.{u} (Fin r))).symm
                (fun i => s i.down))))) :
    ∃ n : ℕ, ∃ f : Fin n → Γ(X, U),
      Ideal.span (Set.range f) = ⊤ ∧
        ∀ i, Module.Finite Γ(X, X.basicOpen (f i)) Γ(F, X.basicOpen (f i)) := by
  classical
  let pointwise := HodgeAtoms.pointwise_basic_generation X U hU F hF
  let g : U → Γ(X, U) := fun x => Classical.choose (pointwise x)
  have hg (x : U) :
      (x : X) ∈ X.basicOpen (g x) ∧
        Module.Finite Γ(X, X.basicOpen (g x)) Γ(F, X.basicOpen (g x)) :=
    Classical.choose_spec (pointwise x)
  have hsup : ⨆ a : Set.range g, X.basicOpen (a : Γ(X, U)) = U := by
    apply le_antisymm
    · exact iSup_le fun a => X.basicOpen_le (a : Γ(X, U))
    · apply SetLike.le_def.mpr
      intro x hx
      rw [TopologicalSpace.Opens.mem_iSup]
      let y : U := ⟨x, hx⟩
      exact ⟨⟨g y, ⟨y, rfl⟩⟩, (hg y).1⟩
  have hspan_g : Ideal.span (Set.range g) = ⊤ :=
    hU.iSup_basicOpen_eq_self_iff.mp hsup
  obtain ⟨s, hs_subset, hs_span⟩ :=
    (Ideal.span_eq_top_iff_finite (Set.range g)).mp hspan_g
  let e := s.equivFin
  let f : Fin s.card → Γ(X, U) := fun i => (e.symm i).val
  have hfrange : Set.range f = (↑s : Set Γ(X, U)) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro ha
      refine ⟨e ⟨a, ha⟩, ?_⟩
      simp [f, e]
  have hspan_f : Ideal.span (Set.range f) = ⊤ := by
    rw [hfrange]
    exact hs_span
  refine ⟨s.card, f, hspan_f, ?_⟩
  intro i
  have hfi : f i ∈ Set.range g := hs_subset (e.symm i).property
  obtain ⟨x, hx⟩ := hfi
  rw [← hx]
  exact (hg x).2

end HodgeAtoms
