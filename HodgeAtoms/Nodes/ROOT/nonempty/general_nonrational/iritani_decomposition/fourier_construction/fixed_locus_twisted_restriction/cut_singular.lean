module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_marking_singular

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- Gluing two prestable families along smooth sections gives a singular section. -/
theorem bigJFixed_cut_singular {R : Type} [CommRing R] {C X Y : Scheme.{0}}
    (π : C ⟶ Spec (.of R)) [PrestableFamily π]
    (i : X ⟶ C) (j : Y ⟶ C) [PrestableFamily (i ≫ π)] [PrestableFamily (j ≫ π)]
    (s : Spec (.of R) ⟶ X) (t : Spec (.of R) ⟶ Y)
    (hs : s ≫ i ≫ π = 𝟙 _) (ht : t ≫ j ≫ π = 𝟙 _)
    (sm : Set.range s ⊆ (i ≫ π).smoothLocus) (tm : Set.range t ⊆ (j ≫ π).smoothLocus)
    (h : IsPushout s t i j) (y : Spec (.of R)) : (s ≫ i) y ∉ π.smoothLocus := by
  haveI : SyntomicOfRelativeDimension 1 π :=
    TauCeti.AlgebraicGeometry.PrestableFamily.syntomic π
  haveI : LocallyOfFinitePresentation π :=
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 π
  let P : PointedPrestableFamily (Spec (.of R)) (0 + 1) :=
    { total := X
      toBase := i ≫ π
      marking := fun _ => s
      marking_comp_toBase := fun _ => by
        rw [← Category.assoc]
        exact hs
      pairwise_disjoint_range := fun a b hab => (hab (Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega))).elim
      range_marking_subset_smoothLocus := fun _ => sm }
  let Q : PointedPrestableFamily (Spec (.of R)) (0 + 1) :=
    { total := Y
      toBase := j ≫ π
      marking := fun _ => t
      marking_comp_toBase := fun _ => by
        rw [← Category.assoc]
        exact ht
      pairwise_disjoint_range := fun a b hab => (hab (Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega))).elim
      range_marking_subset_smoothLocus := fun _ => tm }
  exact notMem_smoothLocus_of_isPushout_marking P Q (i := i) (j := j) (fX := π) h rfl rfl y

end HodgeAtoms
