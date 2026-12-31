module
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.ample_power_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.degree_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.finite_union_family
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Maps `P^1_ℂ → Y` of bounded degree against an ample invertible sheaf are the fibres of one
family `P^1_T → Y` over a scheme `T` of finite type over `ℂ` (tuples of binary forms). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family"]
theorem binaryFormMapFamily
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hA : IsAmple Y A) (E : ℝ) :
    letI : IsLocallyNoetherian (Spec (.of ℂ)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace (Spec (.of ℂ)) := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian ℙ(Fin 2; Spec (.of ℂ)) :=
      { toIsLocallyNoetherian :=
          LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
        toCompactSpace :=
          QuasiCompact.compactSpace_of_compactSpace
            (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }
    ∃ (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType q) (_ : QuasiCompact q)
      (F : ℙ(Fin 2; T) ⟶ Y), F ≫ f = ProjectiveSpace.toBase (Fin 2) T ≫ q ∧
      ∀ g : ℙ(Fin 2; Spec (.of ℂ)) ⟶ Y,
        g ≫ f = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) →
        ((cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A
            (imageCycle g) : ℤ) : ℝ) ≤ E →
        ∃ t : Spec (.of ℂ) ⟶ T, t ≫ q = 𝟙 _ ∧
          g = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
              (terminal.from T) (terminal.from _) t (𝟙 _) (𝟙 _)
              (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F := by
  obtain ⟨m, n, hm, j, hj, hji, L, hL, hLiso⟩ := binaryFormAmplePowerEmbedding f A hA
  letI : IsNoetherian ℙ(Fin 2; Spec (.of ℂ)) :=
    { toIsLocallyNoetherian :=
        LocallyOfFiniteType.isLocallyNoetherian (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
      toCompactSpace :=
        QuasiCompact.compactSpace_of_compactSpace
          (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }
  letI : IsProper (standardProjectiveO1 n).1.hom := by
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
      MvPolynomial.gradedAlgebra
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
  have hcan : ∀ d ∈ Finset.range (⌊(m : ℝ) * E⌋₊ + 1),
      ∃ (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType q) (_ : QuasiCompact q)
        (F : ℙ(Fin 2; T) ⟶ Y), F ≫ f = ProjectiveSpace.toBase (Fin 2) T ≫ q ∧
        ∀ g : ℙ(Fin 2; Spec (.of ℂ)) ⟶ Y,
          g ≫ f = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) →
          cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
              (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) =
            (d : ℤ) →
          ∃ t : Spec (.of ℂ) ⟶ T, t ≫ q = 𝟙 _ ∧
            g = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
                (terminal.from T) (terminal.from _) t (𝟙 _) (𝟙 _)
                (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F := by
    intro d _
    exact binaryFormFixedDegreeFamily f A j hj hji L hL hLiso d
  obtain ⟨T, q, hq1, hq2, F, hF, hcover⟩ := binaryFormFiniteUnionFamily f j _ hcan
  refine ⟨T, q, hq1, hq2, F, hF, fun g hg hE => hcover g hg ?_⟩
  obtain ⟨hEq, hNonneg⟩ := binaryFormDegreeProportional f A hm j hji L hL hLiso g hg
  refine ⟨(cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
      (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j))).toNat,
    ?_, ?_⟩
  · apply Finset.mem_range.mpr
    have hdeg0 : 0 ≤ cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) := by
      rw [hEq]
      exact mul_nonneg (Int.natCast_nonneg m) hNonneg
    have hdegR : ((cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) : ℤ) : ℝ)
        ≤ (m : ℝ) * E := by
      rw [hEq]
      push_cast
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    have h2 : ((cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2
        (imageCycle (g ≫ j))).toNat : ℝ) =
        ((cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2
        (imageCycle (g ≫ j)) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdeg0
    have h3 : (cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2
        (imageCycle (g ≫ j))).toNat ≤ ⌊(m : ℝ) * E⌋₊ := Nat.le_floor (h2.symm ▸ hdegR)
    omega
  · exact (Int.toNat_of_nonneg (by
      rw [hEq]
      exact mul_nonneg (Int.natCast_nonneg m) hNonneg)).symm

end HodgeAtoms
