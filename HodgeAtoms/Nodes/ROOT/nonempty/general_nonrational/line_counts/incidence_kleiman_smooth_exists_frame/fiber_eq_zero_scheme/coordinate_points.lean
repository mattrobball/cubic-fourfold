module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import Hironaka.Algebra.Proj.BaseChange
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An ideal sheaf is killed by a quasi-compact morphism as soon as it is killed on an affine
open neighbourhood of each point of the source. -/
theorem idealSheafData_le_ker_of_affine_nhds {Z W : Scheme.{0}} (f : Z ⟶ W) [QuasiCompact f]
    (K : W.IdealSheafData)
    (h : ∀ z : Z, ∃ (U : Z.Opens) (hU : IsAffineOpen U), z ∈ U ∧ K ≤ (hU.fromSpec ≫ f).ker) :
    K ≤ f.ker := by
  choose U hU hz hK using h
  have hcov : TopologicalSpace.IsOpenCover U :=
    eq_top_iff.mpr fun z _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hz z⟩
  rw [← f.iInf_ker_openCover_map_comp (Z.openCoverOfIsOpenCover U hcov)]
  refine le_iInf fun z => (hK z).trans ?_
  have e : (U z).ι ≫ f = (hU z).isoSpec.hom ≫ (hU z).fromSpec ≫ f := by
    rw [← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
  change _ ≤ ((U z).ι ≫ f).ker
  rw [e]
  exact Scheme.Hom.le_ker_comp _ _

/-- Every point of a scheme over projective space lies over one of the standard charts. -/
theorem exists_mem_projectiveSpace_chart {Z : Scheme.{0}} (n : ℕ)
    (q : Z ⟶ ProjectiveSpace.{0, 0} (Fin (n + 1)) (Spec (CommRingCat.of ℂ))) (z : Z) :
    ∃ s : Fin (n + 1), z ∈ (q ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ)) (X s) := by
  have hc := Proj.iSup_basicOpen_eq_top
    (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ)) X
    (Proj.irrelevant_le_span_range_X (Fin (n + 1)) (ULift.{0} ℤ))
  have hz : (q ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ))))) z ∈
      ⨆ s, Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ)) (X s) :=
    hc.symm ▸ trivial
  obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  exact ⟨s, hs⟩

/-- An affine point of a product of two projective spaces which lands in one standard chart of each
factor is given by a pair of unimodular coordinate vectors, for the complex algebra structure of its
structure map. -/
theorem exists_coordinates_of_mem_charts (a b : ℕ) (A : Type) [CommRing A]
    (g : Spec (CommRingCat.of A) ⟶
      pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)
    (s : Fin (a + 1)) (t : Fin (b + 1))
    (hs : ((g ≫ pullback.fst _ _ ≫ (standardProjectiveComparison a).hom) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin (a + 1)) (ULift.{0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin (a + 1)) (ULift.{0} ℤ)) (X s) = ⊤)
    (ht : ((g ≫ pullback.snd _ _ ≫ (standardProjectiveComparison b).hom) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin (b + 1)) (ULift.{0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin (b + 1)) (ULift.{0} ℤ)) (X t) = ⊤) :
    ∃ (_ : Algebra ℂ A) (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
      (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
      (w : (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom),
      g = pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w := by
  have hbase (n : ℕ) : (standardProjectiveComparison n).hom ≫
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
        (standardProjectiveO1 n).1.hom := by
    rw [← standardProjectiveComparison_inv_toBase, Iso.hom_inv_id_assoc]
  obtain ⟨c, hc⟩ := Spec.map_surjective
    (g ≫ pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
      (standardProjectiveO1 a).1.hom)
  let alg : Algebra ℂ A := c.hom.toAlgebra
  have hc' : Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      g ≫ pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveO1 a).1.hom := hc
  have h₁ : (g ≫ pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
      (standardProjectiveComparison a).hom) ≫
        ProjectiveSpace.toBase (Fin (a + 1)) (Spec (CommRingCat.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [hc', Category.assoc, Category.assoc, hbase]
  have h₂ : (g ≫ pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
      (standardProjectiveComparison b).hom) ≫
        ProjectiveSpace.toBase (Fin (b + 1)) (Spec (CommRingCat.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [hc', Category.assoc, Category.assoc, hbase, pullback.condition]
  obtain ⟨u, -, ⟨hu, hgu⟩, -⟩ := projective_chart_normalized_point (R := ℂ) s _ h₁ hs
  obtain ⟨v, -, ⟨hv, hgv⟩, -⟩ := projective_chart_normalized_point (R := ℂ) t _ h₂ ht
  have e₁ : projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv =
      g ≫ pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom := by
    rw [← hgu, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₂ : projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv =
      g ≫ pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom := by
    rw [← hgv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨alg, u, v, hu, hv, ?_, ?_⟩
  · rw [e₁, e₂, Category.assoc, Category.assoc, pullback.condition]
  · apply pullback.hom_ext
    · rw [pullback.lift_fst, e₁]
    · rw [pullback.lift_snd, e₂]

/-- Substituting coordinate vectors in the coefficients of the universal binary form gives the
coefficients of the substituted form. -/
theorem aeval_coeff_binary_form {A : Type} [CommRing A] [Algebra ℂ A]
    (F : MvPolynomial (Fin 6) ℂ) (x y : Fin 6 → A) (k : ℕ) :
    aeval (Sum.elim x y)
        ((eval₂ (Polynomial.C.comp C)
          (fun i => Polynomial.C (X (Sum.inl i)) + Polynomial.C (X (Sum.inr i)) * Polynomial.X)
          F : Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ)).coeff k) =
      (aeval (fun j => Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X) F :
        Polynomial A).coeff k := by
  let ψ : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ →+* A := (aeval (R := ℂ) (Sum.elim x y)).toRingHom
  change ψ _ = _
  rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, eval₂_comp_left, aeval_def]
  have h₁ : (Polynomial.mapRingHom ψ).comp (Polynomial.C.comp C) =
      algebraMap ℂ (Polynomial A) := by
    apply RingHom.ext
    intro r
    simp [ψ, Polynomial.algebraMap_apply]
  have h₂ : (⇑(Polynomial.mapRingHom ψ) ∘ fun i : Fin 6 =>
        Polynomial.C (X (Sum.inl i)) + Polynomial.C (X (Sum.inr i)) * Polynomial.X) =
      fun j => Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X := by
    funext j
    simp [ψ]
  rw [h₁, h₂]

/-- If an affine open `U` of `Z` is carried into an open `D` by a composite `i ≫ q ≫ r`, then the
preimage of `D` in the spectrum of the sections over `U` is everything. -/
theorem fromSpec_preimage_eq_top_of_subset {Z W P V : Scheme.{0}} {U : Z.Opens}
    (hU : IsAffineOpen U) (i : Z ⟶ W) (q : W ⟶ P) (r : P ⟶ V) (D : V.Opens)
    (h : (U : Set Z) ⊆ (((i ≫ q) ≫ r) ⁻¹ᵁ D : Z.Opens)) :
    (((hU.fromSpec ≫ i) ≫ q) ≫ r) ⁻¹ᵁ D = ⊤ := by
  have e : ((hU.fromSpec ≫ i) ≫ q) ≫ r = hU.fromSpec ≫ (i ≫ q) ≫ r := by
    simp only [Category.assoc]
  rw [e, Scheme.Hom.comp_preimage]
  exact top_le_iff.mp (hU.fromSpec_preimage_self.symm.le.trans (hU.fromSpec.preimage_mono h))

end HodgeAtoms
