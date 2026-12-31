module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import Mathlib.Data.Fin.VecNotation

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- On an affine overlap of two normalized incidence patches, the two joining lines differ by a
morphism of projective lines over the base, compatible with the structure maps and the two line
maps. -/
theorem line_transition_affine
    {A₁ A₂ B : Type} [CommRing A₁] [CommRing A₂] [CommRing B]
    [Algebra ℂ A₁] [Algebra ℂ A₂] [Algebra A₁ B] [Algebra A₂ B] [Algebra ℂ B]
    [IsScalarTower ℂ A₁ B] [IsScalarTower ℂ A₂ B]
    (x₁ y₁ a₁ b₁ : Fin 6 → A₁) (i₁ j₁ : Fin 6)
    (hx₁span : Ideal.span (Set.range x₁) = ⊤)
    (hy₁span : Ideal.span (Set.range y₁) = ⊤)
    (hx₁ : ∀ k, x₁ k = a₁ k + x₁ j₁ * b₁ k)
    (hy₁ : ∀ k, y₁ k = y₁ i₁ * a₁ k + y₁ j₁ * b₁ k)
    (hai₁ : a₁ i₁ = 1) (haj₁ : a₁ j₁ = 0)
    (hbi₁ : b₁ i₁ = 0) (hbj₁ : b₁ j₁ = 1)
    (d₁ : A₁ˣ) (hd₁ : (d₁ : A₁) = y₁ j₁ - x₁ j₁ * y₁ i₁)
    (l₁ : P1 A₁ ⟶ P5)
    (hl₁ : ∀ (C : Type) [CommRing C] [Algebra A₁ C] [Algebra ℂ C] [IsScalarTower ℂ A₁ C]
      (v : Fin 2 → C) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)) = ⊤),
      projectiveCoordinatePoint (R := A₁) v hv ≫ l₁ =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)) hw)
    (x₂ y₂ a₂ b₂ : Fin 6 → A₂) (i₂ j₂ : Fin 6)
    (hx₂span : Ideal.span (Set.range x₂) = ⊤)
    (hy₂span : Ideal.span (Set.range y₂) = ⊤)
    (hx₂ : ∀ k, x₂ k = a₂ k + x₂ j₂ * b₂ k)
    (hy₂ : ∀ k, y₂ k = y₂ i₂ * a₂ k + y₂ j₂ * b₂ k)
    (hai₂ : a₂ i₂ = 1) (haj₂ : a₂ j₂ = 0)
    (hbi₂ : b₂ i₂ = 0) (hbj₂ : b₂ j₂ = 1)
    (d₂ : A₂ˣ) (hd₂ : (d₂ : A₂) = y₂ j₂ - x₂ j₂ * y₂ i₂)
    (l₂ : P1 A₂ ⟶ P5)
    (hl₂ : ∀ (C : Type) [CommRing C] [Algebra A₂ C] [Algebra ℂ C] [IsScalarTower ℂ A₂ C]
      (v : Fin 2 → C) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap A₂ C (a₂ k) + v 1 * algebraMap A₂ C (b₂ k)) = ⊤),
      projectiveCoordinatePoint (R := A₂) v hv ≫ l₂ =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A₂ C (a₂ k) + v 1 * algebraMap A₂ C (b₂ k)) hw)
    (hx₁Bspan : Ideal.span (Set.range fun k => algebraMap A₁ B (x₁ k)) = ⊤)
    (hx₂Bspan : Ideal.span (Set.range fun k => algebraMap A₂ B (x₂ k)) = ⊤)
    (hy₁Bspan : Ideal.span (Set.range fun k => algebraMap A₁ B (y₁ k)) = ⊤)
    (hy₂Bspan : Ideal.span (Set.range fun k => algebraMap A₂ B (y₂ k)) = ⊤)
    (hx_eq : projectiveCoordinatePoint (R := ℂ)
        (fun k => algebraMap A₁ B (x₁ k)) hx₁Bspan =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => algebraMap A₂ B (x₂ k)) hx₂Bspan)
    (hy_eq : projectiveCoordinatePoint (R := ℂ)
        (fun k => algebraMap A₁ B (y₁ k)) hy₁Bspan =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => algebraMap A₂ B (y₂ k)) hy₂Bspan) :
    ∃ h : P1 B ⟶ P1 A₂,
      h ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂)) =
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of B)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A₂ B)) ∧
      h ≫ l₂ =
        (projectiveLineBaseChangeIso (A := A₁) (K := B)).inv ≫
          pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
            (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) ≫ l₁ := by
  classical
  let x₁B : Fin 6 → B := fun k => algebraMap A₁ B (x₁ k)
  let y₁B : Fin 6 → B := fun k => algebraMap A₁ B (y₁ k)
  let a₁B : Fin 6 → B := fun k => algebraMap A₁ B (a₁ k)
  let b₁B : Fin 6 → B := fun k => algebraMap A₁ B (b₁ k)
  let x₂B : Fin 6 → B := fun k => algebraMap A₂ B (x₂ k)
  let y₂B : Fin 6 → B := fun k => algebraMap A₂ B (y₂ k)
  let a₂B : Fin 6 → B := fun k => algebraMap A₂ B (a₂ k)
  let b₂B : Fin 6 → B := fun k => algebraMap A₂ B (b₂ k)
  obtain ⟨u₀, hu₀⟩ := HodgeAtoms.projective_coordinate_proportional
    (R := ℂ) (A := B) (ι := Fin 6) x₁B x₂B hx₁Bspan hx₂Bspan hx_eq
  obtain ⟨u₁, hu₁⟩ := HodgeAtoms.projective_coordinate_proportional
    (R := ℂ) (A := B) (ι := Fin 6) y₁B y₂B hy₁Bspan hy₂Bspan hy_eq
  have hx₁B_rel : ∀ k, x₁B k = a₁B k + x₁B j₁ * b₁B k := by
    intro k
    simpa [x₁B, a₁B, b₁B, map_add, map_mul] using congrArg (algebraMap A₁ B) (hx₁ k)
  have hy₁B_rel : ∀ k, y₁B k = y₁B i₁ * a₁B k + y₁B j₁ * b₁B k := by
    intro k
    simpa [y₁B, a₁B, b₁B, map_add, map_mul] using congrArg (algebraMap A₁ B) (hy₁ k)
  have hx₂B_rel : ∀ k, x₂B k = a₂B k + x₂B j₂ * b₂B k := by
    intro k
    simpa [x₂B, a₂B, b₂B, map_add, map_mul] using congrArg (algebraMap A₂ B) (hx₂ k)
  have hy₂B_rel : ∀ k, y₂B k = y₂B i₂ * a₂B k + y₂B j₂ * b₂B k := by
    intro k
    simpa [y₂B, a₂B, b₂B, map_add, map_mul] using congrArg (algebraMap A₂ B) (hy₂ k)
  have hai₁B : a₁B i₁ = 1 := by simp [a₁B, hai₁]
  have haj₁B : a₁B j₁ = 0 := by simp [a₁B, haj₁]
  have hbi₁B : b₁B i₁ = 0 := by simp [b₁B, hbi₁]
  have hbj₁B : b₁B j₁ = 1 := by simp [b₁B, hbj₁]
  have hai₂B : a₂B i₂ = 1 := by simp [a₂B, hai₂]
  have haj₂B : a₂B j₂ = 0 := by simp [a₂B, haj₂]
  have hbi₂B : b₂B i₂ = 0 := by simp [b₂B, hbi₂]
  have hbj₂B : b₂B j₂ = 1 := by simp [b₂B, hbj₂]
  have span₂ : ∀ (X : Fin 6 → B) (c d : B),
      (∀ k, X k = c * a₂B k + d * b₂B k) →
      ∀ k, X k = X i₂ * a₂B k + X j₂ * b₂B k := by
    intro X c d hX k
    have hi : X i₂ = c := by
      have h := hX i₂
      simpa [hai₂B, hbi₂B] using h
    have hj : X j₂ = d := by
      have h := hX j₂
      simpa [haj₂B, hbj₂B] using h
    rw [hi, hj]
    exact hX k
  have hx₂B_basis : ∀ k, x₂B k = x₂B i₂ * a₂B k + x₂B j₂ * b₂B k := by
    apply span₂ x₂B 1 (x₂B j₂)
    intro k
    simpa only [one_mul] using hx₂B_rel k
  have hy₂B_basis : ∀ k, y₂B k = y₂B i₂ * a₂B k + y₂B j₂ * b₂B k := by
    apply span₂ y₂B (y₂B i₂) (y₂B j₂)
    intro k
    exact hy₂B_rel k
  have hinv₀ : ((u₀⁻¹ : Bˣ) : B) * (u₀ : B) = 1 := Units.inv_mul u₀
  have hinv₁ : ((u₁⁻¹ : Bˣ) : B) * (u₁ : B) = 1 := Units.inv_mul u₁
  have hx₁B_eq : ∀ k, x₁B k = ((u₀⁻¹ : Bˣ) : B) * x₂B k := by
    intro k
    have h := hu₀ k
    calc
      x₁B k = ((u₀⁻¹ : Bˣ) : B) * ((u₀ : B) * x₁B k) := by
        rw [← mul_assoc, hinv₀, one_mul]
      _ = ((u₀⁻¹ : Bˣ) : B) * x₂B k := by rw [h]
  have hy₁B_eq : ∀ k, y₁B k = ((u₁⁻¹ : Bˣ) : B) * y₂B k := by
    intro k
    have h := hu₁ k
    calc
      y₁B k = ((u₁⁻¹ : Bˣ) : B) * ((u₁ : B) * y₁B k) := by
        rw [← mul_assoc, hinv₁, one_mul]
      _ = ((u₁⁻¹ : Bˣ) : B) * y₂B k := by rw [h]
  have hx₁B_basis : ∀ k, x₁B k = x₁B i₂ * a₂B k + x₁B j₂ * b₂B k := by
    apply span₂ x₁B (((u₀⁻¹ : Bˣ) : B) * x₂B i₂) (((u₀⁻¹ : Bˣ) : B) * x₂B j₂)
    intro k
    rw [hx₁B_eq k, hx₂B_basis k]
    ring
  have hy₁B_basis : ∀ k, y₁B k = y₁B i₂ * a₂B k + y₁B j₂ * b₂B k := by
    apply span₂ y₁B (((u₁⁻¹ : Bˣ) : B) * y₂B i₂) (((u₁⁻¹ : Bˣ) : B) * y₂B j₂)
    intro k
    rw [hy₁B_eq k, hy₂B_basis k]
    ring
  let d₁B : Bˣ := Units.map (algebraMap A₁ B).toMonoidHom d₁
  have hd₁B_val : (d₁B : B) = algebraMap A₁ B (d₁ : A₁) := rfl
  have hd₁B : y₁B j₁ - x₁B j₁ * y₁B i₁ = (d₁B : B) := by
    have h := congrArg (algebraMap A₁ B) hd₁
    rw [hd₁B_val]
    simpa only [y₁B, x₁B, map_sub, map_mul] using h.symm
  have hd₁B_inv : ((d₁B⁻¹ : Bˣ) : B) * (d₁B : B) = 1 := Units.inv_mul d₁B
  have hb₁_formula : ∀ k, b₁B k =
      ((d₁B⁻¹ : Bˣ) : B) * (y₁B k - y₁B i₁ * x₁B k) := by
    intro k
    have hlin : y₁B k - y₁B i₁ * x₁B k = (d₁B : B) * b₁B k := by
      calc
        y₁B k - y₁B i₁ * x₁B k
            = (y₁B i₁ * a₁B k + y₁B j₁ * b₁B k) -
                y₁B i₁ * (a₁B k + x₁B j₁ * b₁B k) := by
                rw [hy₁B_rel k, hx₁B_rel k]
        _ = (y₁B j₁ - x₁B j₁ * y₁B i₁) * b₁B k := by ring
        _ = (d₁B : B) * b₁B k := by rw [hd₁B]
    calc
      b₁B k = (((d₁B⁻¹ : Bˣ) : B) * (d₁B : B)) * b₁B k := by rw [hd₁B_inv, one_mul]
      _ = ((d₁B⁻¹ : Bˣ) : B) * ((d₁B : B) * b₁B k) := by rw [mul_assoc]
      _ = ((d₁B⁻¹ : Bˣ) : B) * (y₁B k - y₁B i₁ * x₁B k) := by rw [← hlin]
  have ha₁_formula : ∀ k, a₁B k = x₁B k - x₁B j₁ * b₁B k := by
    intro k
    have h := hx₁B_rel k
    calc
      a₁B k = (a₁B k + x₁B j₁ * b₁B k) - x₁B j₁ * b₁B k := by ring
      _ = x₁B k - x₁B j₁ * b₁B k := by rw [← h]
  have hb₁B_basis : ∀ k, b₁B k = b₁B i₂ * a₂B k + b₁B j₂ * b₂B k := by
    let c : B := ((d₁B⁻¹ : Bˣ) : B) * (y₁B i₂ - y₁B i₁ * x₁B i₂)
    let d : B := ((d₁B⁻¹ : Bˣ) : B) * (y₁B j₂ - y₁B i₁ * x₁B j₂)
    apply span₂ b₁B c d
    intro k
    rw [hb₁_formula k, hx₁B_basis k, hy₁B_basis k]
    dsimp only [c, d]
    ring
  have ha₁B_basis : ∀ k, a₁B k = a₁B i₂ * a₂B k + a₁B j₂ * b₂B k := by
    let c : B := x₁B i₂ - x₁B j₁ * b₁B i₂
    let d : B := x₁B j₂ - x₁B j₁ * b₁B j₂
    apply span₂ a₁B c d
    intro k
    rw [ha₁_formula k, hx₁B_basis k, hb₁B_basis k]
    dsimp only [c, d]
    ring
  have span₁ : ∀ (X : Fin 6 → B) (c d : B),
      (∀ k, X k = c * a₁B k + d * b₁B k) →
      ∀ k, X k = X i₁ * a₁B k + X j₁ * b₁B k := by
    intro X c d hX k
    have hi : X i₁ = c := by
      have h := hX i₁
      simpa [hai₁B, hbi₁B] using h
    have hj : X j₁ = d := by
      have h := hX j₁
      simpa [haj₁B, hbj₁B] using h
    rw [hi, hj]
    exact hX k
  have hx₁B_basis₁ : ∀ k, x₁B k = x₁B i₁ * a₁B k + x₁B j₁ * b₁B k := by
    apply span₁ x₁B 1 (x₁B j₁)
    intro k
    simpa only [one_mul] using hx₁B_rel k
  have hy₁B_basis₁ : ∀ k, y₁B k = y₁B i₁ * a₁B k + y₁B j₁ * b₁B k := by
    apply span₁ y₁B (y₁B i₁) (y₁B j₁)
    intro k
    exact hy₁B_rel k
  have hx₂B_basis₁ : ∀ k, x₂B k = x₂B i₁ * a₁B k + x₂B j₁ * b₁B k := by
    apply span₁ x₂B ((u₀ : B) * x₁B i₁) ((u₀ : B) * x₁B j₁)
    intro k
    rw [hu₀ k, hx₁B_basis₁ k]
    ring
  have hy₂B_basis₁ : ∀ k, y₂B k = y₂B i₁ * a₁B k + y₂B j₁ * b₁B k := by
    apply span₁ y₂B ((u₁ : B) * y₁B i₁) ((u₁ : B) * y₁B j₁)
    intro k
    rw [hu₁ k, hy₁B_basis₁ k]
    ring
  let d₂B : Bˣ := Units.map (algebraMap A₂ B).toMonoidHom d₂
  have hd₂B_val : (d₂B : B) = algebraMap A₂ B (d₂ : A₂) := rfl
  have hd₂B : y₂B j₂ - x₂B j₂ * y₂B i₂ = (d₂B : B) := by
    have h := congrArg (algebraMap A₂ B) hd₂
    rw [hd₂B_val]
    simpa only [y₂B, x₂B, map_sub, map_mul] using h.symm
  have hd₂B_inv : ((d₂B⁻¹ : Bˣ) : B) * (d₂B : B) = 1 := Units.inv_mul d₂B
  have hb₂_formula : ∀ k, b₂B k =
      ((d₂B⁻¹ : Bˣ) : B) * (y₂B k - y₂B i₂ * x₂B k) := by
    intro k
    have hlin : y₂B k - y₂B i₂ * x₂B k = (d₂B : B) * b₂B k := by
      calc
        y₂B k - y₂B i₂ * x₂B k
            = (y₂B i₂ * a₂B k + y₂B j₂ * b₂B k) -
                y₂B i₂ * (a₂B k + x₂B j₂ * b₂B k) := by
                rw [hy₂B_rel k, hx₂B_rel k]
        _ = (y₂B j₂ - x₂B j₂ * y₂B i₂) * b₂B k := by ring
        _ = (d₂B : B) * b₂B k := by rw [hd₂B]
    calc
      b₂B k = (((d₂B⁻¹ : Bˣ) : B) * (d₂B : B)) * b₂B k := by rw [hd₂B_inv, one_mul]
      _ = ((d₂B⁻¹ : Bˣ) : B) * ((d₂B : B) * b₂B k) := by rw [mul_assoc]
      _ = ((d₂B⁻¹ : Bˣ) : B) * (y₂B k - y₂B i₂ * x₂B k) := by rw [← hlin]
  have ha₂_formula : ∀ k, a₂B k = x₂B k - x₂B j₂ * b₂B k := by
    intro k
    have h := hx₂B_rel k
    calc
      a₂B k = (a₂B k + x₂B j₂ * b₂B k) - x₂B j₂ * b₂B k := by ring
      _ = x₂B k - x₂B j₂ * b₂B k := by rw [← h]
  have hb₂B_basis : ∀ k, b₂B k = b₂B i₁ * a₁B k + b₂B j₁ * b₁B k := by
    let c : B := ((d₂B⁻¹ : Bˣ) : B) * (y₂B i₁ - y₂B i₂ * x₂B i₁)
    let d : B := ((d₂B⁻¹ : Bˣ) : B) * (y₂B j₁ - y₂B i₂ * x₂B j₁)
    apply span₁ b₂B c d
    intro k
    rw [hb₂_formula k, hx₂B_basis₁ k, hy₂B_basis₁ k]
    dsimp only [c, d]
    ring
  have ha₂B_basis : ∀ k, a₂B k = a₂B i₁ * a₁B k + a₂B j₁ * b₁B k := by
    let c : B := x₂B i₁ - x₂B j₂ * b₂B i₁
    let d : B := x₂B j₁ - x₂B j₂ * b₂B j₁
    apply span₁ a₂B c d
    intro k
    rw [ha₂_formula k, hx₂B_basis₁ k, hb₂B_basis k]
    dsimp only [c, d]
    ring
  let m00 : B := a₁B i₂
  let m10 : B := a₁B j₂
  let m01 : B := b₁B i₂
  let m11 : B := b₁B j₂
  let n00 : B := a₂B i₁
  let n10 : B := a₂B j₁
  let n01 : B := b₂B i₁
  let n11 : B := b₂B j₁
  have hm1 : m00 * n00 + m10 * n01 = 1 := by
    have h := ha₁B_basis i₁
    simpa [m00, m10, n00, n01, hai₁B] using h.symm
  have hm2 : m00 * n10 + m10 * n11 = 0 := by
    have h := ha₁B_basis j₁
    simpa [m00, m10, n10, n11, haj₁B] using h.symm
  have hm3 : m01 * n00 + m11 * n01 = 0 := by
    have h := hb₁B_basis i₁
    simpa [m01, m11, n00, n01, hbi₁B] using h.symm
  have hm4 : m01 * n10 + m11 * n11 = 1 := by
    have h := hb₁B_basis j₁
    simpa [m01, m11, n10, n11, hbj₁B] using h.symm
  have hmul : (m00 * m11 - m01 * m10) * (n00 * n11 - n01 * n10) = 1 := by
    calc
      (m00 * m11 - m01 * m10) * (n00 * n11 - n01 * n10)
          = (m00 * n00 + m10 * n01) * (m01 * n10 + m11 * n11) -
              (m00 * n10 + m10 * n11) * (m01 * n00 + m11 * n01) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hm1, hm2, hm3, hm4]
      _ = 1 := by norm_num
  have hdet_inv_mul : (n00 * n11 - n01 * n10) * (m00 * m11 - m01 * m10) = 1 := by
    rw [mul_comm, hmul]
  let detM : B := m00 * m11 - m01 * m10
  let detN : B := n00 * n11 - n01 * n10
  let uM : Bˣ :=
    { val := detM
      inv := detN
      val_inv := hmul
      inv_val := hdet_inv_mul }
  have hunit : IsUnit (m00 * m11 - m01 * m10) := ⟨uM, rfl⟩
  have span_cols : ∀ (p00 p01 p10 p11 : B), IsUnit (p00 * p11 - p01 * p10) →
      Ideal.span (Set.range fun k : Fin 2 =>
        algebraMap B (Polynomial B) (if k = 0 then p00 else p10) +
        Polynomial.X * algebraMap B (Polynomial B) (if k = 0 then p01 else p11)) = ⊤ ∧
      Ideal.span (Set.range fun k : Fin 2 =>
        algebraMap B (Polynomial B) (if k = 0 then p01 else p11) +
        Polynomial.X * algebraMap B (Polynomial B) (if k = 0 then p00 else p10)) = ⊤ := by
    intro p00 p01 p10 p11 hp
    constructor
    · let I : Ideal (Polynomial B) := Ideal.span (Set.range fun k : Fin 2 =>
          algebraMap B (Polynomial B) (if k = 0 then p00 else p10) +
          Polynomial.X * algebraMap B (Polynomial B) (if k = 0 then p01 else p11))
      have hcomb : algebraMap B (Polynomial B) (p00 * p11 - p01 * p10) =
          algebraMap B (Polynomial B) p11 *
              (algebraMap B (Polynomial B) p00 +
                Polynomial.X * algebraMap B (Polynomial B) p01) -
            algebraMap B (Polynomial B) p01 *
              (algebraMap B (Polynomial B) p10 +
                Polynomial.X * algebraMap B (Polynomial B) p11) := by
        simp only [map_sub, map_mul]
        ring
      have hmem : algebraMap B (Polynomial B) (p00 * p11 - p01 * p10) ∈ I := by
        rw [hcomb]
        apply Ideal.sub_mem
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by simp [I]⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp [I]⟩)
      have hunit' : IsUnit (algebraMap B (Polynomial B) (p00 * p11 - p01 * p10)) :=
        hp.map (algebraMap B (Polynomial B)).toMonoidHom
      exact Ideal.eq_top_of_isUnit_mem I hmem hunit'
    · let I : Ideal (Polynomial B) := Ideal.span (Set.range fun k : Fin 2 =>
          algebraMap B (Polynomial B) (if k = 0 then p01 else p11) +
          Polynomial.X * algebraMap B (Polynomial B) (if k = 0 then p00 else p10))
      have hcomb : algebraMap B (Polynomial B) (p00 * p11 - p01 * p10) =
          algebraMap B (Polynomial B) p00 *
              (algebraMap B (Polynomial B) p11 +
                Polynomial.X * algebraMap B (Polynomial B) p10) -
            algebraMap B (Polynomial B) p10 *
              (algebraMap B (Polynomial B) p01 +
                Polynomial.X * algebraMap B (Polynomial B) p00) := by
        simp only [map_sub, map_mul]
        ring
      have hmem : algebraMap B (Polynomial B) (p00 * p11 - p01 * p10) ∈ I := by
        rw [hcomb]
        apply Ideal.sub_mem
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp [I]⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by simp [I]⟩)
      have hunit' : IsUnit (algebraMap B (Polynomial B) (p00 * p11 - p01 * p10)) :=
        hp.map (algebraMap B (Polynomial B)).toMonoidHom
      exact Ideal.eq_top_of_isUnit_mem I hmem hunit'
  have hcoord0 : Ideal.span (Set.range fun k : Fin 2 =>
      algebraMap B (Polynomial B) (![m00, m10] k) +
        Polynomial.X * algebraMap B (Polynomial B) (![m01, m11] k)) = ⊤ := by
    have hfun : (fun k : Fin 2 => algebraMap B (Polynomial B) (![m00, m10] k) +
        Polynomial.X * algebraMap B (Polynomial B) (![m01, m11] k)) =
        (fun k : Fin 2 => algebraMap B (Polynomial B) (if k = 0 then m00 else m10) +
          Polynomial.X * algebraMap B (Polynomial B) (if k = 0 then m01 else m11)) := by
      funext k
      fin_cases k <;> simp
    rw [hfun]
    exact (span_cols m00 m01 m10 m11 (by simpa [detM] using hunit)).1
  have hcoord1 : Ideal.span (Set.range fun k : Fin 2 =>
      algebraMap B (Polynomial B) (![m01, m11] k) +
        Polynomial.X * algebraMap B (Polynomial B) (![m00, m10] k)) = ⊤ := by
    have hfun : (fun k : Fin 2 => algebraMap B (Polynomial B) (![m01, m11] k) +
        Polynomial.X * algebraMap B (Polynomial B) (![m00, m10] k)) =
        (fun k : Fin 2 => algebraMap B (Polynomial B) (if k = 0 then m01 else m11) +
          Polynomial.X * algebraMap B (Polynomial B) (if k = 0 then m00 else m10)) := by
      funext k
      fin_cases k <;> simp
    rw [hfun]
    exact (span_cols m00 m01 m10 m11 (by simpa [detM] using hunit)).2
  obtain ⟨h, hh⟩ := HodgeAtoms.lineMap_exists (R := A₂) (A := B) (ι := Fin 2)
    ![m00, m10] ![m01, m11] hcoord0 hcoord1
  have hw_of_span : ∀ (C : Type) [CommRing C] [Algebra B C] (v : Fin 2 → C)
      (hv : Ideal.span (Set.range v) = ⊤),
      Ideal.span (Set.range fun k : Fin 2 =>
        v 0 * algebraMap B C (![m00, m10] k) +
          v 1 * algebraMap B C (![m01, m11] k)) = ⊤ := by
    intro C _ _ v hv
    let w : Fin 2 → C := fun k =>
      v 0 * algebraMap B C (![m00, m10] k) + v 1 * algebraMap B C (![m01, m11] k)
    have e0 : w 0 = v 0 * algebraMap B C m00 + v 1 * algebraMap B C m01 := by simp [w]
    have e1 : w 1 = v 0 * algebraMap B C m10 + v 1 * algebraMap B C m11 := by simp [w]
    have hw0 : w 0 ∈ Ideal.span (Set.range w) := Ideal.subset_span ⟨0, rfl⟩
    have hw1 : w 1 ∈ Ideal.span (Set.range w) := Ideal.subset_span ⟨1, rfl⟩
    have hv0eq : v 0 = algebraMap B C n00 * w 0 + algebraMap B C n01 * w 1 := by
      calc
        v 0 = v 0 * (algebraMap B C n00 * algebraMap B C m00 +
                algebraMap B C n01 * algebraMap B C m10) +
              v 1 * (algebraMap B C n00 * algebraMap B C m01 +
                algebraMap B C n01 * algebraMap B C m11) := by
              have hA : algebraMap B C n00 * algebraMap B C m00 +
                  algebraMap B C n01 * algebraMap B C m10 = 1 := by
                rw [← map_mul, ← map_mul, ← map_add]
                rw [show n00 * m00 + n01 * m10 = m00 * n00 + m10 * n01 from by ring,
                  hm1, map_one]
              have hB : algebraMap B C n00 * algebraMap B C m01 +
                  algebraMap B C n01 * algebraMap B C m11 = 0 := by
                rw [← map_mul, ← map_mul, ← map_add]
                rw [show n00 * m01 + n01 * m11 = m01 * n00 + m11 * n01 from by ring,
                  hm3, map_zero]
              rw [hA, hB, mul_one, mul_zero, add_zero]
        _ = algebraMap B C n00 * (v 0 * algebraMap B C m00 +
              v 1 * algebraMap B C m01) +
            algebraMap B C n01 * (v 0 * algebraMap B C m10 +
              v 1 * algebraMap B C m11) := by ring
        _ = algebraMap B C n00 * w 0 + algebraMap B C n01 * w 1 := by rw [e0, e1]
    have hv1eq : v 1 = algebraMap B C n10 * w 0 + algebraMap B C n11 * w 1 := by
      calc
        v 1 = v 0 * (algebraMap B C n10 * algebraMap B C m00 +
                algebraMap B C n11 * algebraMap B C m10) +
              v 1 * (algebraMap B C n10 * algebraMap B C m01 +
                algebraMap B C n11 * algebraMap B C m11) := by
              have hA : algebraMap B C n10 * algebraMap B C m00 +
                  algebraMap B C n11 * algebraMap B C m10 = 0 := by
                rw [← map_mul, ← map_mul, ← map_add]
                rw [show n10 * m00 + n11 * m10 = m00 * n10 + m10 * n11 from by ring,
                  hm2, map_zero]
              have hB : algebraMap B C n10 * algebraMap B C m01 +
                  algebraMap B C n11 * algebraMap B C m11 = 1 := by
                rw [← map_mul, ← map_mul, ← map_add]
                rw [show n10 * m01 + n11 * m11 = m01 * n10 + m11 * n11 from by ring,
                  hm4, map_one]
              rw [hA, hB, mul_zero, mul_one, zero_add]
        _ = algebraMap B C n10 * (v 0 * algebraMap B C m00 +
              v 1 * algebraMap B C m01) +
            algebraMap B C n11 * (v 0 * algebraMap B C m10 +
              v 1 * algebraMap B C m11) := by ring
        _ = algebraMap B C n10 * w 0 + algebraMap B C n11 * w 1 := by rw [e0, e1]
    have hv0_mem : v 0 ∈ Ideal.span (Set.range w) := by
      rw [hv0eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw0) (Ideal.mul_mem_left _ _ hw1)
    have hv1_mem : v 1 ∈ Ideal.span (Set.range w) := by
      rw [hv1eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw0) (Ideal.mul_mem_left _ _ hw1)
    show Ideal.span (Set.range w) = ⊤
    apply top_unique
    rw [← hv]
    apply Ideal.span_le.mpr
    rintro x ⟨k, rfl⟩
    fin_cases k
    · exact hv0_mem
    · exact hv1_mem
  have hbase : h ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂)) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of B)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A₂ B)) := by
    refine p1_hom_ext_point
      (h ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂)))
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of B)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A₂ B))) ?_
    intro C _ _ v hv
    letI : Algebra ℂ C := ((algebraMap B C).comp (algebraMap ℂ B)).toAlgebra
    letI : Algebra A₂ C := ((algebraMap B C).comp (algebraMap A₂ B)).toAlgebra
    have hAlgℂC : ∀ c : ℂ, algebraMap ℂ C c = algebraMap B C (algebraMap ℂ B c) := by
      intro c
      exact congrFun (congrArg DFunLike.coe (RingHom.algebraMap_toAlgebra
        (R := ℂ) (S := C) (i := (algebraMap B C).comp (algebraMap ℂ B)))) c
    have hAlgA₂C : ∀ a : A₂,
        algebraMap A₂ C a = algebraMap B C (algebraMap A₂ B a) := by
      intro a
      exact congrFun (congrArg DFunLike.coe (RingHom.algebraMap_toAlgebra
        (R := A₂) (S := C) (i := (algebraMap B C).comp (algebraMap A₂ B)))) a
    haveI : IsScalarTower A₂ B C := by
      apply IsScalarTower.of_algebraMap_eq
      intro a
      exact (hAlgA₂C a).symm
    haveI : IsScalarTower ℂ B C := by
      apply IsScalarTower.of_algebraMap_eq
      intro c
      exact (hAlgℂC c).symm
    haveI : IsScalarTower ℂ A₂ C := by
      apply IsScalarTower.of_algebraMap_eq
      intro c
      rw [hAlgℂC c, hAlgA₂C (algebraMap ℂ A₂ c)]
      congr 1
      exact IsScalarTower.algebraMap_apply ℂ A₂ B c
    let w : Fin 2 → C := fun k =>
      v 0 * algebraMap B C (![m00, m10] k) + v 1 * algebraMap B C (![m01, m11] k)
    have hw : Ideal.span (Set.range w) = ⊤ := by
      simpa only [w] using hw_of_span C v hv
    have hpoint := hh C v hv hw
    change projectiveCoordinatePoint (R := B) v hv ≫
      (h ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂))) =
      projectiveCoordinatePoint (R := B) v hv ≫
        (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of B)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A₂ B)))
    calc
      projectiveCoordinatePoint (R := B) v hv ≫
          (h ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂)))
          = (projectiveCoordinatePoint (R := B) v hv ≫ h) ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂)) := by
              rw [Category.assoc]
      _ = projectiveCoordinatePoint (R := A₂) w hw ≫
            ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₂)) := by
            rw [hpoint]
      _ = Spec.map (CommRingCat.ofHom (algebraMap A₂ C)) :=
            projectiveCoordinatePoint_toBase (R := A₂) w hw
      _ = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A₂ B)) := by
            rw [← Spec.map_comp]
            congr 1
      _ = (projectiveCoordinatePoint (R := B) v hv ≫
            ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of B))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A₂ B)) := by
            rw [projectiveCoordinatePoint_toBase (R := B) v hv]
      _ = projectiveCoordinatePoint (R := B) v hv ≫
            (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of B)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A₂ B))) := by
            rw [Category.assoc]
  refine ⟨h, hbase, ?_⟩
  refine p1_hom_ext_point
    (h ≫ l₂)
    ((projectiveLineBaseChangeIso (A := A₁) (K := B)).inv ≫
      pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) ≫ l₁) ?_
  intro C _ _ v hv
  letI : Algebra ℂ C := ((algebraMap B C).comp (algebraMap ℂ B)).toAlgebra
  letI : Algebra A₁ C := ((algebraMap B C).comp (algebraMap A₁ B)).toAlgebra
  letI : Algebra A₂ C := ((algebraMap B C).comp (algebraMap A₂ B)).toAlgebra
  have hAlgℂC : ∀ c : ℂ, algebraMap ℂ C c = algebraMap B C (algebraMap ℂ B c) := by
    intro c
    exact congrFun (congrArg DFunLike.coe (RingHom.algebraMap_toAlgebra
      (R := ℂ) (S := C) (i := (algebraMap B C).comp (algebraMap ℂ B)))) c
  have hAlgA₁C : ∀ a : A₁,
      algebraMap A₁ C a = algebraMap B C (algebraMap A₁ B a) := by
    intro a
    exact congrFun (congrArg DFunLike.coe (RingHom.algebraMap_toAlgebra
      (R := A₁) (S := C) (i := (algebraMap B C).comp (algebraMap A₁ B)))) a
  have hAlgA₂C : ∀ a : A₂,
      algebraMap A₂ C a = algebraMap B C (algebraMap A₂ B a) := by
    intro a
    exact congrFun (congrArg DFunLike.coe (RingHom.algebraMap_toAlgebra
      (R := A₂) (S := C) (i := (algebraMap B C).comp (algebraMap A₂ B)))) a
  haveI : IsScalarTower ℂ B C := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    exact (hAlgℂC c).symm
  haveI : IsScalarTower A₁ B C := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (hAlgA₁C a).symm
  haveI : IsScalarTower A₂ B C := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (hAlgA₂C a).symm
  haveI : IsScalarTower ℂ A₁ C := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [hAlgℂC c, hAlgA₁C (algebraMap ℂ A₁ c)]
    congr 1
    exact IsScalarTower.algebraMap_apply ℂ A₁ B c
  haveI : IsScalarTower ℂ A₂ C := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [hAlgℂC c, hAlgA₂C (algebraMap ℂ A₂ c)]
    congr 1
    exact IsScalarTower.algebraMap_apply ℂ A₂ B c
  let w : Fin 2 → C := fun k =>
    v 0 * algebraMap B C (![m00, m10] k) + v 1 * algebraMap B C (![m01, m11] k)
  have hw : Ideal.span (Set.range w) = ⊤ := by
    simpa only [w] using hw_of_span C v hv
  have hpoint := hh C v hv hw
  let iso₁ := projectiveLineBaseChangeIso (A := A₁) (K := B)
  have hcomm₁ : projectiveCoordinatePoint (R := A₁) v hv ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A₁ B)) := by
    rw [projectiveCoordinatePoint_toBase (R := A₁) v hv, ← Spec.map_comp]
    congr 1
  let c₁ : Spec (CommRingCat.of C) ⟶
      pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) :=
    pullback.lift (projectiveCoordinatePoint (R := A₁) v hv)
      (Spec.map (CommRingCat.ofHom (algebraMap B C))) hcomm₁
  have hc₁_fst : c₁ ≫ pullback.fst (ProjectiveSpace.toBase (Fin 2)
      (Spec (CommRingCat.of A₁))) (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) =
      projectiveCoordinatePoint (R := A₁) v hv :=
    pullback.lift_fst _ _ _
  have hc₁_snd : c₁ ≫ pullback.snd (ProjectiveSpace.toBase (Fin 2)
      (Spec (CommRingCat.of A₁))) (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) :=
    pullback.lift_snd _ _ _
  have hc₁_point : c₁ ≫ iso₁.hom = projectiveCoordinatePoint (R := B) v hv :=
    HodgeAtoms.projectiveCoordinatePoint_baseChange_lift (A := A₁) (K := B) (B := C)
      v hv c₁ hc₁_fst hc₁_snd
  have hc₁_eq : c₁ = projectiveCoordinatePoint (R := B) v hv ≫ iso₁.inv := by
    calc
      c₁ = c₁ ≫ 𝟙 (pullback (ProjectiveSpace.toBase (Fin 2)
            (Spec (CommRingCat.of A₁))) (Spec.map (CommRingCat.ofHom (algebraMap A₁ B)))) := by
            rw [Category.comp_id]
      _ = c₁ ≫ (iso₁.hom ≫ iso₁.inv) := by rw [iso₁.hom_inv_id]
      _ = (c₁ ≫ iso₁.hom) ≫ iso₁.inv := by rw [Category.assoc]
      _ = projectiveCoordinatePoint (R := B) v hv ≫ iso₁.inv := by rw [hc₁_point]
  have hpt_fst₁ : (projectiveCoordinatePoint (R := B) v hv ≫ iso₁.inv) ≫
      pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) =
      projectiveCoordinatePoint (R := A₁) v hv := by
    rw [← hc₁_eq]
    exact hc₁_fst
  have hw₁ : Ideal.span (Set.range fun k : Fin 6 =>
      v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)) = ⊤ := by
    let u : Fin 6 → C := fun k =>
      v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)
    have hu_i : u i₁ = v 0 := by simp [u, hai₁, hbi₁]
    have hu_j : u j₁ = v 1 := by simp [u, haj₁, hbj₁]
    have hspan_u : Ideal.span (Set.range u) = ⊤ := by
      apply top_unique
      rw [← hv]
      apply Ideal.span_le.mpr
      rintro x ⟨k, rfl⟩
      fin_cases k
      · change v 0 ∈ Ideal.span (Set.range u)
        rw [← hu_i]
        exact Ideal.subset_span ⟨i₁, rfl⟩
      · change v 1 ∈ Ideal.span (Set.range u)
        rw [← hu_j]
        exact Ideal.subset_span ⟨j₁, rfl⟩
    exact hspan_u
  have hright_point :
      projectiveCoordinatePoint (R := B) v hv ≫
        ((projectiveLineBaseChangeIso (A := A₁) (K := B)).inv ≫
          pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
            (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) ≫ l₁) =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)) hw₁ := by
    have hstep : projectiveCoordinatePoint (R := B) v hv ≫
        (iso₁.inv ≫ pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) ≫ l₁) =
        ((projectiveCoordinatePoint (R := B) v hv ≫ iso₁.inv) ≫
          pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
            (Spec.map (CommRingCat.ofHom (algebraMap A₁ B)))) ≫ l₁ := by
      simp only [Category.assoc]
    rw [hstep, hpt_fst₁]
    exact hl₁ C v hv hw₁
  have hw₂ : Ideal.span (Set.range fun k : Fin 6 =>
      w 0 * algebraMap A₂ C (a₂ k) + w 1 * algebraMap A₂ C (b₂ k)) = ⊤ := by
    let u : Fin 6 → C := fun k =>
      w 0 * algebraMap A₂ C (a₂ k) + w 1 * algebraMap A₂ C (b₂ k)
    have hu_i : u i₂ = w 0 := by simp [u, hai₂, hbi₂]
    have hu_j : u j₂ = w 1 := by simp [u, haj₂, hbj₂]
    have hspan_u : Ideal.span (Set.range u) = ⊤ := by
      apply top_unique
      rw [← hw]
      apply Ideal.span_le.mpr
      rintro x ⟨k, rfl⟩
      fin_cases k
      · change w 0 ∈ Ideal.span (Set.range u)
        rw [← hu_i]
        exact Ideal.subset_span ⟨i₂, rfl⟩
      · change w 1 ∈ Ideal.span (Set.range u)
        rw [← hu_j]
        exact Ideal.subset_span ⟨j₂, rfl⟩
    exact hspan_u
  have hcoord_eq : (fun k : Fin 6 =>
      w 0 * algebraMap A₂ C (a₂ k) + w 1 * algebraMap A₂ C (b₂ k)) =
      (fun k : Fin 6 =>
        v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)) := by
    funext k
    have hm1C : algebraMap B C m00 * algebraMap B C n00 +
        algebraMap B C m10 * algebraMap B C n01 = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hm1, map_one]
    have hm2C : algebraMap B C m00 * algebraMap B C n10 +
        algebraMap B C m10 * algebraMap B C n11 = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, hm2, map_zero]
    have hm3C : algebraMap B C m01 * algebraMap B C n00 +
        algebraMap B C m11 * algebraMap B C n01 = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, hm3, map_zero]
    have hm4C : algebraMap B C m01 * algebraMap B C n10 +
        algebraMap B C m11 * algebraMap B C n11 = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hm4, map_one]
    have ha2C : algebraMap B C (a₂B k) =
        algebraMap B C n00 * algebraMap B C (a₁B k) +
          algebraMap B C n10 * algebraMap B C (b₁B k) := by
      have h := congrArg (algebraMap B C) (ha₂B_basis k)
      rw [show a₂B k = n00 * a₁B k + n10 * b₁B k by simpa [n00, n10] using ha₂B_basis k]
      simp only [map_add, map_mul]
    have hb2C : algebraMap B C (b₂B k) =
        algebraMap B C n01 * algebraMap B C (a₁B k) +
          algebraMap B C n11 * algebraMap B C (b₁B k) := by
      rw [show b₂B k = n01 * a₁B k + n11 * b₁B k by simpa [n01, n11] using hb₂B_basis k]
      simp only [map_add, map_mul]
    have hw0def : w 0 =
        v 0 * algebraMap B C m00 + v 1 * algebraMap B C m01 := by simp [w]
    have hw1def : w 1 =
        v 0 * algebraMap B C m10 + v 1 * algebraMap B C m11 := by simp [w]
    change w 0 * algebraMap A₂ C (a₂ k) + w 1 * algebraMap A₂ C (b₂ k) =
      v 0 * algebraMap A₁ C (a₁ k) + v 1 * algebraMap A₁ C (b₁ k)
    rw [show algebraMap A₂ C (a₂ k) = algebraMap B C (a₂B k) from hAlgA₂C (a₂ k),
      show algebraMap A₂ C (b₂ k) = algebraMap B C (b₂B k) from hAlgA₂C (b₂ k),
      show algebraMap A₁ C (a₁ k) = algebraMap B C (a₁B k) from hAlgA₁C (a₁ k),
      show algebraMap A₁ C (b₁ k) = algebraMap B C (b₁B k) from hAlgA₁C (b₁ k),
      hw0def, hw1def, ha2C, hb2C]
    calc
      (v 0 * algebraMap B C m00 + v 1 * algebraMap B C m01) *
          (algebraMap B C n00 * algebraMap B C (a₁B k) +
            algebraMap B C n10 * algebraMap B C (b₁B k)) +
        (v 0 * algebraMap B C m10 + v 1 * algebraMap B C m11) *
          (algebraMap B C n01 * algebraMap B C (a₁B k) +
            algebraMap B C n11 * algebraMap B C (b₁B k))
          = v 0 * (algebraMap B C m00 * algebraMap B C n00 +
                algebraMap B C m10 * algebraMap B C n01) *
                algebraMap B C (a₁B k) +
              v 1 * (algebraMap B C m01 * algebraMap B C n00 +
                algebraMap B C m11 * algebraMap B C n01) *
                algebraMap B C (a₁B k) +
              v 0 * (algebraMap B C m00 * algebraMap B C n10 +
                algebraMap B C m10 * algebraMap B C n11) *
                algebraMap B C (b₁B k) +
              v 1 * (algebraMap B C m01 * algebraMap B C n10 +
                algebraMap B C m11 * algebraMap B C n11) *
                algebraMap B C (b₁B k) := by ring
      _ = v 0 * algebraMap B C (a₁B k) + v 1 * algebraMap B C (b₁B k) := by
            rw [hm1C, hm3C, hm2C, hm4C]
            ring
  change projectiveCoordinatePoint (R := B) v hv ≫ (h ≫ l₂) =
    projectiveCoordinatePoint (R := B) v hv ≫
      ((projectiveLineBaseChangeIso (A := A₁) (K := B)).inv ≫
        pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) ≫ l₁)
  calc
    projectiveCoordinatePoint (R := B) v hv ≫ (h ≫ l₂)
        = (projectiveCoordinatePoint (R := B) v hv ≫ h) ≫ l₂ :=
          (Category.assoc _ _ _).symm
    _ = projectiveCoordinatePoint (R := A₂) w hw ≫ l₂ := by rw [hpoint]
    _ = projectiveCoordinatePoint (R := ℂ)
          (fun k => w 0 * algebraMap A₂ C (a₂ k) +
            w 1 * algebraMap A₂ C (b₂ k)) hw₂ :=
          hl₂ C w hw hw₂
    _ = projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap A₁ C (a₁ k) +
            v 1 * algebraMap A₁ C (b₁ k)) hw₁ :=
          projectiveCoordinatePoint_congr _ _ hw₂ hw₁ hcoord_eq
    _ = projectiveCoordinatePoint (R := B) v hv ≫
          ((projectiveLineBaseChangeIso (A := A₁) (K := B)).inv ≫
            pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A₁)))
              (Spec.map (CommRingCat.ofHom (algebraMap A₁ B))) ≫ l₁) :=
          hright_point.symm

end HodgeAtoms

