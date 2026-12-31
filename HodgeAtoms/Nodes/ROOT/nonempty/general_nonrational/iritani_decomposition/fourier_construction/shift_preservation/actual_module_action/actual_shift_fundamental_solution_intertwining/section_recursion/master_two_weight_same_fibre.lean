module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_row
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_embedding

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => (Over.mk (ProjectiveSpace.toBase (Fin 2) S) : Over S)
local notation "Pr[" n "]" => (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) S) : Over S)
local notation "bd[" X "," I "]" => masterBlowupBlowdown X I

/-- The homogeneous coordinates of a map from a connected scheme to projective space, if at each
point only coordinates of one of two kinds are nonzero, are of the same kind at any two points. -/
theorem masterTwoWeight_connected_weight {C : Over S} [LocallyOfFiniteType C.hom]
    [PreconnectedSpace C.left] {d : ℕ} (Ψ : C ⟶ Pr[d]) (ε : Fin (d + 1) → Fin 2)
    (u : ComplexPoint C → CoordinateSpace d) (hu : ∀ z, u z ≠ 0)
    (hΨ : ∀ z, Point.map Ψ z = vectorToComplexPoint (u z) (hu z))
    (hone : ∀ z k l, u z k ≠ 0 → u z l ≠ 0 → ε k = ε l) (p q : ComplexPoint C) :
    ∃ β : Fin 2, ∀ k, ε k ≠ β → u p k = 0 ∧ u q k = 0 := by
  have hft : LocallyOfFiniteType (Pr[d]).hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin (d + 1)) S))
  obtain ⟨U, -, hU, -⟩ := masterTwoWeight_exists_charts (𝟙 Pr[d])
  let O : Fin 2 → C.left.Opens := fun β => ⨆ k : {k // ε k = β}, Ψ.left ⁻¹ᵁ (U k.1).1
  have hO : ∀ β (z : ComplexPoint C), z.underlying ∈ O β ↔ ∃ k, ε k = β ∧ u z k ≠ 0 := by
    intro β z
    have h1 : ∀ k, z.underlying ∈ Ψ.left ⁻¹ᵁ (U k).1 ↔ u z k ≠ 0 := fun k =>
      hU (Point.map Ψ z) (u z) (hu z) ((Category.comp_id _).trans (hΨ z)) k
    refine TopologicalSpace.Opens.mem_iSup.trans ⟨?_, ?_⟩
    · rintro ⟨⟨k, hk⟩, hz⟩
      exact ⟨k, hk, (h1 k).mp hz⟩
    · rintro ⟨k, hk, hz⟩
      exact ⟨⟨k, hk⟩, (h1 k).mpr hz⟩
  have hnz : ∀ z, ∃ k, u z k ≠ 0 := fun z => by
    by_contra hc
    exact hu z (funext fun i => by simpa using not_exists.mp hc i)
  obtain ⟨k, hk⟩ := hnz p
  refine ⟨ε k, fun l hl => ⟨by_contra fun h => hl (hone p l k h hk), by_contra fun h => ?_⟩⟩
  have hcov : O (ε k) ⊔ O (ε l) = ⊤ := masterTwoWeight_opens_ext fun z => by
    refine iff_of_true ?_ trivial
    obtain ⟨j, hj⟩ := hnz z
    have h2 : ε j = ε k ∨ ε j = ε l := by omega
    rcases h2 with h2 | h2
    · exact Or.inl ((hO _ z).mpr ⟨j, h2, hj⟩)
    · exact Or.inr ((hO _ z).mpr ⟨j, h2, hj⟩)
  obtain ⟨r, -, hr⟩ := isPreconnected_univ (α := C.left) (O (ε k)) (O (ε l)) (O (ε k)).isOpen
    (O (ε l)).isOpen (fun r _ => by
      have h3 : r ∈ O (ε k) ⊔ O (ε l) := by rw [hcov]; trivial
      exact h3)
    ⟨p.underlying, trivial, (hO _ p).mpr ⟨k, rfl, hk⟩⟩
    ⟨q.underlying, trivial, (hO _ q).mpr ⟨l, rfl, h⟩⟩
  obtain ⟨z, hz⟩ := masterTwoWeight_exists_point_mem (O (ε k) ⊓ O (ε l)) ⟨r, hr⟩
  obtain ⟨a, ha, ha'⟩ := (hO _ z).mp hz.1
  obtain ⟨b, hb, hb'⟩ := (hO _ z).mp hz.2
  exact hl (hb.symm.trans ((hone z b a hb' ha').trans ha))

/-- A map from the master blowup to projective space, equivariant with weights in
`{-1, 0, 1}`, whose first coordinate separates a point `w` from a point `x` with the same
blowdown and whose coordinates of nonzero weight vanish on two given points of a connected fixed
subscheme containing `x`. -/
theorem masterTwoWeight_same_fibre (X : Over S) [LocallyOfFiniteType X.hom]
    [IsReduced X.left] {n : ℕ} (i : X ⟶ Pr[n]) [IsClosedImmersion i.left]
    (I : X.left.IdealSheafData) [IsIntegral (masterBlowup X I).left]
    [LocallyOfFiniteType (masterBlowup X I).hom]
    [MulAction ℂˣ (ComplexPoint (masterBlowup X I))]
    (act : ℂˣ → (masterBlowup X I ⟶ masterBlowup X I))
    (hact : ∀ t z, Point.map (act t) z = t • z)
    (hfst : ∀ (t : ℂˣ) (z : ComplexPoint (masterBlowup X I)),
      Point.map (fst X PL) (Point.map bd[X,I] (t • z)) =
        Point.map (fst X PL) (Point.map bd[X,I] z))
    (hsnd : ∀ (t : ℂˣ) (z : ComplexPoint (masterBlowup X I)),
      ∃ (v v' : CoordinateSpace 1) (hv : v ≠ 0) (hv' : v' ≠ 0),
        Point.map (snd X PL) (Point.map bd[X,I] z) = vectorToComplexPoint v hv ∧
        Point.map (snd X PL) (Point.map bd[X,I] (t • z)) = vectorToComplexPoint v' hv' ∧
        ∀ k, v' k = ((t ^ (k.val : ℤ) : ℂˣ) : ℂ) * v k)
    {C : Over S} [LocallyOfFiniteType C.hom] [PreconnectedSpace C.left]
    (c : C ⟶ masterBlowup X I)
    (hfix : ∀ (t : ℂˣ) (r : ComplexPoint C), t • Point.map c r = Point.map c r)
    (p q : ComplexPoint C) (w : ComplexPoint (masterBlowup X I)) (hw : w ≠ Point.map c p)
    (hbd : Point.map bd[X,I] w = Point.map bd[X,I] (Point.map c p)) :
    ∃ (d : ℕ) (emb : masterBlowup X I ⟶ Pr[d]) (b : Fin (d + 1) → ℤ)
      (u : ComplexPoint (masterBlowup X I) → CoordinateSpace d) (hu : ∀ z, u z ≠ 0),
      (∀ z, Point.map emb z = vectorToComplexPoint (u z) (hu z)) ∧
      (∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
        u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i) ∧
      (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧
      (∀ i, b i ≠ 0 → u (Point.map c p) i = 0 ∧ u (Point.map c q) i = 0) ∧
      u w 0 ≠ 0 ∧ u (Point.map c p) 0 = 0 := by
  obtain ⟨d, ε, Φ, u, hu, hΦ, heq, hsep⟩ := masterTwoWeight_exists_equivariant X i I act
    (fun t z => by rw [hact, hfst]) (fun t z => by rw [hact]; exact hsnd t z)
  simp only [hact] at heq
  obtain ⟨β, hβ⟩ := masterTwoWeight_connected_weight (c ≫ Φ) ε (fun r => u (Point.map c r))
    (fun r => hu _) (fun r => (show Point.map (c ≫ Φ) r = Point.map Φ (Point.map c r) by
      simp only [Point.map, Category.assoc]).trans (hΦ _)) (fun r k l hk hl => by
      let t : ℂˣ := Units.mk0 2 two_ne_zero
      obtain ⟨a, ha⟩ := heq t (Point.map c r)
      rw [hfix] at ha
      have h1 : ∀ m, u (Point.map c r) m ≠ 0 → (a : ℂ) * ((t ^ ((ε m).val : ℤ) : ℂˣ) : ℂ) = 1 :=
        fun m hm => mul_right_cancel₀ hm ((ha m).symm.trans (one_mul _).symm)
      have h2 := mul_left_cancel₀ a.ne_zero ((h1 k hk).trans (h1 l hl).symm)
      have h3 : ∀ m : Fin 2, ((t ^ (m.val : ℤ) : ℂˣ) : ℂ) = if m = 0 then 1 else 2 := by
        intro m
        fin_cases m <;> simp [t]
      rw [h3, h3] at h2
      split_ifs at h2 with h4 h5 h5
      · exact h4.trans h5.symm
      · norm_num at h2
      · norm_num at h2
      · omega) p q
  refine ⟨d, ?_⟩
  refine masterTwoWeight_separate Φ u hu hΦ (fun k => ((ε k).val : ℤ) - (β.val : ℤ))
    (fun k => ?_) (fun t z => ?_) _ _ w (fun k hk => hβ k fun h => hk (by rw [h, sub_self]))
    (fun h => hw (hsep _ _ hbd h))
  · have h1 := (ε k).isLt
    have h2 := β.isLt
    constructor <;> omega
  · obtain ⟨a, ha⟩ := heq t z
    refine ⟨a * t ^ (β.val : ℤ), fun k => ?_⟩
    rw [ha k, zpow_sub]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    have h1 := (t ^ (β.val : ℤ)).ne_zero
    field_simp

end HodgeAtoms
