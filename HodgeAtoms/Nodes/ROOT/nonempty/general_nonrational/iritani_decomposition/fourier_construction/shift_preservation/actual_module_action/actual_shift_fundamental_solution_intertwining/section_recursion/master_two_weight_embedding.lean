module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_projlin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_row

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

/-- The master blowup of a closed subscheme of projective space has a map to a projective space
which is given by finitely many expressions on the product, linear in the coordinates of the line
wherever they do not all vanish, and which separates the points with the same blowdown. -/
theorem masterTwoWeight_blowdown_exists_coordinates (X : Over S) [LocallyOfFiniteType X.hom]
    [IsReduced X.left] {n : ℕ} (i : X ⟶ Pr[n]) [IsClosedImmersion i.left]
    (I : X.left.IdealSheafData) [IsIntegral (masterBlowup X I).left]
    (y : ComplexPoint (X ⊗ PL) → CoordinateSpace 1) (hy : ∀ p, y p ≠ 0)
    (hyp : ∀ p, Point.map (snd X PL) p = vectorToComplexPoint (y p) (hy p)) :
    ∃ (d : ℕ) (ε : Fin (d + 1) → Fin 2) (E : ComplexPoint X → CoordinateSpace d)
      (Φ : masterBlowup X I ⟶ Pr[d]),
      (∀ z (hz : (fun k => E (Point.map (fst X PL) (Point.map bd[X,I] z)) k *
          y (Point.map bd[X,I] z) (ε k)) ≠ 0), Point.map Φ z = vectorToComplexPoint _ hz) ∧
      (∀ z w, Point.map bd[X,I] z = Point.map bd[X,I] w → Point.map Φ z = Point.map Φ w →
        z = w) ∧
      ∃ O : (masterBlowup X I).left.Opens, (O : Set (masterBlowup X I).left).Nonempty ∧
        ∀ z, z.underlying ∈ O → (fun k => E (Point.map (fst X PL) (Point.map bd[X,I] z)) k *
          y (Point.map bd[X,I] z) (ε k)) ≠ 0 := by
  have : LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
  have : LocallyOfFiniteType (X ⊗ PL).hom := by
    have h1 : (X ⊗ PL).hom = pullback.fst X.hom (PL).hom ≫ X.hom := rfl
    have h2 : LocallyOfFiniteType (PL).hom :=
      inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
    rw [h1]
    infer_instance
  have : IsIntegral (masterBlowupCentre X I).blowUp :=
    masterBlowup_left X I ▸ inferInstanceAs (IsIntegral (masterBlowup X I).left)
  obtain ⟨m, F, G, hFG⟩ := masterTwoWeight_centre_exists_coordinates X i I
  let e : Fin (m + n + 1) ≃ Fin m ⊕ Fin (n + 1) :=
    (finCongr (Nat.add_assoc m n 1)).trans finSumFinEquiv.symm
  let ε : Fin (m + n + 1) → Fin 2 := fun k => Sum.elim (fun _ => 0) (fun _ => 1) (e k)
  let E : ComplexPoint X → CoordinateSpace (m + n) := fun p k => Sum.elim (F p) (G p) (e k)
  obtain ⟨Φ, h1, h2, h3⟩ := masterTwoWeight_blowUp_exists_coordinates (masterBlowupCentre X I)
    (fun q k => E (Point.map (fst X PL) q) k * y q (ε k)) (fun q => by
      obtain ⟨U, h, hq, hJ, hp⟩ := hFG q
      refine ⟨U, h ∘ e, hq, ?_, fun p hpU => ?_⟩
      · rw [hJ, e.surjective.range_comp]
      · obtain ⟨c, hc, hc0, hc1⟩ := hp p hpU (y p) (hy p) (hyp p)
        refine ⟨c, hc, fun k => ?_⟩
        rcases hk : e k with j | j
        · simpa [E, ε, hk] using hc0 j
        · simpa [E, ε, hk] using hc1 j)
  let j := masterBlowupIso X I
  have hj : ∀ z : ComplexPoint (masterBlowup X I), Point.map (Over.homMk (masterBlowupCentre X I).blowUpπ rfl)
      (Point.map j.hom z) = Point.map bd[X,I] z := fun z => by
    have h4 := congrArg (fun f => Point.map f z) (masterBlowupIso_hom_comp_blowdown X I)
    simpa only [Point.map, Category.assoc] using h4
  have hΦ : ∀ z, Point.map (j.hom ≫ Φ) z = Point.map Φ (Point.map j.hom z) := fun z => by
    simp only [Point.map, Category.assoc]
  obtain ⟨O, hO, hO'⟩ := h3
  refine ⟨m + n, ε, E, j.hom ≫ Φ, fun z hz => ?_, fun z w hzw hzw' => ?_,
    j.hom.left ⁻¹ᵁ O, ?_, fun z hz => ?_⟩
  · have h5 := h1 (Point.map j.hom z) (by rw [hj]; exact hz)
    rw [hΦ, h5]
    simp only [hj]
  · rw [hΦ, hΦ] at hzw'
    have h5 := h2 _ _ (by rw [hj, hj]; exact hzw) hzw'
    exact (cancel_mono j.hom).mp h5
  · obtain ⟨o, ho⟩ := hO
    refine ⟨j.inv.left o, ?_⟩
    change j.hom.left (j.inv.left o) ∈ O
    have h6 : j.inv.left ≫ j.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, j.inv_hom_id, Over.id_left]
    rw [← Scheme.Hom.comp_apply, h6]
    exact ho
  · have h5 := hO' (Point.map j.hom z) hz
    rw [hj] at h5
    exact h5

/-- The master blowup of a closed subscheme of projective space has a map to projective space
which is equivariant with weights zero and one for every family of automorphisms lifting the
scaling of the projective line, and which separates points with the same blowdown. -/
theorem masterTwoWeight_exists_equivariant (X : Over S) [LocallyOfFiniteType X.hom]
    [IsReduced X.left] {n : ℕ} (i : X ⟶ Pr[n]) [IsClosedImmersion i.left]
    (I : X.left.IdealSheafData) [IsIntegral (masterBlowup X I).left]
    [LocallyOfFiniteType (masterBlowup X I).hom]
    (act : ℂˣ → (masterBlowup X I ⟶ masterBlowup X I))
    (hfst : ∀ t z, Point.map (fst X PL) (Point.map bd[X,I] (Point.map (act t) z)) =
      Point.map (fst X PL) (Point.map bd[X,I] z))
    (hsnd : ∀ (t : ℂˣ) z, ∃ (v v' : CoordinateSpace 1) (hv : v ≠ 0) (hv' : v' ≠ 0),
      Point.map (snd X PL) (Point.map bd[X,I] z) = vectorToComplexPoint v hv ∧
      Point.map (snd X PL) (Point.map bd[X,I] (Point.map (act t) z)) = vectorToComplexPoint v' hv' ∧
      ∀ k, v' k = ((t ^ (k.val : ℤ) : ℂˣ) : ℂ) * v k) :
    ∃ (d : ℕ) (ε : Fin (d + 1) → Fin 2) (Φ : masterBlowup X I ⟶ Pr[d])
      (u : ComplexPoint (masterBlowup X I) → CoordinateSpace d) (hu : ∀ z, u z ≠ 0),
      (∀ z, Point.map Φ z = vectorToComplexPoint (u z) (hu z)) ∧
      (∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ k, u (Point.map (act t) z) k =
        (a : ℂ) * ((t ^ ((ε k).val : ℤ) : ℂˣ) : ℂ) * u z k) ∧
      ∀ z w, Point.map bd[X,I] z = Point.map bd[X,I] w → Point.map Φ z = Point.map Φ w →
        z = w := by
  choose y hy hyp using fun p : ComplexPoint (X ⊗ PL) =>
    masterTwoWeight_exists_lift (Point.map (snd X PL) p)
  obtain ⟨d, ε, E, Φ, h1, h2, O, hO, hO'⟩ := masterTwoWeight_blowdown_exists_coordinates X i I y hy
    (fun p => (hyp p).symm)
  choose u hu hup using fun z => masterTwoWeight_exists_lift (Point.map Φ z)
  refine ⟨d, ε, Φ, u, hu, fun z => (hup z).symm, fun t z => ?_, h2⟩
  let w : Fin (d + 1) → ℂ := fun k => ((t ^ ((ε k).val : ℤ) : ℂˣ) : ℂ)
  have hw : ∀ k, w k ≠ 0 := fun k => Units.ne_zero _
  have hsum : ∀ (v : Fin (d + 1) → ℂ) k,
      ∑ j, (if j = k then w k else 0) * v j = w k * v k := fun v k => by simp
  obtain ⟨lin, hN, hlin⟩ := masterTwoWeight_projLin_exists (fun k j => if j = k then w k else 0) (by
    have h3 : (fun v : Fin (d + 1) → ℂ => fun k => ∑ j, (if j = k then w k else 0) * v j) =
        fun v k => w k * v k := funext fun v => funext fun k => hsum v k
    rw [h3]
    refine ⟨fun a b hab => funext fun k => mul_left_cancel₀ (hw k) (congrFun hab k), fun b =>
      ⟨fun k => (w k)⁻¹ * b k, funext fun k => mul_inv_cancel_left₀ (hw k) (b k)⟩⟩)
  have hsep : IsProper (Pr[d]).hom :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin (d + 1)) S))
  have key : act t ≫ Φ = Φ ≫ lin := by
    refine masterTwoWeight_hom_ext _ _ O hO fun z hz => ?_
    have hV := hO' z hz
    obtain ⟨v, v', hv, hv', hp, hp', hvv⟩ := hsnd t z
    obtain ⟨c, hc, hcv⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq (hy _) hv
      ((hyp _).trans hp)
    obtain ⟨c', hc', hcv'⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq hv' (hy _)
      (hp'.symm.trans (hyp _).symm)
    have hy' : ∀ k, y (Point.map bd[X,I] (Point.map (act t) z)) k =
        c' * c * ((t ^ (k.val : ℤ) : ℂˣ) : ℂ) * y (Point.map bd[X,I] z) k := fun k => by
      rw [hcv', Pi.smul_apply, smul_eq_mul, hvv, hcv, Pi.smul_apply, smul_eq_mul]
      ring
    have hprop : ∀ k, E (Point.map (fst X PL) (Point.map bd[X,I] (Point.map (act t) z))) k *
        y (Point.map bd[X,I] (Point.map (act t) z)) (ε k) =
          (c' * c) * (∑ j, (if j = k then w k else 0) *
            (E (Point.map (fst X PL) (Point.map bd[X,I] z)) j *
              y (Point.map bd[X,I] z) (ε j))) := fun k => by
      rw [hsum (fun j => E (Point.map (fst X PL) (Point.map bd[X,I] z)) j *
        y (Point.map bd[X,I] z) (ε j)), hfst, hy']
      ring
    have hV' : (fun k => E (Point.map (fst X PL) (Point.map bd[X,I] (Point.map (act t) z))) k *
        y (Point.map bd[X,I] (Point.map (act t) z)) (ε k)) ≠ 0 := by
      intro h0
      refine hN _ hV (funext fun k => ?_)
      have h5 := (hprop k).symm.trans (congrFun h0 k)
      exact (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hc' hc)
    have h6 : Point.map (act t ≫ Φ) z = Point.map Φ (Point.map (act t) z) := by
      simp only [Point.map, Category.assoc]
    have h7 : Point.map (Φ ≫ lin) z = Point.map lin (Point.map Φ z) := by
      simp only [Point.map, Category.assoc]
    rw [h6, h7, h1 _ hV', h1 _ hV, hlin]
    exact masterTwoWeight_vectorToComplexPoint_eq_of_smul _ _ (c' * c) hprop
  have h3 : Point.map Φ (Point.map (act t) z) = Point.map lin (Point.map Φ z) := by
    have h4 := congrArg (fun f => Point.map f z) key
    simpa only [Point.map, Category.assoc] using h4
  rw [← hup z, hlin, ← hup] at h3
  obtain ⟨a, ha, ha'⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq _ _ h3.symm
  refine ⟨Units.mk0 a ha, fun k => ?_⟩
  rw [ha', Units.val_mk0]
  change a * ∑ j, (if j = k then w k else 0) * u z j = a * w k * u z k
  rw [hsum, mul_assoc]

end HodgeAtoms
