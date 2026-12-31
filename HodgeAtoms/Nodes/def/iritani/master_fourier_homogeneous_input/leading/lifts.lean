module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.DirectSum.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Leading-term decomposition along homogeneous lifts: for a homogeneous
loop class `f` of total degree `N0` on W, with `β` a homogeneous basis of
the ordinary cohomology of the blowup X̃ and `lifts` homogeneous classes of
W whose Kirwan images are the basis elements, `f` is coefficientwise the sum
of scalar multiples `a i n` of the lifts plus a loop class `f'` in the
kernel of the total Kirwan map in every coefficient; moreover `a i n` can
be nonzero only when `deg i + 2n = N0`. -/
@[blueprint "master_fourier_homogeneous_input_lifts"]
theorem masterFourierHomogeneousInput_lifts
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    let F := ComplexPoint (masterBlowup X.over I)
    let κ := masterKirwanMapTotal X.over I g h
    ∀ (K : ℕ) (β : Module.Basis (Fin K) ℂ
        (OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))
      (lifts : Fin K → BorelCohomologyRing F ℂ) (deg : Fin K → ℕ),
      (∀ i n, n ≠ deg i → (lifts i) n = 0 ∧ (β i) n = 0) →
      (∀ i, ConcreteCategory.hom (kirwanMapXTilde h (deg i))
        ((lifts i) (deg i)) = (β i) (deg i)) →
      ∀ (f : BorelLoopCohomologyRing F ℂ) (N0 : ℤ),
      (∀ n k, (f.coeff n) k ≠ 0 → (k : ℤ) + 2 * (n : ℤ) = N0) →
      ∃ (a : Fin K → ℕ → ℂ) (f' : BorelLoopCohomologyRing F ℂ),
        (∀ n, f.coeff n = (∑ i, a i n • lifts i) + f'.coeff n) ∧
        (∀ n, κ (f'.coeff n) = 0) ∧
        (∀ i n, a i n ≠ 0 → (deg i : ℤ) + 2 * (n : ℤ) = N0) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  intro F κ K β lifts deg hhom hkir f N0 hfhom
  have pure_of : ∀ {βm : ℕ → Type} [∀ i, AddCommGroup (βm i)] (y : DirectSum ℕ βm)
      (k : ℕ), (∀ m, m ≠ k → y m = 0) → y = DirectSum.of βm k (y k) := by
    intro βm _ y k hy
    ext m
    by_cases hm : m = k
    · subst hm
      simp
    · rw [hy m hm, DirectSum.of_apply]; split_ifs with hkm
      · exact absurd hkm.symm hm
      · rfl
  have hκlifts : ∀ i, κ (lifts i) = β i := by
    intro i
    have h1 : lifts i = DirectSum.of _ (deg i) ((lifts i) (deg i)) :=
      pure_of _ _ fun m hm => (hhom i m hm).1
    have h2 : β i = DirectSum.of _ (deg i) ((β i) (deg i)) :=
      pure_of _ _ fun m hm => (hhom i m hm).2
    rw [h1, h2]
    exact (masterKirwanMapTotal_apply_of X.over I g h (deg i) ((lifts i) (deg i))).trans
      (congrArg (DirectSum.of _ (deg i)) (hkir i))
  let a : Fin K → ℕ → ℂ := fun i n => β.repr (κ (f.coeff n)) i
  have hsum : ∀ n, κ (f.coeff n) = ∑ i, a i n • β i := fun n =>
    (β.sum_repr (κ (f.coeff n))).symm
  let q : ℕ →₀ BorelCohomologyRing F ℂ :=
    f.coeff - ∑ i, Finsupp.mapRange (fun x => β.repr (κ x) i • lifts i)
      (by simp) f.coeff
  obtain ⟨f', hf'⟩ := exists_borelLoop_of_coeff (F := ComplexPoint (masterBlowup X.over I)) q
  have hf'coeff : ∀ n, f'.coeff n = f.coeff n - ∑ i, a i n • lifts i := by
    intro n
    rw [hf' n]
    simp [q, a, Finsupp.mapRange_apply, Finset.sum_apply]
  refine ⟨a, f', fun n => ?_, fun n => ?_, fun i n hai => ?_⟩
  · rw [hf'coeff n]
    abel
  · rw [hf'coeff n, map_sub, map_sum]
    have hterm : ∀ i : Fin K, κ (a i n • lifts i) = a i n • β i := by
      intro i
      rw [map_smul, hκlifts i]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← hsum n, sub_self]
  · by_contra hne
    by_cases hneg : (N0 - 2 * (n : ℤ)) < 0
    · have hfn0 : f.coeff n = 0 := by
        ext m
        by_contra hm
        have hcast := hfhom n m hm
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
        omega
      exact hai (by simp [a, hfn0])
    · have hm0nn : (0 : ℤ) ≤ N0 - 2 * (n : ℤ) := le_of_not_gt hneg
      set k0 := (N0 - 2 * (n : ℤ)).toNat with hk0
      have hk0cast : (k0 : ℤ) = N0 - 2 * (n : ℤ) := Int.toNat_of_nonneg hm0nn
      have hdegne : deg i ≠ k0 := by
        intro hkeq
        apply hne
        have : (deg i : ℤ) = (k0 : ℤ) := by exact_mod_cast hkeq
        omega
      have hfn : ∀ m, m ≠ k0 → (f.coeff n) m = 0 := by
        intro m hm
        by_contra hm0
        have hcast := hfhom n m hm0
        apply hm
        have hmcast : (m : ℤ) = (k0 : ℤ) := by omega
        exact_mod_cast hmcast
      have hκfn : κ (f.coeff n) =
          DirectSum.of _ k0 ((κ (f.coeff n)) k0) := by
        have h1 : f.coeff n = DirectSum.of _ k0 ((f.coeff n) k0) :=
          pure_of _ _ hfn
        have happ := masterKirwanMapTotal_apply_of X.over I g h k0 ((f.coeff n) k0)
        apply pure_of
        intro m hm
        rw [h1, happ]
        simp [DirectSum.of_apply, hm, Ne.symm hm]
      have hκcomp0 : (κ (f.coeff n)) (deg i) = 0 := by
        rw [hκfn]
        simp [DirectSum.of_apply, hdegne, Ne.symm hdegne]
      have hcomp0 : (∑ j ∈ Finset.univ.filter (fun j => deg j = deg i),
          a j n • (β j) (deg i)) = 0 := by
        have hceq : (κ (f.coeff n)) (deg i) =
            ∑ j ∈ Finset.univ.filter (fun j => deg j = deg i),
              a j n • (β j) (deg i) := by
          rw [hsum n]
          rw [Finset.sum_filter_of_ne (fun j _ hj => by
            by_contra hdeg
            exact hj (by simp [(hhom j (deg i) (Ne.symm hdeg)).2]))]
          rw [DFinsupp.finsetSum_apply]
          apply Finset.sum_congr rfl
          intro x _
          rw [DFinsupp.smul_apply]
        rw [← hceq]
        exact hκcomp0
      have hS0 : (∑ j ∈ Finset.univ.filter (fun j => deg j = deg i),
          a j n • β j) = 0 := by
        have hβpure : ∀ j ∈ Finset.univ.filter (fun j => deg j = deg i),
            β j = DirectSum.lof ℂ ℕ _ (deg i) ((β j) (deg i)) := by
          intro j hj
          have hjdeg : deg j = deg i := (Finset.mem_filter.mp hj).2
          conv_lhs => rw [pure_of _ (deg j) (fun m hm => (hhom j m hm).2)]
          rw [hjdeg, DirectSum.lof_eq_of]
        calc (∑ j ∈ Finset.univ.filter (fun j => deg j = deg i), a j n • β j)
            = DirectSum.lof ℂ ℕ _ (deg i)
              (∑ j ∈ Finset.univ.filter (fun j => deg j = deg i),
                a j n • (β j) (deg i)) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro j hj
              rw [hβpure j hj, map_smul]
              simp [DirectSum.lof_eq_of, DirectSum.of_apply]
          _ = 0 := by rw [hcomp0, map_zero]
      have hrepr : a i n = β.repr
          (∑ j ∈ Finset.univ.filter (fun j => ¬deg j = deg i), a j n • β j) i := by
        have hsplit : (∑ j, a j n • β j) =
            (∑ j ∈ Finset.univ.filter (fun j => deg j = deg i), a j n • β j) +
            ∑ j ∈ Finset.univ.filter (fun j => ¬deg j = deg i), a j n • β j :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j => deg j = deg i) _).symm
        have := congrArg (fun y => β.repr y i) (hsum n)
        rw [hsplit, hS0, zero_add] at this
        exact this
      have hrest : β.repr
          (∑ j ∈ Finset.univ.filter (fun j => ¬deg j = deg i), a j n • β j) i = 0 := by
        rw [map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro j hj
        have hjdeg : deg j ≠ deg i := (Finset.mem_filter.mp hj).2
        have hji : j ≠ i := fun h => hjdeg (h ▸ rfl)
        simp [Module.Basis.repr_self, Finsupp.single_apply, hji]
      exact hai (hrepr.trans hrest)

end HodgeAtoms
