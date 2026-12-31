module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- **Lemma B of the center restriction (algebra).** The coefficients of any pure even-degree
solution of the projective bundle relation for `D = ℙ(N_{Z/X}) → Z` are its degree-zero
coefficient times the unique normal Chern classes `c_i`. -/
theorem center_relation_coeff_eq_mul
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I])
    (u : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ)
    (hdeg : ∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
      u i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α)
    (hrel : ∑ i : Fin (r + 1),
      ordinaryCohomologyPullback ℂ (Point.continuousMap (masterExceptionalProj X I)) (u i) *
        (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint
          (Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
          (masterExceptionalHyperplaneClass X I g)) ^ (r - i.val) = 0) :
    ∀ i : Fin (r + 1),
      u i = u 0 * (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose i := by
  classical
  let Z := Z[X,I]
  let pD : OrdinaryCohomologyRing (ComplexPoint (Over.mk
      ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom))) ℂ :=
    DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk
      ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
      (masterExceptionalHyperplaneClass X I g)
  let πD := ordinaryCohomologyPullback ℂ
    (Point.continuousMap (masterExceptionalProj X I))
  let c := (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose
  have hc0 : c 0 = 1 :=
    (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose_spec.1
  have hcdeg : ∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
      c i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α :=
    (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose_spec.2.1
  have hcrel : ∑ i : Fin (r + 1), πD (c i) * pD ^ (r - i.val) = 0 :=
    (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose_spec.2.2
  -- Independence of 1,p,...,p^(r-1) from uniqueness at degree 2r.
  have hindep : ∀ a : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z) ℂ,
      a 0 = 0 →
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
        a i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α) →
      (∑ i : Fin (r + 1), πD (a i) * pD ^ (r - i.val) = 0) →
      ∀ i : Fin (r + 1), a i = 0 := by
    intro a ha0 hadeg harel
    let c' : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z) ℂ := fun i => c i + a i
    have hc'0 : c' 0 = 1 := by simp [c', hc0, ha0]
    have hc'deg : ∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
        c' i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α := by
      intro i
      obtain ⟨α, hα⟩ := hcdeg i
      obtain ⟨β, hβ⟩ := hadeg i
      refine ⟨α + β, ?_⟩
      simp [c', hα, hβ, map_add]
    have hc'rel : ∑ i : Fin (r + 1), πD (c' i) * pD ^ (r - i.val) = 0 := by
      calc ∑ i : Fin (r + 1), πD (c' i) * pD ^ (r - i.val)
          = ∑ i : Fin (r + 1), (πD (c i) * pD ^ (r - i.val) +
              πD (a i) * pD ^ (r - i.val)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [c', map_add, add_mul]
        _ = ∑ i : Fin (r + 1), πD (c i) * pD ^ (r - i.val) +
              ∑ i : Fin (r + 1), πD (a i) * pD ^ (r - i.val) :=
            Finset.sum_add_distrib
        _ = 0 := by rw [hcrel, harel, add_zero]
    have hceq : c' = c :=
      ExistsUnique.unique (masterNormalChernClasses_exists_unique X I r hr hcodim g)
        ⟨hc'0, hc'deg, hc'rel⟩ ⟨hc0, hcdeg, hcrel⟩
    intro i
    have hi : c i + a i = c i := congrFun hceq i
    have hi' : c i + a i = c i + 0 := by simpa using hi
    exact add_left_cancel hi'
  let b := u 0
  let a : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z) ℂ := fun i => u i - b * c i
  have ha0 : a 0 = 0 := by
    simp [a, b, hc0]
  have hadeg : ∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
      a i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α := by
    intro i
    obtain ⟨α, hα⟩ := hdeg i
    obtain ⟨β, hβ⟩ := hcdeg i
    -- b has degree 0 because u 0 does.
    obtain ⟨gam, hgam⟩ := hdeg 0
    have hb : b = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 0 gam := hgam
    let w : (TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val) :=
      (TopCat.of (ComplexPoint Z)).singularCup ℂ (λ_ _).inv (λ_ _).hom
        0 (2 * i.val) (2 * i.val) (Nat.zero_add _) gam β
    refine ⟨α - w, ?_⟩
    change u i - b * c i = _
    rw [hα, hb, hβ,
      ordinaryCohomologyRing_of_mul_of (F := ComplexPoint Z)
        (p := 0) (q := 2 * i.val) (n := 2 * i.val) (Nat.zero_add _) gam β]
    exact (map_sub (DirectSum.of (fun k : ℕ =>
      ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val)) α w).symm
  have harel : ∑ i : Fin (r + 1), πD (a i) * pD ^ (r - i.val) = 0 := by
    have hstep : ∀ i : Fin (r + 1), πD (a i) * pD ^ (r - i.val) =
        πD (u i) * pD ^ (r - i.val) - πD b * (πD (c i) * pD ^ (r - i.val)) := by
      intro i
      rw [show a i = u i - b * c i from rfl, map_sub, map_mul, sub_mul, mul_assoc]
    calc ∑ i : Fin (r + 1), πD (a i) * pD ^ (r - i.val)
        = ∑ i : Fin (r + 1), (πD (u i) * pD ^ (r - i.val) -
            πD b * (πD (c i) * pD ^ (r - i.val))) :=
          Finset.sum_congr rfl fun i _ => hstep i
      _ = ∑ i : Fin (r + 1), πD (u i) * pD ^ (r - i.val) -
            ∑ i : Fin (r + 1), πD b * (πD (c i) * pD ^ (r - i.val)) := by
          simpa using (Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin (r + 1))))
            (fun i : Fin (r + 1) => πD (u i) * pD ^ (r - i.val))
            (fun i : Fin (r + 1) => πD b * (πD (c i) * pD ^ (r - i.val))))
      _ = 0 - πD b * (∑ i : Fin (r + 1), πD (c i) * pD ^ (r - i.val)) := by
          rw [hrel, ← Finset.mul_sum]
      _ = 0 := by rw [hcrel, mul_zero, sub_zero]
  intro i
  have hi : u i - b * c i = 0 := hindep a ha0 hadeg harel i
  exact sub_eq_zero.mp hi

end HodgeAtoms
