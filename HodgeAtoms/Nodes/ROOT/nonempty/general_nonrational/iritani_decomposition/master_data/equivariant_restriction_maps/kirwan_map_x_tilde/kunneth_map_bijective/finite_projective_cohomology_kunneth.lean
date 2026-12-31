module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiberwiseBasis
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.PID

open CategoryTheory MonoidalCategory

public section

noncomputable section

namespace HodgeAtoms

/-- The finite projective-space cohomology Künneth isomorphism, in its canonical form.  The
source is the direct sum over all `j ≤ n` with `2j ≤ k`; on the `j`th summand the map is the cup
product of the pullbacks of the class from `F` and the `j`th cup power of the existing weight-one
class.  The cup powers are formed using Tau Ceti's Alexander--Whitney singular cup product and its
constant-cocycle unit.  No finiteness or nonemptiness assumption is made on `F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth"]
theorem finiteProjectiveCohomologyKunneth (n k : ℕ) (F : Type) [TopologicalSpace F] :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let X := TopCat.of (TauCeti.ComplexProjectiveSpace n × F)
    let H : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op (TopCat.of F))
    let HP : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
    let HX : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op X)
    let J := {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
    let p₁ : X ⟶ P := TopCat.ofHom
      { toFun := Prod.fst, continuous_toFun := continuous_fst }
    let p₂ : X ⟶ TopCat.of F := TopCat.ofHom
      { toFun := Prod.snd, continuous_toFun := continuous_snd }
    let weightPower : (j : ℕ) → HP (2 * j) := fun j ↦ Nat.rec
      ((P.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        (P.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))))
      (fun m previous ↦ P.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * m) 2 (2 * (m + 1)) (by omega)
        previous (weightOneChernClass n)) j
    ∃ e : DirectSum J (fun j ↦ H (k - 2 * j.1)) ≃ₗ[ℂ] HX k,
      ∀ (j : J) (a : H (k - 2 * j.1)),
        e (DirectSum.of (fun j : J ↦ H (k - 2 * j.1)) j a) =
          X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k (by omega)
            (TopCat.singularCohomologyMap p₂ (k - 2 * j.1) a)
            (TopCat.singularCohomologyMap p₁ (2 * j.1) (weightPower j.1)) := by
  intro P X H HP HX J p₁ p₂ weightPower
  let ι : ℕ → Type := fun d ↦ {j : ℕ // j ≤ n ∧ 2 * j = d}
  let _ : ∀ d, DecidableEq (ι d) := fun _ ↦ Classical.decEq _
  let e' : ∀ d, ι d → X.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d :=
    fun d i ↦ i.2.2 ▸ TopCat.singularCohomologyMap p₁ (2 * i.1) (weightPower i.1)
  have hbij : Function.Bijective (TopCat.lerayHirsch p₂ k e') := by
    let B : TopCat := TopCat.of F
    let f : X ⟶ B ⊗ P := CartesianMonoidalCategory.lift p₂ p₁
    let fInv : B ⊗ P ⟶ X :=
      CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.snd B P)
        (SemiCartesianMonoidalCategory.fst B P) ≫
      (TopCat.ofHom { toFun := fun z ↦ z, continuous_toFun := continuous_id } : P ⊗ B ⟶ X)
    have hf : IsIso f := ⟨fInv, by ext z <;> rfl, by
      apply CartesianMonoidalCategory.hom_ext <;> rfl⟩
    let c : ∀ d, ι d → (B ⊗ P).singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d :=
      fun d i ↦ i.2.2 ▸ TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.snd B P)
        (2 * i.1) (weightPower i.1)
    have hproj : ∀ p, Projective (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat ℂ) p).obj (𝟙_ (ModuleCat ℂ))).obj P) := fun p ↦
      TauCeti.ComplexProjectiveSpace.projective_singularHomology (ModuleCat.of ℂ ℂ) p
    have hfin : ∀ p ≤ k, Module.Finite ℂ (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat ℂ) p).obj (𝟙_ (ModuleCat ℂ))).obj P) := by
      intro p _
      have hself : Module.Finite ℂ (ModuleCat.of ℂ ℂ) := Module.Finite.self ℂ
      rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hp
      · rw [← two_mul]
        by_cases hi : i ≤ n
        · exact Module.Finite.equiv
            (TauCeti.ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℂ ℂ) hi).symm.toLinearEquiv
        · have := ModuleCat.subsingleton_of_isZero
            (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt (n := n)
              (k := 2 * i) (ModuleCat.of ℂ ℂ) (by omega))
          exact inferInstance
      · have := ModuleCat.subsingleton_of_isZero
          (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := n)
            (ModuleCat.of ℂ ℂ) hp)
        exact inferInstance
    have hres : ∀ (x : B) (d : ℕ) (i : ι d),
        TopCat.singularCohomologyMap (TopCat.prodFiberInclusion B P x) d (c d i) =
          i.2.2 ▸ weightPower i.1 := by
      rintro x d ⟨j, hj, rfl⟩
      have key : ∀ y : P.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) (2 * j),
          TopCat.singularCohomologyMap (TopCat.prodFiberInclusion B P x) (2 * j)
            (TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.snd B P) (2 * j) y) =
          y := by
        intro y
        rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
          TopCat.prodFiberInclusion_snd]
        simp
      exact key (weightPower j)
    have hbasis : ∀ (x : B), ∀ d ≤ k,
        LinearIndependent ℂ (fun i ↦
          TopCat.singularCohomologyMap (TopCat.prodFiberInclusion B P x) d (c d i)) ∧
        ⊤ ≤ Submodule.span ℂ (Set.range fun i ↦
          TopCat.singularCohomologyMap (TopCat.prodFiberInclusion B P x) d (c d i)) := by
      intro x d _
      have hfun : (fun i ↦ TopCat.singularCohomologyMap (TopCat.prodFiberInclusion B P x) d
          (c d i)) = fun i : ι d ↦ (i.2.2 ▸ weightPower i.1 :
            P.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d) :=
        funext (hres x d)
      rw [hfun]
      have hz : Limits.IsZero (P.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d) →
          IsEmpty (ι d) →
          LinearIndependent ℂ (fun i : ι d ↦ (i.2.2 ▸ weightPower i.1 :
            P.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d)) ∧
          ⊤ ≤ Submodule.span ℂ (Set.range fun i : ι d ↦ (i.2.2 ▸ weightPower i.1 :
            P.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d)) := by
        intro hZ hE
        have := ModuleCat.subsingleton_of_isZero hZ
        exact ⟨linearIndependent_empty_type, fun y _ ↦ by
          rw [Subsingleton.elim y 0]; exact zero_mem _⟩
      rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
      · by_cases hm : m ≤ n
        · let U : Unique (ι (2 * m)) :=
            { default := ⟨m, hm, rfl⟩
              uniq := by
                rintro ⟨j, hj, h⟩
                apply Subtype.ext
                change j = m
                omega }
          have hv : weightPower m ≠ 0 := weightOneChernClass_cupPower_ne_zero n m hm
          refine ⟨linearIndependent_unique_iff.mpr hv, ?_⟩
          let φ := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℂ
            (ModuleCat.of ℂ ℂ) (n := n) (i := m) hm
          have hφ : (φ (weightPower m) : ℂ) ≠ 0 := fun h ↦ hv (φ.map_eq_zero_iff.mp h)
          intro y _
          have hy : y = ((φ y : ℂ) / φ (weightPower m)) • weightPower m := by
            apply φ.injective
            refine Eq.trans ?_ (φ.map_smul _ _).symm
            change (φ y : ℂ) = ((φ y : ℂ) / φ (weightPower m)) * φ (weightPower m)
            field_simp
          rw [hy]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm, rfl⟩, rfl⟩)
        · refine hz (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := n) (m := 2 * m)
            (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (by omega)) ⟨?_⟩
          rintro ⟨j, hj, h⟩
          omega
      · refine hz (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := n)
          (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (odd_two_mul_add_one m)) ⟨?_⟩
        rintro ⟨j, hj, h⟩
        omega
    have hLH := TopCat.lerayHirsch_fst_bijective_of_fiberwise_basis B k c hfin hbasis
    refine (TopCat.lerayHirsch_bijective_iff_of_isIso f (𝟙 B) ?_ ?_).2 hLH
    · simp [f]
    · rintro d - ⟨j, hj, rfl⟩
      have key : ∀ y : P.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) (2 * j),
          TopCat.singularCohomologyMap f (2 * j)
            (TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.snd B P) (2 * j) y) =
          TopCat.singularCohomologyMap p₁ (2 * j) y := by
        intro y
        rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
          CartesianMonoidalCategory.lift_snd]
      exact key (weightPower j)
  let σ : J ≃ (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k}, ι pq.val.1) :=
    { toFun := fun j ↦ ⟨⟨(2 * j.1, k - 2 * j.1), by have := j.2.2; simp only; omega⟩,
        ⟨j.1, j.2.1, rfl⟩⟩
      invFun := fun s ↦ ⟨s.2.1, s.2.2.1, by
        have h₁ := s.1.2
        have h₂ := s.2.2.2
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨⟨d, q⟩, h⟩, ⟨j, hj, hd⟩⟩
        have hd' : 2 * j = d := hd
        subst hd'
        obtain rfl : q = k - 2 * j := by simp only at h; omega
        rfl }
  let L := DirectSum.lequivCongrLeft ℂ
    (M := fun s : (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k}, ι pq.val.1) ↦
      (TopCat.of F).singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) s.1.val.2) σ.symm
  refine ⟨L.symm.trans (LinearEquiv.ofBijective _ hbij), fun j a ↦ ?_⟩
  have hL : L (DirectSum.lof ℂ _ (fun s : (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k}, ι pq.val.1) ↦
      (TopCat.of F).singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) s.1.val.2)
      (σ j) a) = DirectSum.of (fun j : J ↦ H (k - 2 * j.1)) j a :=
    DFinsupp.comapDomain'_single (β := fun s : (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k},
        ι pq.val.1) ↦
      (TopCat.of F).singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) s.1.val.2)
      σ σ.left_inv j a
  have hL' : L.symm (DirectSum.of (fun j : J ↦ H (k - 2 * j.1)) j a) = DirectSum.lof ℂ _
      (fun s : (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k}, ι pq.val.1) ↦
      (TopCat.of F).singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) s.1.val.2)
      (σ j) a := by
    rw [← hL, LinearEquiv.symm_apply_apply]
  change TopCat.lerayHirsch p₂ k e' (L.symm (DirectSum.of (fun j : J ↦ H (k - 2 * j.1)) j a)) = _
  rw [hL']
  exact TopCat.lerayHirsch_lof p₂ k e' (2 * j.1) (k - 2 * j.1) (by have := j.2.2; omega)
    ⟨j.1, j.2.1, rfl⟩ a

end HodgeAtoms

end
