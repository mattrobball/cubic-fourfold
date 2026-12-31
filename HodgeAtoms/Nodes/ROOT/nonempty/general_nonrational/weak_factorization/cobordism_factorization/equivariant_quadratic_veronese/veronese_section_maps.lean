module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.GradedAlgebra.Veronese.Subalgebra

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory DirectSum
  TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra

namespace HodgeAtoms

universe u

/-- Identify the graded sections of the sheaf Veronese algebra with the
Veronese subalgebra of the graded sections. The maps send a homogeneous section
of degree `k` to the same section in degree `d * k` and back. -/
@[blueprint "veronese_section_maps"]
noncomputable def veroneseSectionMaps {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d] :
    let B := veroneseGradedAlgebra A d
    ((U : X.Opens) →
        B.obj.gradedSectionsGrading U →+*ᵍ veroneseGrading (A.obj.gradedSectionsGrading U) d) ×
      ((U : X.Opens) →
        veroneseGrading (A.obj.gradedSectionsGrading U) d →+*ᵍ B.obj.gradedSectionsGrading U) := by
  let mkMaps : ∀ (B : GradedQuasicoherentAlgebra X)
      (hX : ∀ k : ℕ, B.obj.toMon.X k = A.obj.toMon.X (d * k))
      (_hOne : B.obj.toMon.one =
        A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm) ≫
          eqToHom (hX 0).symm)
      (_hMul : ∀ i j : ℕ, B.obj.toMon.mul i j =
        (eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫
          A.obj.toMon.mul (d * i) (d * j) ≫
          eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm) ≫
          eqToHom (hX (i + j)).symm),
      ((U : X.Opens) →
        B.obj.gradedSectionsGrading U →+*ᵍ veroneseGrading (A.obj.gradedSectionsGrading U) d) ×
      ((U : X.Opens) →
        veroneseGrading (A.obj.gradedSectionsGrading U) d →+*ᵍ B.obj.gradedSectionsGrading U) := fun B hX hBOne hBMul ↦ by
    have hAppEq : ∀ (U : X.Opens) {M N : X.Modules} (h : M = N) (x : Γ(M, U)),
        (eqToHom h.symm).app U ((eqToHom h).app U x) = x := by
      intro U M N h x; subst h; rfl
    have hMapZero : ∀ (U : X.Opens) {M N : X.Modules} (h : M = N),
        (eqToHom h).app U 0 = 0 := by
      intro U M N h; subst h; rfl
    have hMapAdd : ∀ (U : X.Opens) {M N : X.Modules} (h : M = N) (x y : Γ(M, U)),
        (eqToHom h).app U (x + y) = (eqToHom h).app U x + (eqToHom h).app U y := by
      intro U M N h x y; subst h; rfl
    have hOneComp : B.obj.toMon.one ≫ eqToHom (hX 0) =
        A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm) := by
      rw [hBOne, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      simp
    have hMulComp : ∀ i j : ℕ, B.obj.toMon.mul i j ≫ eqToHom (hX (i + j)) =
        (eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫
          A.obj.toMon.mul (d * i) (d * j) ≫
          eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm) := by
      intro i j
      rw [hBMul i j, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hSectionsEq : ∀ (U : X.Opens) {M N P Q : X.Modules} (h₁ : M = P) (h₂ : N = Q)
        (x : Γ(M, U)) (y : Γ(N, U)),
        (eqToHom h₁ ⊗ₘ eqToHom h₂).app U
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (x ⊗ₜ y)) =
          Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) P Q
            (((eqToHom h₁).app U x) ⊗ₜ ((eqToHom h₂).app U y)) := by
      intro U M N P Q h₁ h₂ x y
      subst h₁; subst h₂
      simp
      rfl
    let toVer : ∀ (U : X.Opens),
        B.obj.gradedSectionsGrading U →+*ᵍ veroneseGrading (A.obj.gradedSectionsGrading U) d :=
      fun U ↦
        { toRingHom :=
            DirectSum.toSemiring
              (fun k ↦
                { toFun := fun x ↦
                    ⟨DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k) ((eqToHom (hX k)).app U x),
                      mem_veronese_of_mem (A.obj.of_mem_gradedSectionsGrading (d * k) _)⟩
                  map_zero' := Subtype.ext (by
                    change DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)
                      ((eqToHom (hX k)).app U 0) = 0
                    rw [hMapZero U (hX k)]
                    exact map_zero (DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)))
                  map_add' := fun x y ↦ Subtype.ext (by
                    change DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)
                      ((eqToHom (hX k)).app U (x + y)) =
                      DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k) ((eqToHom (hX k)).app U x) +
                      DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k) ((eqToHom (hX k)).app U y)
                    erw [hMapAdd U (hX k) x y]
                    exact map_add (DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * k)) _ _) })
              (Subtype.ext <| by
                change DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * 0)
                    ((eqToHom (hX 0)).app U
                      (GradedMonoid.GOne.one (A := fun k ↦ Γ(B.obj.X k, U)))) = 1
                rw [DirectSum.one_def, CommMon.sections_gOne_def]
                have h1 : (eqToHom (hX 0)).app U
                    ((B.obj.toMon.one).app U
                      ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)) 1)) =
                    (eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm)).app U
                      (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.obj.X n, U))) := by
                  rw [CommMon.sections_gOne_def]
                  change (B.obj.toMon.one ≫ eqToHom (hX 0)).app U _ =
                    (A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm)).app U _
                  rw [hOneComp]
                rw [h1]
                have h0 : ∀ {m : ℕ} (e : m = 0) (z : Γ(A.obj.X 0, U)),
                    DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) m
                        ((eqToHom (congrArg A.obj.toMon.X e.symm)).app U z) =
                      DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) 0 z := by
                  intro m e z; subst e; rfl
                exact h0 (mul_zero d) _)
              (fun {i j} x y ↦ Subtype.ext <| by
                change DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * (i + j))
                    ((eqToHom (hX (i + j))).app U
                      (GradedMonoid.GMul.mul (A := fun k ↦ Γ(B.obj.X k, U)) x y)) =
                  DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * i) ((eqToHom (hX i)).app U x) *
                    DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * j) ((eqToHom (hX j)).app U y)
                erw [DirectSum.of_mul_of]
                rw [CommMon.sections_gMul_def]
                have h1 : (eqToHom (hX (i + j))).app U
                      ((B.obj.toMon.mul i j).app U
                        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (x ⊗ₜ y))) =
                    (eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm)).app U
                      (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.obj.X n, U))
                        ((eqToHom (hX i)).app U x) ((eqToHom (hX j)).app U y)) := by
                  erw [CommMon.sections_gMul_def A.obj U]
                  change (B.obj.toMon.mul i j ≫ eqToHom (hX (i + j))).app U _ =
                    (A.obj.toMon.mul (d * i) (d * j) ≫
                      eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm)).app U _
                  rw [hMulComp i j]
                  change (A.obj.toMon.mul (d * i) (d * j) ≫
                      eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm)).app U
                      ((eqToHom (hX i) ⊗ₘ eqToHom (hX j)).app U
                        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (x ⊗ₜ y))) = _
                  rw [hSectionsEq U (hX i) (hX j) x y]
                rw [h1]
                have hadd : ∀ {m n : ℕ} (e : m = n) (z : Γ(A.obj.X m, U)),
                    DirectSum.of (fun r ↦ Γ(A.obj.X r, U)) n
                        ((eqToHom (congrArg A.obj.toMon.X e)).app U z) =
                      DirectSum.of (fun r ↦ Γ(A.obj.X r, U)) m z := by
                  intro m n e z; subst e; rfl
                exact hadd (mul_add d i j).symm _)
          map_mem := by
            intro k z hz
            obtain ⟨x, rfl⟩ := DirectSum.mem_summand.mp hz
            erw [DirectSum.toSemiring_of]
            exact mem_veroneseGrading.2 (A.obj.of_mem_gradedSectionsGrading (d * k) _) }
    let fromVerSum (U : X.Opens) :
        (⨁ k, veroneseGrading (A.obj.gradedSectionsGrading U) d k) →+*
          ⨁ j, Γ(B.obj.X j, U) :=
      DirectSum.toSemiring
        (fun k ↦
          { toFun := fun x ↦
              DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k
                ((eqToHom (hX k).symm).app U ((x.1.1 : ⨁ n, Γ(A.obj.X n, U)) (d * k)))
            map_zero' := by
              change DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k
                ((eqToHom (hX k).symm).app U 0) = 0
              rw [hMapZero U (hX k).symm]
              exact map_zero (DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k)
            map_add' := fun x y ↦ by
              change DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k
                ((eqToHom (hX k).symm).app U ((x.1.1 (d * k)) + (y.1.1 (d * k)))) =
                DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k ((eqToHom (hX k).symm).app U (x.1.1 (d * k))) +
                DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k ((eqToHom (hX k).symm).app U (y.1.1 (d * k)))
              erw [hMapAdd U (hX k).symm]
              exact map_add (DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) k) _ _ })
        (by
          change DirectSum.of (fun j ↦ Γ(B.obj.X j, U)) 0
              ((eqToHom (hX 0).symm).app U ((1 : ⨁ n, Γ(A.obj.X n, U)) (d * 0))) = 1
          rw [DirectSum.one_def, DirectSum.one_def]
          congr 1
          have h0 : ∀ {m : ℕ} (e : m = 0) (z : Γ(A.obj.X 0, U)),
              (DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) 0 z) m =
                (eqToHom (congrArg A.obj.toMon.X e.symm)).app U z := by
            intro m e z; subst e; simp; rfl
          rw [h0 (mul_zero d)]
          rw [CommMon.sections_gOne_def, CommMon.sections_gOne_def]
          change (A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm) ≫
            eqToHom (hX 0).symm).app U _ = (B.obj.toMon.one).app U _
          rw [hBOne])
        (fun {i j} x y ↦ by
          erw [DirectSum.of_mul_of]
          have hx : (x.1.1 : ⨁ n, Γ(A.obj.X n, U)) =
              DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * i) (x.1.1 (d * i)) := by
            obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp (mem_veroneseGrading.1 x.2)
            rw [← ha, DirectSum.of_eq_same]
          have hy : (y.1.1 : ⨁ n, Γ(A.obj.X n, U)) =
              DirectSum.of (fun n ↦ Γ(A.obj.X n, U)) (d * j) (y.1.1 (d * j)) := by
            obtain ⟨b, hb⟩ := DirectSum.mem_summand.mp (mem_veroneseGrading.1 y.2)
            rw [← hb, DirectSum.of_eq_same]
          change DirectSum.of (fun k ↦ Γ(B.obj.X k, U)) (i + j)
              ((eqToHom (hX (i + j)).symm).app U
                (((x.1.1 * y.1.1 : ⨁ n, Γ(A.obj.X n, U))) (d * (i + j)))) = _
          congr 1
          rw [hx, hy]
          erw [DirectSum.of_mul_of]
          have hshift : ∀ {m n : ℕ} (e : m = n) (z : Γ(A.obj.X m, U)),
              (DirectSum.of (fun r ↦ Γ(A.obj.X r, U)) m z) n =
                (eqToHom (congrArg A.obj.toMon.X e)).app U z := by
            intro m n e z; subst e; simp; rfl
          rw [hshift (mul_add d i j).symm]
          simp only [DirectSum.of_eq_same]
          erw [CommMon.sections_gMul_def A.obj U, CommMon.sections_gMul_def B.obj U]
          rw [hBMul i j]
          change (A.obj.toMon.mul (d * i) (d * j) ≫
              eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm) ≫
              eqToHom (hX (i + j)).symm).app U _ =
            (A.obj.toMon.mul (d * i) (d * j) ≫
              eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm) ≫
              eqToHom (hX (i + j)).symm).app U
              ((eqToHom (hX i) ⊗ₘ eqToHom (hX j)).app U
                (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _
                  (((eqToHom (hX i).symm).app U (x.1.1 (d * i))) ⊗ₜ
                    ((eqToHom (hX j).symm).app U (y.1.1 (d * j))))))
          rw [hSectionsEq U (hX i) (hX j)]
          erw [hAppEq U (hX i).symm, hAppEq U (hX j).symm])
    let fromVer (U : X.Opens) :
        veroneseGrading (A.obj.gradedSectionsGrading U) d →+*ᵍ B.obj.gradedSectionsGrading U :=
      { toRingHom := (fromVerSum U).comp
          (DirectSum.decomposeRingEquiv
            (veroneseGrading (A.obj.gradedSectionsGrading U) d)).toRingHom
        map_mem := by
          intro k z hz
          change fromVerSum U
            (DirectSum.decompose (veroneseGrading (A.obj.gradedSectionsGrading U) d) z) ∈ _
          rw [DirectSum.decompose_of_mem _ hz]
          dsimp only [fromVerSum]
          rw [DirectSum.toSemiring_of]
          exact B.obj.of_mem_gradedSectionsGrading k _ }
    exact (toVer, fromVer)
  have hX : ∀ k : ℕ, (veroneseGradedAlgebra A d).obj.toMon.X k = A.obj.toMon.X (d * k) := fun k ↦
    CommMon.veronese_X A.obj d k
  have hOne : (veroneseGradedAlgebra A d).obj.toMon.one =
      A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm) ≫
        eqToHom (hX 0).symm := by
    have key := CommMon.veronese_one_comp_eqToHom A.obj d
    rw [CategoryTheory.Mon.veroneseOne_eq] at key
    have key' : (veroneseGradedAlgebra A d).obj.toMon.one ≫ eqToHom (hX 0) =
        A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm) := key
    calc (veroneseGradedAlgebra A d).obj.toMon.one
        = ((veroneseGradedAlgebra A d).obj.toMon.one ≫ eqToHom (hX 0)) ≫
            eqToHom (hX 0).symm := by simp
      _ = (A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm)) ≫
            eqToHom (hX 0).symm :=
          congrArg (· ≫ eqToHom (hX 0).symm) key'
      _ = A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (mul_zero d).symm) ≫
            eqToHom (hX 0).symm := by simp only [Category.assoc]
  have hMul : ∀ i j : ℕ, (veroneseGradedAlgebra A d).obj.toMon.mul i j =
      (eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫
        A.obj.toMon.mul (d * i) (d * j) ≫
        eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm) ≫
        eqToHom (hX (i + j)).symm := by
    intro i j
    have key := CommMon.veronese_mul_comp_eqToHom A.obj d i j
    rw [CategoryTheory.Mon.veroneseMul_eq] at key
    have key' : (veroneseGradedAlgebra A d).obj.toMon.mul i j ≫ eqToHom (hX (i + j)) =
        (eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫
          (A.obj.toMon.mul (d * i) (d * j) ≫
            eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm)) := key
    calc (veroneseGradedAlgebra A d).obj.toMon.mul i j
        = ((veroneseGradedAlgebra A d).obj.toMon.mul i j ≫ eqToHom (hX (i + j))) ≫
            eqToHom (hX (i + j)).symm := by simp
      _ = ((eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫
            (A.obj.toMon.mul (d * i) (d * j) ≫
              eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm))) ≫
            eqToHom (hX (i + j)).symm :=
          congrArg (· ≫ eqToHom (hX (i + j)).symm) key'
      _ = (eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫
            A.obj.toMon.mul (d * i) (d * j) ≫
            eqToHom (congrArg A.obj.toMon.X (mul_add d i j).symm) ≫
            eqToHom (hX (i + j)).symm := by simp only [Category.assoc]
  exact mkMaps (veroneseGradedAlgebra A d) hX hOne hMul

end HodgeAtoms

end
