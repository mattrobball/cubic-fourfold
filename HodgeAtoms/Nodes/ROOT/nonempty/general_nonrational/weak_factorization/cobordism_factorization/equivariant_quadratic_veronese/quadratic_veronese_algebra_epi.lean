module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.RingTheory.GradedAlgebra.Degree.One

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

private lemma epi_one_lift {X : Scheme.{u}} {F : QuasicoherentSheaf X} {A : GradedQuasicoherentAlgebra X}
    (ψ : F ⟶ GradedQuasicoherentAlgebra.degreeOne.obj A) [Epi ψ.hom] :
    Epi ((gradedSymmetricAlgebraLift ψ).hom.hom.hom 1) := by
  apply GradedQuasicoherentAlgebra.epi_hom_hom_of_epi_degree_map _ 1
  have h := congrArg (·.hom) (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift ψ)
  have : Epi (((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom ≫
      (GradedQuasicoherentAlgebra.degreeOne.map (gradedSymmetricAlgebraLift ψ)).hom) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, h]; infer_instance
  exact epi_of_epi ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom _

private lemma epi_one' {X : Scheme.{u}} (E : QuasicoherentSheaf X) :
    Epi ((quadraticVeroneseAlgebraHom E).hom.hom.hom 1) := by
  obtain ⟨ψ, hψ_eq, hψ_epi⟩ := quadraticVeroneseAlgebraHom_eq_lift E
  rw [hψ_eq]
  letI := hψ_epi
  exact epi_one_lift ψ

private lemma veronese_X {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X) (d k : ℕ) :
    (veroneseGradedAlgebra A d).obj.toMon.X k = A.obj.toMon.X (d * k) :=
  CommMon.veronese_X A.obj d k

open DirectSum TauCeti.GradedAlgebra in
private lemma fromVer_of {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X) (U : X.Opens) (k : ℕ)
    (z : Γ(A.obj.X (2 * k), U))
    (h : DirectSum.of (fun n => Γ(A.obj.X n, U)) (2 * k) z ∈
      veronese (A.obj.gradedSectionsGrading U) 2) :
    (veroneseSectionMaps A 2).2 U ⟨DirectSum.of (fun n => Γ(A.obj.X n, U)) (2 * k) z, h⟩ =
      DirectSum.of (fun j => Γ((veroneseGradedAlgebra A 2).obj.X j, U)) k
        ((eqToHom (veronese_X A 2 k).symm).app U z) := by
  have hz : (⟨DirectSum.of (fun n => Γ(A.obj.X n, U)) (2 * k) z, h⟩ :
      veronese (A.obj.gradedSectionsGrading U) 2) ∈
      veroneseGrading (A.obj.gradedSectionsGrading U) 2 k :=
    mem_veroneseGrading.2 (A.obj.of_mem_gradedSectionsGrading (2 * k) _)
  dsimp only [veroneseSectionMaps]
  erw [RingHom.comp_apply]
  erw [show ∀ y, (DirectSum.decomposeRingEquiv
      (veroneseGrading (A.obj.gradedSectionsGrading U) 2)).toRingHom y =
      DirectSum.decompose (veroneseGrading (A.obj.gradedSectionsGrading U) 2) y from fun _ => rfl]
  erw [DirectSum.decompose_of_mem _ hz]
  erw [DirectSum.toSemiring_of]
  erw [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  dsimp only
  erw [DirectSum.of_eq_same]


open DirectSum in
private lemma monomial_aux {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {μ : A}
    (hμ : μ ∈ Submonoid.closure (𝒜 1 : Set A)) :
    ∃ m, μ ∈ 𝒜 m ∧ (∀ j, m = 2 * j → μ ∈ Submonoid.closure (𝒜 2 : Set A)) ∧
      (∀ j, m = 2 * j + 1 → ∃ a ∈ 𝒜 1, ∃ ν ∈ Submonoid.closure (𝒜 2 : Set A), μ = a * ν) := by
  induction hμ using Submonoid.closure_induction with
  | mem x hx =>
    refine ⟨1, hx, fun j hj => by omega, fun j hj => ⟨x, hx, 1, one_mem _, (mul_one x).symm⟩⟩
  | one => exact ⟨0, SetLike.GradedOne.one_mem, fun _ _ => one_mem _, fun j hj => by omega⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d, hxd, hxe, hxo⟩ := hx
    obtain ⟨e, hye, hye', hyo⟩ := hy
    refine ⟨d + e, SetLike.GradedMul.mul_mem hxd hye, fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.even_or_odd' d with ⟨a, rfl | rfl⟩
      · exact mul_mem (hxe a rfl) (hye' (j - a) (by omega))
      · obtain ⟨p, hp, ν, hν, rfl⟩ := hxo a rfl
        obtain ⟨q, hq, ν', hν', rfl⟩ := hyo (j - a - 1) (by omega)
        rw [show p * ν * (q * ν') = (p * q) * (ν * ν') by ring]
        exact mul_mem (Submonoid.subset_closure (SetLike.GradedMul.mul_mem hp hq)) (mul_mem hν hν')
    · rcases Nat.even_or_odd' d with ⟨a, rfl | rfl⟩
      · obtain ⟨q, hq, ν', hν', rfl⟩ := hyo (j - a) (by omega)
        exact ⟨q, hq, x * ν', mul_mem (hxe a rfl) hν', by ring⟩
      · obtain ⟨p, hp, ν, hν, rfl⟩ := hxo a rfl
        exact ⟨p, hp, ν * y, mul_mem hν (hye' (j - a) (by omega)), by ring⟩

open DirectSum in
private lemma decompose_even_mem_closure_two {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x : A}
    (hx : x ∈ Subsemiring.closure (𝒜 1 : Set A)) (k : ℕ) :
    (decompose 𝒜 x (2 * k) : A) ∈ Subsemiring.closure (𝒜 2 : Set A) := by
  classical
  rw [Subsemiring.mem_closure_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem μ hμ =>
    obtain ⟨m, hm, he, -⟩ := monomial_aux 𝒜 hμ
    by_cases h : m = 2 * k
    · subst h
      rw [decompose_of_mem_same 𝒜 hm]
      exact Submonoid.closure_le.2 (fun y hy => Subsemiring.subset_closure hy) (he k rfl)
    · rw [decompose_of_mem_ne 𝒜 hm h]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hx hy

open DirectSum TauCeti.GradedAlgebra in
private lemma veronese_sym_generated {X : Scheme.{u}} (E : QuasicoherentSheaf X) :
    (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj E) 2).obj.IsGeneratedInDegreeOne := by
  set A := (gradedSymmetricAlgebra X).obj E with hA
  rw [CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top]
  intro U hU
  set V := veroneseGradedAlgebra A 2 with hV
  set S := Algebra.adjoin Γ(X, U)
    ((V.obj.gradedSectionsGrading U 0 : Set (⨁ n, Γ(V.obj.X n, U))) ∪
    (V.obj.gradedSectionsGrading U 1 : Set (⨁ n, Γ(V.obj.X n, U)))) with hS
  have htop : Algebra.adjoin (A.obj.gradedSectionsGrading U 0)
      (A.obj.gradedSectionsGrading U 1 : Set (⨁ n, Γ(A.obj.X n, U))) = ⊤ :=
    CommMon.isGeneratedInDegreeOne_iff.1 (isGeneratedInDegreeOne_gradedSymmetricAlgebra E) U hU
  set f := (veroneseSectionMaps A 2).2 U with hf
  let T : Subsemiring (⨁ n, Γ(A.obj.X n, U)) :=
    (S.toSubsemiring.comap f.toRingHom).map
      (veronese (A.obj.gradedSectionsGrading U) 2).val.toRingHom
  have hT : Subsemiring.closure (A.obj.gradedSectionsGrading U 2 : Set (⨁ n, Γ(A.obj.X n, U))) ≤ T := by
    refine Subsemiring.closure_le.2 fun a ha => ?_
    have ha' : a ∈ A.obj.gradedSectionsGrading U (2 * 1) := by simpa using ha
    refine ⟨⟨a, mem_veronese_of_mem ha'⟩, ?_, rfl⟩
    exact Algebra.subset_adjoin (Or.inr (f.map_mem (mem_veroneseGrading.2 ha')))
  rw [eq_top_iff]
  rintro y -
  induction y using DirectSum.Decomposition.inductionOn (V.obj.gradedSectionsGrading U) with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | @homogeneous k y =>
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, rfl⟩ := DirectSum.mem_summand.mp hy
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Algebra.subset_adjoin (Or.inl hy)
    have hAppEq : ∀ {M N : X.Modules} (h : M = N) (x : Γ(M, U)),
        (eqToHom h.symm).app U ((eqToHom h).app U x) = x := by
      intro M N h x; subst h; rfl
    let z' : Γ(A.obj.X (2 * k), U) := (eqToHom (veronese_X A 2 k)).app U z
    have hx := A.obj.of_mem_gradedSectionsGrading (2 * k) z'
    have h1 := mem_closure_grade_one _ (by omega) htop hx
    have h2 := decompose_even_mem_closure_two _ h1 k
    rw [decompose_of_mem_same _ hx] at h2
    obtain ⟨v, hv, hvx⟩ := hT h2
    have hv' : v = ⟨_, mem_veronese_of_mem hx⟩ := Subtype.ext hvx
    subst hv'
    have := fromVer_of A U k z' (mem_veronese_of_mem hx)
    change f.toRingHom _ ∈ S at hv
    erw [this, hAppEq] at hv
    exact hv

/-- The degree-two Veronese algebra of a symmetric algebra is generated by its
degree-one part, so the canonical map is an epimorphism in every positive degree. -/
@[blueprint "quadratic_veronese_algebra_epi"]
theorem quadraticVeroneseAlgebraHom_epi {X : Scheme} (E : QuasicoherentSheaf X)
    (i : ℕ) (hi : 0 < i) : Epi ((quadraticVeroneseAlgebraHom E).hom.hom.hom i) := by
  have := epi_one' E
  have hq : ∀ (B : GradedQuasicoherentAlgebra X) (n : ℕ), (B.obj.X n).IsQuasicoherent :=
    fun B n => (isGradedQuasicoherentAlgebra_iff _).1 B.property n
  exact CommMon.epi_hom_hom_of_epi_one (quadraticVeroneseAlgebraHom E).hom
    (veronese_sym_generated E) i hi

end HodgeAtoms
