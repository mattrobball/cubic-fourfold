module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Decomposition of an abelian category along finitely many orthogonal pieces

`L i : A ⥤ B i` are exact functors with right adjoints `R i`, the counits are isomorphisms,
`L k (R i Y) = 0` for `i ≠ k`, and the `L i` jointly reflect isomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.OrthogonalPieces

universe v v' u u'

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type u} [Category.{v} A] [Abelian A] {ι : Type} [Finite ι]
  {B : ι → Type u'} [∀ i, Category.{v'} (B i)] [∀ i, Abelian (B i)]
  {L : ∀ i, A ⥤ B i} {R : ∀ i, B i ⥤ A} (adj : ∀ i, L i ⊣ R i)

omit [Finite ι] in
/-- The right adjoints of orthogonal pieces are exact. -/
theorem exact_map [∀ i, (L i).Additive] [∀ i, (R i).Additive]
    [∀ i, PreservesFiniteLimits (L i)] [∀ i, PreservesFiniteColimits (L i)]
    (hcounit : ∀ i (Y : B i), IsIso ((adj i).counit.app Y))
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (hL : JointlyReflectIsomorphisms L) (i : ι) (S : ShortComplex (B i)) (hS : S.Exact) :
    (S.map (R i)).Exact := by
  rw [hL.exact_iff]
  intro k
  by_cases h : i = k
  · subst h
    have := hcounit i
    let e : (S.map (R i)).map (L i) ≅ S :=
      ShortComplex.isoMk (asIso ((adj i).counit.app S.X₁)) (asIso ((adj i).counit.app S.X₂))
        (asIso ((adj i).counit.app S.X₃)) ((adj i).counit.naturality S.f).symm
        ((adj i).counit.naturality S.g).symm
    exact (ShortComplex.exact_iff_of_iso e).2 hS
  · exact ShortComplex.exact_of_isZero_X₂ _ (horth i k h S.X₂)

omit [Finite ι] in
/-- The right adjoints of orthogonal pieces preserve finite limits and finite colimits. -/
theorem preservesFiniteLimits_and_colimits [∀ i, (L i).Additive] [∀ i, (R i).Additive]
    [∀ i, PreservesFiniteLimits (L i)] [∀ i, PreservesFiniteColimits (L i)]
    (hcounit : ∀ i (Y : B i), IsIso ((adj i).counit.app Y))
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (hL : JointlyReflectIsomorphisms L) (i : ι) :
    PreservesFiniteLimits (R i) ∧ PreservesFiniteColimits (R i) :=
  ((Functor.exact_tfae (R i)).out 2 4).1 (exact_map adj hcounit horth hL i)

/-- On piece `k` the projection of a sum of pieces to its `k`-th summand is an isomorphism. -/
theorem isIso_map_biproduct_π [∀ i, (L i).Additive]
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (Y : ∀ i, B i) (k : ι) :
    IsIso ((L k).map (biproduct.π (fun i => (R i).obj (Y i)) k)) := by
  classical
  have := Fintype.ofFinite ι
  let f := fun i => (R i).obj (Y i)
  have h₀ : ∀ i, i ≠ k → (L k).map (biproduct.π f i ≫ biproduct.ι f i) = 0 := fun i hi => by
    rw [(L k).map_comp, (horth i k hi (Y i)).eq_zero_of_tgt ((L k).map (biproduct.π f i)),
      zero_comp]
  have h₁ : (L k).map (biproduct.π f k ≫ biproduct.ι f k) = 𝟙 ((L k).obj (⨁ f)) := by
    have h := congrArg (fun g => (L k).map g) (biproduct.total (f := f))
    simp only [(L k).map_sum] at h
    rw [Finset.sum_eq_single k (fun i _ hi => h₀ i hi)
      (fun h => absurd (Finset.mem_univ k) h)] at h
    exact h.trans ((L k).map_id _)
  refine ⟨(L k).map (biproduct.ι f k), ((L k).map_comp _ _).symm.trans h₁, ?_⟩
  exact ((L k).map_comp _ _).symm.trans
    ((congrArg (L k).map (biproduct.ι_π_self f k)).trans ((L k).map_id _))

/-- Every object is the sum of its pieces: the map to the sum of the `R i (L i M)` given by the
units is an isomorphism. -/
theorem isIso_lift_unit [∀ i, (L i).Additive]
    (hcounit : ∀ i (Y : B i), IsIso ((adj i).counit.app Y))
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (hL : JointlyReflectIsomorphisms L) (M : A) :
    IsIso (biproduct.lift (f := fun i => (R i).obj ((L i).obj M)) fun i => (adj i).unit.app M) := by
  rw [hL.isIso_iff]
  intro k
  have h₁ := isIso_map_biproduct_π (L := L) (R := R) horth (fun i => (L i).obj M) k
  have h₂ : IsIso ((L k).map ((adj k).unit.app M)) := by
    have := hcounit k ((L k).obj M)
    have h : (L k).map ((adj k).unit.app M) = inv ((adj k).counit.app ((L k).obj M)) :=
      ((IsIso.eq_comp_inv _).2 ((adj k).left_triangle_components M)).trans (Category.id_comp _)
    rw [h]
    infer_instance
  have h₃ : (L k).map (biproduct.lift (f := fun i => (R i).obj ((L i).obj M))
      fun i => (adj i).unit.app M) ≫
      (L k).map (biproduct.π (fun i => (R i).obj ((L i).obj M)) k) =
        (L k).map ((adj k).unit.app M) := by
    rw [← (L k).map_comp, biproduct.lift_π]
  exact IsIso.of_isIso_fac_right h₃

/-- Every complex is the sum of its pieces. -/
theorem nonempty_complex_iso [∀ i, (L i).Additive] [∀ i, (R i).Additive]
    (hcounit : ∀ i (Y : B i), IsIso ((adj i).counit.app Y))
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (hL : JointlyReflectIsomorphisms L) (E : CochainComplex A ℤ) :
    Nonempty (E ≅ ⨁ fun i => ((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((L i).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) := by
  let u : ∀ i, E ⟶ ((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((L i).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) := fun i =>
    { f := fun n => (adj i).unit.app (E.X n)
      comm' := fun n m _ => ((adj i).unit.naturality (E.d n m)).symm }
  have h : ∀ n, IsIso ((biproduct.lift u).f n) := by
    intro n
    have h₀ := isIso_lift_unit adj hcounit horth hL (E.X n)
    let F := HomologicalComplex.eval A (ComplexShape.up ℤ) n
    let G := fun i => ((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((L i).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    have h₁ : F.map (biproduct.lift u) ≫ (F.mapBiproduct G).hom =
        biproduct.lift (f := fun i => (R i).obj ((L i).obj (E.X n)))
          fun i => (adj i).unit.app (E.X n) := by
      refine biproduct.hom_ext _ _ fun i => ?_
      rw [Functor.mapBiproduct_hom, Category.assoc]
      refine (congrArg (F.map (biproduct.lift u) ≫ ·) (biproduct.lift_π _ i)).trans ?_
      exact ((F.map_comp _ _).symm.trans (congrArg F.map (biproduct.lift_π u i))).trans
        (biproduct.lift_π (f := F.obj ∘ G) (fun i => (adj i).unit.app (E.X n)) i).symm
    have h₂ : IsIso (F.map (biproduct.lift u) ≫ (F.mapBiproduct G).hom) := by rw [h₁]; exact h₀
    exact IsIso.of_isIso_comp_right (F.map (biproduct.lift u)) (F.mapBiproduct G).hom
  have : IsIso (biproduct.lift u) := HomologicalComplex.Hom.isIso_of_components _
  exact ⟨asIso (biproduct.lift u)⟩

/-- A complex can be rebuilt from complexes on the pieces which are isomorphic to its
restrictions in the derived categories. -/
theorem nonempty_derived_iso [∀ i, (L i).Additive] [∀ i, (R i).Additive]
    [∀ i, PreservesFiniteLimits (L i)] [∀ i, PreservesFiniteColimits (L i)]
    [HasDerivedCategory A] [∀ i, HasDerivedCategory (B i)]
    (hcounit : ∀ i (Y : B i), IsIso ((adj i).counit.app Y))
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (hL : JointlyReflectIsomorphisms L) (E : CochainComplex A ℤ)
    (G : ∀ i, CochainComplex (B i) ℤ)
    (α : ∀ i, DerivedCategory.Q.obj (G i) ≅
      DerivedCategory.Q.obj (((L i).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) :
    Nonempty (DerivedCategory.Q.obj
      (⨁ fun i => ((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj (G i)) ≅
        DerivedCategory.Q.obj E) := by
  have hR := fun i => preservesFiniteLimits_and_colimits adj hcounit horth hL i
  have := fun i => (hR i).1
  have := fun i => (hR i).2
  obtain ⟨e⟩ := nonempty_complex_iso adj hcounit horth hL E
  let β : ∀ i, DerivedCategory.Q.obj (((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj (G i)) ≅
      DerivedCategory.Q.obj (((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((L i).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) := fun i =>
    ((R i).mapDerivedCategoryFactors.app (G i)).symm ≪≫
      (R i).mapDerivedCategory.mapIso (α i) ≪≫ (R i).mapDerivedCategoryFactors.app _
  have : HasFiniteBiproducts (DerivedCategory A) := HasFiniteBiproducts.of_hasFiniteProducts
  exact ⟨DerivedCategory.Q.mapBiproduct _ ≪≫ biproduct.mapIso β ≪≫
    (DerivedCategory.Q.mapBiproduct _).symm ≪≫ (DerivedCategory.Q.mapIso e).symm⟩

/-- Restricting a sum of complexes on the pieces to piece `k` gives back, in each degree, the
`k`-th complex. -/
theorem nonempty_restrict_X_iso [∀ i, (L i).Additive] [∀ i, (R i).Additive]
    (hcounit : ∀ i (Y : B i), IsIso ((adj i).counit.app Y))
    (horth : ∀ i k, i ≠ k → ∀ Y : B i, IsZero ((L k).obj ((R i).obj Y)))
    (G : ∀ i, CochainComplex (B i) ℤ) (k : ι) (n : ℤ) :
    Nonempty ((L k).obj
      ((⨁ fun i => ((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj (G i)).X n) ≅
        (G k).X n) := by
  have h₁ := isIso_map_biproduct_π (L := L) (R := R) horth (fun i => (G i).X n) k
  have h₂ := hcounit k ((G k).X n)
  exact ⟨(L k).mapIso ((HomologicalComplex.eval A (ComplexShape.up ℤ) n).mapBiproduct
      fun i => ((R i).mapHomologicalComplex (ComplexShape.up ℤ)).obj (G i)) ≪≫
    asIso ((L k).map (biproduct.π (fun i => (R i).obj ((G i).X n)) k)) ≪≫
      asIso ((adj k).counit.app ((G k).X n))⟩

end HodgeAtoms.OrthogonalPieces
