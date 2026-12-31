module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import StacksFrontier.Homology.Perfect.FiniteComplexEulerCharacteristic
public import StacksFrontier.Homology.DerivedCategory.KProjectiveHomotopyEquiv
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.alternating_rank_homotopy

public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped TensorProduct

namespace HodgeAtoms

/-- The alternating sum of ranks of the middle term of a distinguished triangle of bounded
finite free cochain complexes is the sum of the alternating sums of the outer terms. -/
theorem alternatingRank_eq_of_distTriang {R : Type 1} [CommRing R] [Nontrivial R]
    [HasDerivedCategory.{1} (ModuleCat.{1} R)]
    (T : Pretriangulated.Triangle (DerivedCategory (ModuleCat.{1} R))) (hT : T ∈ distTriang _)
    (F₁ F₂ F₃ : CochainComplex (ModuleCat.{1} R) ℤ)
    (free₁ : ∀ i, Module.Free R (F₁.X i) ∧ Module.Finite R (F₁.X i))
    (free₂ : ∀ i, Module.Free R (F₂.X i) ∧ Module.Finite R (F₂.X i))
    (free₃ : ∀ i, Module.Free R (F₃.X i) ∧ Module.Finite R (F₃.X i))
    (s : Finset ℤ)
    (zero₁ : ∀ i, i ∉ s → IsZero (F₁.X i)) (zero₂ : ∀ i, i ∉ s → IsZero (F₂.X i))
    (zero₃ : ∀ i, i ∉ s → IsZero (F₃.X i))
    (e₁ : T.obj₁ ≅ DerivedCategory.Q.obj F₁) (e₂ : T.obj₂ ≅ DerivedCategory.Q.obj F₂)
    (e₃ : T.obj₃ ≅ DerivedCategory.Q.obj F₃) :
    ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) =
      ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₁.X i) +
        ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₃.X i) := by
  classical
  let d : ℤ := s.sum (fun i => (i.natAbs : ℤ))
  have hLE_of_zero : ∀ {F : CochainComplex (ModuleCat.{1} R) ℤ},
      (∀ i, i ∉ s → IsZero (F.X i)) → F.IsStrictlyLE d := by
    intro F hzero
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    apply hzero
    intro his
    have h1 : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
    have h2 : (i.natAbs : ℤ) ≤ d :=
      Finset.single_le_sum (fun j _ => Int.natCast_nonneg (j.natAbs)) his
    omega
  have hLE₁ : F₁.IsStrictlyLE d := hLE_of_zero zero₁
  have hLE₂ : F₂.IsStrictlyLE d := hLE_of_zero zero₂
  have hLE₃ : F₃.IsStrictlyLE d := hLE_of_zero zero₃
  haveI : F₁.IsStrictlyLE d := hLE₁
  haveI : F₂.IsStrictlyLE d := hLE₂
  haveI : F₃.IsStrictlyLE d := hLE₃
  have hKproj_of : ∀ (F : CochainComplex (ModuleCat.{1} R) ℤ),
      (∀ i, Module.Free R (F.X i)) → F.IsStrictlyLE d → F.IsKProjective := by
    intro F hfree hLE
    have hproj : ∀ i, Projective (F.X i) := fun i => by
      haveI : Module.Free R (F.X i) := hfree i
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis R (F.X i))
    haveI : F.IsStrictlyLE d := hLE
    haveI : ∀ i, Projective (F.X i) := hproj
    exact CochainComplex.isKProjective_of_projective F d
  have hproj₁ : F₁.IsKProjective := hKproj_of F₁ (fun i => (free₁ i).1) hLE₁
  have hproj₂ : F₂.IsKProjective := hKproj_of F₂ (fun i => (free₂ i).1) hLE₂
  have hproj₃ : F₃.IsKProjective := hKproj_of F₃ (fun i => (free₃ i).1) hLE₃
  haveI : F₁.IsKProjective := hproj₁
  haveI : F₂.IsKProjective := hproj₂
  haveI : F₃.IsKProjective := hproj₃
  obtain ⟨u, hu⟩ := CochainComplex.IsKProjective.Q_map_surjective F₁ F₂
    (e₁.inv ≫ T.mor₁ ≫ e₂.hom)
  let S : Triangle (DerivedCategory (ModuleCat.{1} R)) :=
    DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)
  have hS : S ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished u
  have hS₁ : S.obj₁ = DerivedCategory.Q.obj F₁ := by
    change (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)).obj₁ =
      DerivedCategory.Q.obj F₁
    rfl
  have hS₂ : S.obj₂ = DerivedCategory.Q.obj F₂ := by
    change (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)).obj₂ =
      DerivedCategory.Q.obj F₂
    rfl
  have hS₃ : S.obj₃ = DerivedCategory.Q.obj (CochainComplex.mappingCone u) := by
    change (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)).obj₃ =
      DerivedCategory.Q.obj (CochainComplex.mappingCone u)
    rfl
  have hSm : S.mor₁ = DerivedCategory.Q.map u := by
    change (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)).mor₁ =
      DerivedCategory.Q.map u
    rfl
  let e₁S : T.obj₁ ≅ S.obj₁ := e₁ ≪≫ eqToIso hS₁.symm
  let e₂S : T.obj₂ ≅ S.obj₂ := e₂ ≪≫ eqToIso hS₂.symm
  have hfac : T.mor₁ ≫ e₂S.hom = e₁S.hom ≫ S.mor₁ := by
    dsimp only [e₁S, e₂S]
    rw [hSm, hu]
    simp
  obtain ⟨c, hc₂, hc₃⟩ :=
    Pretriangulated.complete_distinguished_triangle_morphism T S hT hS
      e₁S.hom e₂S.hom hfac
  let q : T ⟶ S :=
    Pretriangulated.Triangle.homMk T S e₁S.hom e₂S.hom c hfac hc₂ hc₃
  have hq₁ : IsIso q.hom₁ := by
    have : q.hom₁ = e₁S.hom := rfl
    rw [this]; infer_instance
  have hq₂ : IsIso q.hom₂ := by
    have : q.hom₂ = e₂S.hom := rfl
    rw [this]; infer_instance
  have hq₃ : IsIso q.hom₃ := Pretriangulated.isIso₃_of_isIso₁₂ q hT hS hq₁ hq₂
  have iso3 : T.obj₃ ≅ S.obj₃ := asIso q.hom₃
  have e_cone : DerivedCategory.Q.obj F₃ ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCone u) :=
    e₃.symm ≪≫ iso3 ≪≫ eqToIso hS₃
  have hcone_free_fin : ∀ i, Module.Free R ((CochainComplex.mappingCone u).X i) ∧
      Module.Finite R ((CochainComplex.mappingCone u).X i) := by
    intro i
    have e : (CochainComplex.mappingCone u).X i ≅ F₁.X (i+1) ⊞ F₂.X i :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod u i (i+1) rfl
    let b := ModuleCat.biprodIsoProd (R := R) (F₁.X (i+1)) (F₂.X i)
    haveI hfree1 : Module.Free R (F₁.X (i+1)) := (free₁ (i+1)).1
    haveI hfin1 : Module.Finite R (F₁.X (i+1)) := (free₁ (i+1)).2
    haveI hfree2 : Module.Free R (F₂.X i) := (free₂ i).1
    haveI hfin2 : Module.Finite R (F₂.X i) := (free₂ i).2
    haveI : Module.Free R ↑(F₁.X (i+1) ⊞ F₂.X i) :=
      Module.Free.of_equiv b.symm.toLinearEquiv
    haveI : Module.Finite R ↑(F₁.X (i+1) ⊞ F₂.X i) :=
      Module.Finite.equiv b.symm.toLinearEquiv
    exact ⟨Module.Free.of_equiv e.symm.toLinearEquiv,
      Module.Finite.equiv e.symm.toLinearEquiv⟩
  have hLE_cone : (CochainComplex.mappingCone u).IsStrictlyLE d := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨F₁.isZero_of_isStrictlyLE d (i+1) (by omega),
      F₂.isZero_of_isStrictlyLE d i hi⟩
  haveI : (CochainComplex.mappingCone u).IsStrictlyLE d := hLE_cone
  have hproj_cone : (CochainComplex.mappingCone u).IsKProjective := by
    have hproj : ∀ i, Projective ((CochainComplex.mappingCone u).X i) := fun i => by
      haveI : Module.Free R ((CochainComplex.mappingCone u).X i) :=
        (hcone_free_fin i).1
      exact ModuleCat.projective_of_free
        (Module.Free.chooseBasis R ((CochainComplex.mappingCone u).X i))
    haveI : ∀ i, Projective ((CochainComplex.mappingCone u).X i) := hproj
    exact CochainComplex.isKProjective_of_projective _ d
  haveI : (CochainComplex.mappingCone u).IsKProjective := hproj_cone
  obtain ⟨he⟩ := Stacks.CochainComplex.IsKProjective.nonempty_homotopyEquiv_of_iso
    (K := F₃) (L := CochainComplex.mappingCone u) e_cone
  let t : Finset ℤ := s ∪ s.map (Equiv.addRight (-1 : ℤ)).toEmbedding
  have hzero_cone : ∀ i, i ∉ t → IsZero ((CochainComplex.mappingCone u).X i) := by
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    constructor
    · apply zero₁
      intro his
      apply hi
      apply Finset.mem_union.mpr
      right
      rw [Finset.mem_map]
      refine ⟨i+1, his, ?_⟩
      simp [Equiv.addRight]
    · apply zero₂
      intro his
      exact hi (Finset.mem_union.mpr (Or.inl his))
  have hF3_cone := homotopyEquiv_altFinrank_eq free₃ hcone_free_fin zero₃ hzero_cone he
  haveI : StrongRankCondition R := inferInstance
  have hcone_term (i : ℤ) : Module.finrank R ((CochainComplex.mappingCone u).X i) =
      Module.finrank R (F₁.X (i+1)) + Module.finrank R (F₂.X i) := by
    haveI hfree1 : Module.Free R (F₁.X (i+1)) := (free₁ (i+1)).1
    haveI hfin1 : Module.Finite R (F₁.X (i+1)) := (free₁ (i+1)).2
    haveI hfree2 : Module.Free R (F₂.X i) := (free₂ i).1
    haveI hfin2 : Module.Finite R (F₂.X i) := (free₂ i).2
    have e : (CochainComplex.mappingCone u).X i ≅ F₁.X (i+1) ⊞ F₂.X i :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod u i (i+1) rfl
    rw [e.toLinearEquiv.finrank_eq]
    rw [ModuleCat.finrank_biprod]
  have hsum2 : ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) =
      ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) := by
    apply (Finset.sum_subset ?_ ?_).symm
    · exact Finset.subset_union_left
    · intro i hi hni
      rw [ModuleCat.finrank_eq_zero_of_isZero (zero₂ i hni)]
      simp
  have hsum1 : ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (F₁.X (i+1)) =
      -∑ j ∈ s, (j.negOnePow : ℤ) * Module.finrank R (F₁.X j) := by
    have hsub : s.map (Equiv.addRight (-1 : ℤ)).toEmbedding ⊆ t :=
      Finset.subset_union_right
    have hsum_t_eq :
        ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (F₁.X (i+1)) =
        ∑ i ∈ s.map (Equiv.addRight (-1 : ℤ)).toEmbedding,
          (i.negOnePow : ℤ) * Module.finrank R (F₁.X (i+1)) := by
      apply (Finset.sum_subset hsub ?_).symm
      intro i hi hni
      have hzeroi : IsZero (F₁.X (i+1)) := by
        apply zero₁
        intro his
        apply hni
        rw [Finset.mem_map]
        refine ⟨i+1, his, ?_⟩
        simp [Equiv.addRight]
      rw [ModuleCat.finrank_eq_zero_of_isZero hzeroi]
      simp
    rw [hsum_t_eq]
    rw [Finset.sum_map]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hsign : (((j + (-1) : ℤ)).negOnePow : ℤ) = -(j.negOnePow : ℤ) := by
      have h := Int.negOnePow_succ (j + (-1))
      rw [show j + (-1) + 1 = j by ring] at h
      have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h
      simp only [Units.val_neg, Units.val_one] at h'
      omega
    have happly : (Equiv.toEmbedding (Equiv.addRight (-1 : ℤ))) j = j + (-1) := by
      simp [Equiv.addRight]
    have harg : j + (-1) + 1 = j := by ring
    rw [happly, hsign, harg]
    ring
  have hcone_sum :
      ∑ i ∈ t, (i.negOnePow : ℤ) *
        Module.finrank R ((CochainComplex.mappingCone u).X i) =
        ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) -
          ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₁.X i) := by
    calc
      ∑ i ∈ t, (i.negOnePow : ℤ) *
          Module.finrank R ((CochainComplex.mappingCone u).X i)
          = ∑ i ∈ t, ((i.negOnePow : ℤ) * Module.finrank R (F₁.X (i+1)) +
              (i.negOnePow : ℤ) * Module.finrank R (F₂.X i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hcone_term i, Nat.cast_add, mul_add]
      _ = (∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (F₁.X (i+1))) +
            ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) := by
            rw [Finset.sum_add_distrib]
      _ = -∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₁.X i) +
            ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) := by
            rw [hsum1, hsum2]
      _ = _ := by ring
  have hF3_eq : ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₃.X i) =
      ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₂.X i) -
        ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (F₁.X i) := by
    rw [hF3_cone, hcone_sum]
  omega

end HodgeAtoms
