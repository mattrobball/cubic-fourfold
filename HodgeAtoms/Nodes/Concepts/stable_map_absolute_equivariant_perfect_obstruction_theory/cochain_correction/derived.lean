module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public section
open CategoryTheory Limits

namespace HodgeAtoms
universe w v u

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]
  {J V C W : CochainComplex 𝒜 ℤ} (n : ℤ)

/-- A map of complexes injective on cohomology is injective on cohomology in the derived
category. -/
theorem derivedHomology_mono (l : V ⟶ J) [Mono (HomologicalComplex.homologyMap l n)] :
    Mono ((DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map l)) := by
  have h : (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map l) ≫
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app J =
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app V ≫
        HomologicalComplex.homologyMap l n :=
    (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.naturality l
  have : Mono ((DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map l) ≫
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app J) := by
    rw [h]
    exact mono_comp _ _
  exact mono_of_mono _ ((DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app J)

/-- A cohomology class killed by a map of complexes is killed in the derived category. -/
theorem derivedHomology_comp_zero (p : J ⟶ W) {K : 𝒜}
    (h : K ⟶ (DerivedCategory.homologyFunctor 𝒜 n).obj (DerivedCategory.Q.obj J))
    (hp : h ≫ ((DerivedCategory.homologyFunctorFactors 𝒜 n).app J).hom ≫
      HomologicalComplex.homologyMap p n = 0) :
    h ≫ (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map p) = 0 := by
  have hn : (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map p) ≫
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app W =
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app J ≫
        HomologicalComplex.homologyMap p n :=
    (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.naturality p
  rw [← cancel_mono ((DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app W), Category.assoc, hn,
    zero_comp]
  exact hp

/-- A retraction on cohomology identified through a quotient complex is so identified in the
derived category. -/
theorem derivedHomology_retraction (l : V ⟶ J) (q : V ⟶ C) {K : 𝒜}
    (r : (DerivedCategory.homologyFunctor 𝒜 n).obj (DerivedCategory.Q.obj J) ⟶ K)
    (e : C.homology n ≅ K)
    (h : HomologicalComplex.homologyMap l n ≫
        ((DerivedCategory.homologyFunctorFactors 𝒜 n).app J).inv ≫ r =
      HomologicalComplex.homologyMap q n ≫ e.hom) :
    ∃ e' : (DerivedCategory.homologyFunctor 𝒜 n).obj (DerivedCategory.Q.obj C) ≅ K,
      (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map l) ≫ r =
        (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map q) ≫ e'.hom := by
  have hl : (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map l) ≫
      ((DerivedCategory.homologyFunctorFactors 𝒜 n).app J).hom =
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app V ≫
        HomologicalComplex.homologyMap l n :=
    (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.naturality l
  have hq : (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map q) ≫
      ((DerivedCategory.homologyFunctorFactors 𝒜 n).app C).hom =
      (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.app V ≫
        HomologicalComplex.homologyMap q n :=
    (DerivedCategory.homologyFunctorFactors 𝒜 n).hom.naturality q
  refine ⟨(DerivedCategory.homologyFunctorFactors 𝒜 n).app C ≪≫ e, ?_⟩
  rw [Iso.trans_hom, reassoc_of% hq, ← h, ← reassoc_of% hl, Iso.hom_inv_id_assoc]

/-- In a degree where the complexes have no cohomology, a retract of it is identified with
the cohomology of the quotient complex. -/
theorem derivedHomology_retraction_zero (l : V ⟶ J) (q : V ⟶ C) {K : 𝒜}
    (h : K ⟶ (DerivedCategory.homologyFunctor 𝒜 n).obj (DerivedCategory.Q.obj J))
    (r : (DerivedCategory.homologyFunctor 𝒜 n).obj (DerivedCategory.Q.obj J) ⟶ K)
    (hr : h ≫ r = 𝟙 K) (hJ : IsZero (J.homology n)) (hC : IsZero (C.homology n)) :
    ∃ e' : (DerivedCategory.homologyFunctor 𝒜 n).obj (DerivedCategory.Q.obj C) ≅ K,
      (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map l) ≫ r =
        (DerivedCategory.homologyFunctor 𝒜 n).map (DerivedCategory.Q.map q) ≫ e'.hom := by
  have hJ' := hJ.of_iso ((DerivedCategory.homologyFunctorFactors 𝒜 n).app J)
  have hC' := hC.of_iso ((DerivedCategory.homologyFunctorFactors 𝒜 n).app C)
  have hK : IsZero K := (IsZero.iff_id_eq_zero K).mpr (by rw [← hr, hJ'.eq_of_tgt h 0, zero_comp])
  exact ⟨hC'.iso hK, hK.eq_of_tgt _ _⟩

end HodgeAtoms
