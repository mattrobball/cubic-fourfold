module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.roof_extension
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.two_term_exact

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v w

/-- A specified derived isomorphism gives simultaneous extensions whose projections
agree on degree-one classes via that very isomorphism. -/
theorem twoTermDerivedExtension {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (C D : CochainComplex A ℤ)
    [C.IsStrictlyGE 0] [C.IsStrictlyLE 1] [D.IsStrictlyGE 0] [D.IsStrictlyLE 1]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D) :
    ∃ (W : A) (p : W ⟶ C.X 1) (q : W ⟶ D.X 1) (i : D.X 0 ⟶ W) (j : C.X 0 ⟶ W)
      (hi : i ≫ p = 0) (hj : j ≫ q = 0),
      (ShortComplex.mk i p hi).ShortExact ∧ (ShortComplex.mk j q hj).ShortExact ∧
      i ≫ q = D.d 0 1 ∧ j ≫ p = C.d 0 1 ∧
      derivedCycleClass C p ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
        (DerivedCategory.homologyFunctor A 1).map e.hom =
      derivedCycleClass D q ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) := by
  obtain ⟨K, hlo, hhi, s, hs, t, he⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE 0 1 e.hom
  have st : DerivedCategory.Q.map s ≫ e.hom = DerivedCategory.Q.map t := by
    rw [he, IsIso.hom_inv_id_assoc]
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso A s).mp hs
  have : QuasiIso t := by
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso A t).mp
    rw [← st]
    infer_instance
  have outside (L : CochainComplex A ℤ) [L.IsStrictlyGE 0] [L.IsStrictlyLE 1]
      (n : ℤ) (a : n ≠ 0) (b : n ≠ 1) : IsZero (L.X n) := by
    by_cases h : n < 0
    · exact L.isZero_of_isStrictlyGE 0 n h
    · exact L.isZero_of_isStrictlyLE 1 n (by omega)
  obtain ⟨ws, ss⟩ := shortExact_of_twoTerm_quasiIso s (outside K) (outside C)
  obtain ⟨wt, tt⟩ := shortExact_of_twoTerm_quasiIso t (outside K) (outside D)
  obtain ⟨W, p, q, i, j, k, hi, hj, si, sj, iq, jp, kp, kq, hep⟩ :=
    roofExtension (K.d 0 1) (C.d 0 1) (D.d 0 1) (s.f 0) (s.f 1) (t.f 0) (t.f 1)
      ws wt ss tt
  refine ⟨W, p, q, i, j, hi, hj, si, sj, iq, jp, ?_⟩
  have boundary (L : CochainComplex A ℤ) {T : A} (x : T ⟶ L.X 1)
      (hx : x ≫ L.d 1 2 = 0) (y : T ⟶ L.X 0) (hy : x = y ≫ L.d 0 1) :
      derivedCycleClass L x hx = 0 := by
    rw [derivedCycleClass_eq, cycleClass_eq,
      L.liftCycles_homologyπ_eq_zero_of_boundary x 2 (by simp) y hy, zero_comp]
  apply (cancel_epi (biprod.desc k (biprod.desc j i))).mp
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, ← Category.assoc,
      comp_derivedCycleClass, comp_derivedCycleClass]
    have hk : 𝟙 (K.X 1) ≫ K.d 1 2 = 0 := (outside K 2 (by decide) (by decide)).eq_of_tgt _ _
    rw [← derivedCycleClass_map s (𝟙 _) hk (y := k ≫ p) ((outside C 2 (by decide) (by decide)).eq_of_tgt _ _)
        (by rw [Category.id_comp, kp]),
      ← derivedCycleClass_map t (𝟙 _) hk (y := k ≫ q) ((outside D 2 (by decide) (by decide)).eq_of_tgt _ _)
        (by rw [Category.id_comp, kq]),
      Category.assoc, ← Functor.map_comp, st]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, ← Category.assoc,
        comp_derivedCycleClass, comp_derivedCycleClass,
        boundary C (j ≫ p) _ (𝟙 _) (by rw [jp, Category.id_comp]),
        boundary D (j ≫ q) _ 0 (by rw [hj, zero_comp]), zero_comp]
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, ← Category.assoc,
        comp_derivedCycleClass, comp_derivedCycleClass,
        boundary C (i ≫ p) _ 0 (by rw [hi, zero_comp]),
        boundary D (i ≫ q) _ (𝟙 _) (by rw [iq, Category.id_comp]), zero_comp]

end HodgeAtoms.Stack
