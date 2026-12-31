module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.two_term_exact
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedUnitSquare
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v w

/-- A morphism surjective on first cohomology gives a common cover of both
degree-one terms. Only the projection to the source has prescribed kernel. -/
theorem twoTermDerivedEpiExtension {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (C D : CochainComplex A ℤ)
    [C.IsStrictlyGE 0] [C.IsStrictlyLE 1] [D.IsStrictlyGE 0] [D.IsStrictlyLE 1]
    (e : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj D)
    [Epi ((DerivedCategory.homologyFunctor A 1).map e)] :
    ∃ (W : A) (p : W ⟶ C.X 1) (q : W ⟶ D.X 1) (i : D.X 0 ⟶ W)
      (hi : i ≫ p = 0), (ShortComplex.mk i p hi).ShortExact ∧ Epi q ∧
      i ≫ q = D.d 0 1 ∧
      derivedCycleClass C p ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
        (DerivedCategory.homologyFunctor A 1).map e =
      derivedCycleClass D q ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) := by
  obtain ⟨K, hlo, hhi, s, hs, t, he⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE 0 1 e
  have st : DerivedCategory.Q.map s ≫ e = DerivedCategory.Q.map t := by
    rw [he, IsIso.hom_inv_id_assoc]
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso A s).mp hs
  have outside (L : CochainComplex A ℤ) [L.IsStrictlyGE 0] [L.IsStrictlyLE 1]
      (n : ℤ) (a : n ≠ 0) (b : n ≠ 1) : IsZero (L.X n) := by
    by_cases h : n < 0
    · exact L.isZero_of_isStrictlyGE 0 n h
    · exact L.isZero_of_isStrictlyLE 1 n (by omega)
  obtain ⟨ws, ss⟩ := shortExact_of_twoTerm_quasiIso s (outside K) (outside C)
  let f := biprod.lift (K.d 0 1) (-s.f 0)
  let g := t.f 0
  let W := pushout f g
  let i : D.X 0 ⟶ W := pushout.inr f g
  let p : W ⟶ C.X 1 := pushout.desc (biprod.desc (s.f 1) (C.d 0 1)) 0
    (by rw [comp_zero]; exact ws)
  let q : W ⟶ D.X 1 := pushout.desc (biprod.desc (t.f 1) 0) (D.d 0 1)
    (by simp [f, g, biprod.lift_desc, t.comm])
  have hi : i ≫ p = 0 := pushout.inr_desc _ _ _
  have iq : i ≫ q = D.d 0 1 := pushout.inr_desc _ _ _
  have sp : (ShortComplex.mk i p hi).ShortExact :=
    Stacks.StacksDraft.DerivedUnitSquare.shortExact_pushout_inr
      (f := f) (g := g) (π := biprod.desc (s.f 1) (C.d 0 1)) (w := ws) (hS := ss)
  have boundary (L : CochainComplex A ℤ) {T : A} (x : T ⟶ L.X 1)
      (hx : x ≫ L.d 1 2 = 0) (y : T ⟶ L.X 0) (hy : x = y ≫ L.d 0 1) :
      derivedCycleClass L x hx = 0 := by
    rw [derivedCycleClass_eq, cycleClass_eq,
      L.liftCycles_homologyπ_eq_zero_of_boundary x 2 (by simp) y hy, zero_comp]
  have hc := (outside C 2 (by decide) (by decide)).eq_of_tgt (p ≫ C.d 1 2) 0
  have hd := (outside D 2 (by decide) (by decide)).eq_of_tgt (q ≫ D.d 1 2) 0
  have h : derivedCycleClass C p hc ≫ (DerivedCategory.homologyFunctor A 1).map e =
      derivedCycleClass D q hd := by
    apply pushout.hom_ext
    · apply biprod.hom_ext'
      · rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
          comp_derivedCycleClass, comp_derivedCycleClass]
        have hk : 𝟙 (K.X 1) ≫ K.d 1 2 = 0 := (outside K 2 (by decide) (by decide)).eq_of_tgt _ _
        rw [← derivedCycleClass_map s (𝟙 _) hk
              (y := (biprod.inl ≫ pushout.inl f g) ≫ p)
              ((outside C 2 (by decide) (by decide)).eq_of_tgt _ _) (by simp [p]),
            ← derivedCycleClass_map t (𝟙 _) hk
              (y := (biprod.inl ≫ pushout.inl f g) ≫ q)
              ((outside D 2 (by decide) (by decide)).eq_of_tgt _ _) (by simp [q]),
            Category.assoc, ← Functor.map_comp, st]
      · simp only [← Category.assoc, comp_derivedCycleClass]
        rw [boundary C _ _ (𝟙 _) (by simp [p]), boundary D _ _ 0 (by simp [q]), zero_comp]
    · rw [← Category.assoc, comp_derivedCycleClass, comp_derivedCycleClass,
        boundary C _ _ 0 (by simp [p]), boundary D _ _ (𝟙 _) (by simp [q]), zero_comp]
  refine ⟨W, p, q, i, hi, sp, ?_, iq, h⟩
  have : Epi p := sp.epi_g
  have : IsIso (C.iCycles 1) := C.isIso_iCycles 1 2 (by simp)
    ((outside C 2 (by decide) (by decide)).eq_of_tgt _ _)
  have : Epi (C.liftCycles p 2 (by simp) hc) := by
    have hl : C.liftCycles p 2 (by simp) hc = p ≫ inv (C.iCycles 1) := by
      apply (cancel_mono (C.iCycles 1)).mp
      simp
    rw [hl]
    infer_instance
  have : Epi (derivedCycleClass D q hd) := by
    rw [← h, derivedCycleClass_eq, cycleClass_eq]
    infer_instance
  apply Preadditive.epi_of_cancel_zero
  intro T a ha
  have da : D.d 0 1 ≫ a = 0 := by rw [← iq, Category.assoc, ha, comp_zero]
  let m := (DerivedCategory.homologyFunctorFactors A 1).hom.app D ≫
    D.descHomology a 0 (by simp) da
  have hm : derivedCycleClass D q hd ≫ m = 0 := by
    simp [derivedCycleClass_eq, cycleClass_eq, m, ha]
  have mz : m = 0 := (cancel_epi (derivedCycleClass D q hd)).mp (by rw [hm, comp_zero])
  have hz := congrArg (fun u => derivedCycleClass D (𝟙 _) ((outside D 2 (by decide)
    (by decide)).eq_of_tgt _ _) ≫ u) mz
  simpa [derivedCycleClass_eq, cycleClass_eq, m] using hz

end HodgeAtoms.Stack
