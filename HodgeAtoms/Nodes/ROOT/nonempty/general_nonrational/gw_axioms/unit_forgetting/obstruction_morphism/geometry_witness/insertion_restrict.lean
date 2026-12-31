module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.contraction_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_aux
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Comma.Over

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The locus in the universal curve where insertion avoids all auxiliary markings. -/
@[blueprint "HodgeAtoms.Stack.insertion_avoid_open"]
theorem insertion_avoid_open {S : Scheme.{0}} {n r : ℕ}
    (D : PointedPrestableFamily S r) (e : Fin n ↪ Fin r) :
    ∃ U : D.total.Opens, ∀ x : D.total, x ∈ U ↔
      ∀ j, x ∈ Set.range (D.marking j) → j ∈ Set.range e := by
  classical
  let J := {j : Fin r // j ∉ Set.range e}
  have hc : IsClosed (⋃ j : J, Set.range (D.marking j.val)) := by
    apply isClosed_iUnion_of_finite
    intro j
    have := Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (D.marking_comp_toBase j.val)
    exact (D.marking j.val).isClosedEmbedding.isClosed_range
  refine ⟨⟨_,hc.isOpen_compl⟩, fun x => ?_⟩
  change x ∉ (⋃ j : J, Set.range (D.marking j.val)) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · intro hx j hj
    by_contra h
    exact hx ⟨⟨j,h⟩,hj⟩
  · rintro h ⟨j,hj⟩
    exact j.property (h _ hj)

/-- On the complement of the auxiliary markings, the stable contraction
restricts to an insertion of n-pointed prestable curves. -/
@[blueprint "HodgeAtoms.Stack.insertion_restrict_chart"]
theorem insertion_restrict_chart {n r : ℕ} (hr : 3 ≤ r)
    (M' : Over (Spec (.of ℂ))) (U' : universalStableMarkedCurve M' (r + 1))
    (M : Over (Spec (.of ℂ))) (U : universalStableMarkedCurve M r)
    (e : Fin n ↪ Fin r) (d : Fin (n+1) ↪ Fin (r+1))
    (h0 : d 0 = 0) (hs : ∀ j, d j.succ = (e j).succ) :
    let P := U'.family.obj.of.obj.curve
    let D := U.family.obj.of.obj.curve
    ∃ (V : D.total.Opens) (a : V.toScheme ⟶ M'.left),
      IsOpenImmersion a ∧ a ≫ M'.hom = V.ι ≫ D.toBase ≫ M.hom ∧
      (∀ x : D.total, x ∈ V ↔ ∀ j, x ∈ Set.range (D.marking j) → j ∈ Set.range e) ∧
      ∃ (A : PointedPrestableFamily V.toScheme (n+1)) (B : PointedPrestableFamily V.toScheme n)
        (l : A.total ⟶ P.total) (v : B.total ⟶ D.total)
        (c : A.total ⟶ B.total) (hc : c ≫ B.toBase = A.toBase)
        (s : V.toScheme ⟶ B.total) (hs' : s ≫ B.toBase = 𝟙 _),
        GenusZero A.toBase ∧ GenusZero B.toBase ∧
        IsPullback l A.toBase P.toBase a ∧
        (∀ i, A.marking i ≫ l = a ≫ P.marking (d i)) ∧
        IsPullback v B.toBase D.toBase (V.ι ≫ D.toBase) ∧
        (∀ i, B.marking i ≫ v = (V.ι ≫ D.toBase) ≫ D.marking (e i)) ∧
        s ≫ v = V.ι ∧
        extraMarkFiberDescription (Nat.succ_pos n)
          (PrestableMap.const (q := 𝟙 V.toScheme) A (𝟙 _) (by simp))
          (PrestableMap.const (q := 𝟙 V.toScheme) B (𝟙 _) (by simp)) (Iso.refl _) c hc s hs' := by
  intro P D
  obtain ⟨i,_,_,_,_,_,_,_,_,_,_,hnat⟩ :=
    stableMarkedCurve_contraction_chart r hr M' U' M U (Equiv.refl _)
  obtain ⟨V,hV⟩ := insertion_avoid_open D e
  let T : Over (Spec (.of ℂ)) := Over.mk (V.ι ≫ D.toBase ≫ M.hom)
  let a : T ⟶ M' := (Over.homMk V.ι (by rfl) : T ⟶ Over.mk (D.toBase ≫ M.hom)) ≫ i.inv
  have ha : a.left ≫ i.hom.left = V.ι := by
    change (V.ι ≫ i.inv.left) ≫ i.hom.left = _
    rw [Category.assoc, ← Over.comp_left, i.inv_hom_id, Over.id_left]
    exact Category.comp_id V.ι
  have hop : IsOpenImmersion a.left := by
    change IsOpenImmersion (V.ι ≫ i.inv.left)
    infer_instance
  obtain ⟨A,B,l,v,c,hc,s,hsec,hA,hB,hl,hlm,hv,hvm,hsv,hx⟩ := hnat T a
  rw [ha] at hv hvm hsv
  refine ⟨V,a.left,hop,Over.w a,hV,A.reindex d,B.reindex e,l,v,c,hc,s,hsec,hA,hB,hl,
    fun j => hlm (d j),hv,fun j => hvm (e j),hsv,extraMark_reindex A B c hc s hsec hx e d h0 hs ?_⟩
  intro x j hj
  have hm : V.ι x ∈ V := x.property
  apply (hV _).mp hm j
  refine ⟨(V.ι ≫ D.toBase) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hvm, Scheme.Hom.comp_apply, hj,
    ← Scheme.Hom.comp_apply, hsv]

end HodgeAtoms.Stack
