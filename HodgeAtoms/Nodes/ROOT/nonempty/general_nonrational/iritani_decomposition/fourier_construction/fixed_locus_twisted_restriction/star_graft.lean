module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Reattach a stable branch at an unoccupied central slot. Original
inputs on branches still avoid the centre, and the other free slots
remain free. -/
theorem bigJFixed_star_graft {S : Scheme.{0}} {Y F : Over S} {i : F ⟶ Y}
    {B : Over S} [Nonempty B.left] {m l k : ℕ}
    (G : MarkedMapObject Y.hom B.hom (m+1))
    (P : MarkedMapObject Y.hom B.hom (l+1))
    (Q : MarkedMapObject Y.hom B.hom (k+1))
    (d : BigJFixedStarFamily i (B := B) P)
    (avoid : ∀ j (b : Fin (d.count j)) (x : B.left),
      d.right j ((d.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range d.left)
    (w : Fin d.slots) (free : w ∉ Set.range d.slot)
    (a : Fin l) (node : d.centre.of.obj.curve.marking w.castSucc ≫ d.left =
      P.of.obj.curve.marking a.castSucc)
    (st : Q.of.obj.IsStableMap)
    (p : P.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (q : Q.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (po : IsPushout (P.of.obj.curve.marking a.castSucc) (Q.of.obj.curve.marking (Fin.last _)) p q)
    (pb : p ≫ G.of.obj.curve.toBase = P.of.obj.curve.toBase)
    (qb : q ≫ G.of.obj.curve.toBase = Q.of.obj.curve.toBase)
    (pm : p ≫ G.of.obj.map ≫ pullback.fst _ _ = P.of.obj.map ≫ pullback.fst _ _)
    (qm : q ≫ G.of.obj.map ≫ pullback.fst _ _ = Q.of.obj.map ≫ pullback.fst _ _)
    (out : P.of.obj.curve.marking (Fin.last _) ≫ p = G.of.obj.curve.marking (Fin.last _))
    (marks : ∀ t : B.left ⟶ G.of.obj.curve.total,
      (∃ b : Fin m, G.of.obj.curve.marking b.castSucc = t) ↔
      (∃ b : Fin l, b ≠ a ∧ P.of.obj.curve.marking b.castSucc ≫ p = t) ∨
        ∃ b : Fin k, Q.of.obj.curve.marking b.castSucc ≫ q = t) :
    ∃ D : BigJFixedStarFamily i (B := B) G,
      (∀ j (b : Fin (D.count j)) (x : B.left),
        D.right j ((D.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range D.left) ∧
      (∀ H : ∀ {n : ℕ}, MarkedMapObject Y.hom B.hom (n+1) → Prop,
        H Q → (∀ j, H (d.arm j)) → ∀ j, H (D.arm j)) ∧
      ∀ b : Fin l, b ≠ a →
      (∃ v : Fin d.slots, v ∉ Set.range d.slot ∧
        d.centre.of.obj.curve.marking v.castSucc ≫ d.left = P.of.obj.curve.marking b.castSucc) →
      ∃ v : Fin D.slots, v ∉ Set.range D.slot ∧
        D.centre.of.obj.curve.marking v.castSucc ≫ D.left =
          P.of.obj.curve.marking b.castSucc ≫ p := by
  have ci : IsClosedImmersion (P.of.obj.curve.marking a.castSucc) :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (P.of.obj.curve.marking_comp_toBase _)
  have cj : IsClosedImmersion (Q.of.obj.curve.marking (Fin.last k)) :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (Q.of.obj.curve.marking_comp_toBase _)
  obtain ⟨cp,cq,sq,_⟩ := pushoutBasic_A4 (S := S) po
  have cd := d.closed
  have fin := d.finite
  let slot : Option d.I ↪ Fin d.slots :=
    ⟨(fun j => j.elim w d.slot),by
      intro j j' e
      cases j <;> cases j'
      · rfl
      · exact (free ⟨_,e.symm⟩).elim
      · exact (free ⟨_,e⟩).elim
      · exact congrArg some (d.slot.injective e)⟩
  let count := fun j : Option d.I => j.elim k d.count
  let arm : ∀ j, MarkedMapObject Y.hom B.hom (count j + 1) :=
    fun j => match j with
    | none => Q
    | some u => d.arm u
  let right : ∀ j, (arm j).of.obj.curve.total ⟶ G.of.obj.curve.total :=
    fun j => match j with
    | none => q
    | some u => d.right u ≫ p
  have eqfree (v : Fin d.slots) : v ∉ Set.range slot ↔ v ≠ w ∧ v ∉ Set.range d.slot := by
    constructor
    · exact fun h => ⟨fun he => h ⟨none,he.symm⟩,fun ⟨u,hu⟩ => h ⟨some u,hu⟩⟩
    · rintro ⟨hn,h⟩ ⟨_|u,he⟩
      · exact hn he.symm
      · exact h ⟨u,he⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty B.left)
  have inj {r} (C : PointedPrestableFamily B.left r) {j j' : Fin r}
      (h : C.marking j = C.marking j') : j = j' := by
    by_contra ne
    exact Set.disjoint_left.mp (C.pairwise_disjoint_range ne) ⟨x,rfl⟩ ⟨x,by rw [h]⟩
  have keep {b : Fin l} (ne : b ≠ a) {v : Fin d.slots}
      (hv : v ∉ Set.range d.slot)
      (he : d.centre.of.obj.curve.marking v.castSucc ≫ d.left = P.of.obj.curve.marking b.castSucc) :
      v ∉ Set.range slot := by
    refine (eqfree v).mpr ⟨?_,hv⟩
    rintro rfl
    exact ne (Fin.castSucc_injective _ (inj _ (he.symm.trans node)))
  have inputs (t : B.left ⟶ G.of.obj.curve.total) :
      (∃ b : Fin m, G.of.obj.curve.marking b.castSucc = t) ↔
      (∃ v : Fin d.slots, v ∉ Set.range slot ∧
        d.centre.of.obj.curve.marking v.castSucc ≫ d.left ≫ p = t) ∨
      ∃ j, ∃ b : Fin (count j), (arm j).of.obj.curve.marking b.castSucc ≫ right j = t := by
    rw [marks]
    constructor
    · rintro (⟨b,ne,rfl⟩|⟨b,rfl⟩)
      · rcases (d.inputs _).mp ⟨b,rfl⟩ with ⟨v,hv,he⟩|⟨j,u,he⟩
        · exact .inl ⟨v,keep ne hv he,by rw [← Category.assoc,he]⟩
        · exact .inr ⟨some j,u,(Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) he)⟩
      · exact .inr ⟨none,b,rfl⟩
    · rintro (⟨v,hv,rfl⟩|⟨_|j,b,rfl⟩)
      · obtain ⟨ne,old⟩ := (eqfree v).mp hv
        obtain ⟨b,hb⟩ := (d.inputs _).mpr (.inl ⟨v,old,rfl⟩)
        refine .inl ⟨b,?_,by rw [hb,Category.assoc]⟩
        rintro rfl
        exact ne (Fin.castSucc_injective _ (inj _ ((cancel_mono d.left).mp (hb.symm.trans node.symm))))
      · exact .inr ⟨b,rfl⟩
      · obtain ⟨u,hu⟩ := (d.inputs _).mpr (.inr ⟨j,b,rfl⟩)
        refine .inl ⟨u,?_,(congrArg (· ≫ p) hu).trans (Category.assoc _ _ _)⟩
        rintro rfl
        exact avoid j b x ⟨_,congrArg (fun t : B.left ⟶ P.of.obj.curve.total => t x) (node.trans hu)⟩
  let D : BigJFixedStarFamily i (B := B) G :=
    { slots := d.slots
      I := Option d.I
      finite := inferInstance
      slot := slot
      centre := d.centre
      count := count
      arm := arm
      stable := d.stable
      stableArm := by rintro (_|j); exact st; exact d.stableArm j
      left := d.left ≫ p
      right := right
      closed := inferInstance
      closedArm := by
        rintro (_|j)
        · exact cq
        · have := d.closedArm j
          exact inferInstanceAs (IsClosedImmersion (d.right j ≫ p))
      base := by rw [Category.assoc,pb,d.base]
      baseArm := by
        rintro (_|j)
        · exact qb
        · exact (Category.assoc _ _ _).trans ((congrArg (d.right j ≫ ·) pb).trans (d.baseArm j))
      map := by rw [Category.assoc,pm,d.map]
      mapArm := by
        rintro (_|j)
        · exact qm
        · exact (Category.assoc _ _ _).trans ((congrArg (d.right j ≫ ·) pm).trans (d.mapArm j))
      output := by rw [← Category.assoc,d.output,out]
      attach := by
        rintro (_|j)
        · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) node).trans po.w)
        · exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ p) (d.attach j)).trans (Category.assoc _ _ _))
      inputs := inputs
      glue := by
        intro Z u v h
        obtain ⟨a',⟨au,av⟩,uniq⟩ := d.glue Z u (fun j => v (some j)) (fun j => h (some j))
        have eq : P.of.obj.curve.marking a.castSucc ≫ a' =
            Q.of.obj.curve.marking (Fin.last k) ≫ v none := by
          rw [← node,Category.assoc,au]
          exact h none
        let f := po.desc a' (v none) eq
        have pf : p ≫ f = a' := po.inl_desc _ _ _
        have qf : q ≫ f = v none := po.inr_desc _ _ _
        refine ⟨f,⟨by rw [Category.assoc,pf,au],?_⟩,?_⟩
        · rintro (_|j)
          · exact qf
          · exact (Category.assoc _ _ _).trans ((congrArg (d.right j ≫ ·) pf).trans (av j))
        · rintro b ⟨bu,bv⟩
          apply po.hom_ext
          · rw [pf]
            exact uniq _ ⟨(Category.assoc _ _ _).symm.trans bu,
              fun j => (Category.assoc _ _ _).symm.trans (bv (some j))⟩
          · exact (bv none).trans qf.symm }
  refine ⟨D,?_,?_,?_⟩
  · rintro (_|j) b y ⟨z,hz⟩
    · have ht : Q.of.obj.curve.marking b.castSucc y ∈ q ⁻¹' Set.range p := ⟨d.left z,hz⟩
      rw [← Stacks.Chow.range_eq_preimage_range_of_isPullback sq.flip] at ht
      exact Set.disjoint_left.mp (Q.of.obj.curve.pairwise_disjoint_range (Fin.castSucc_ne_last b))
        ⟨y,rfl⟩ ht
    · exact avoid j b y ⟨z,p.isClosedEmbedding.injective hz⟩
  · intro H hQ hd
    rintro (_|j)
    · exact hQ
    · exact hd j
  · rintro b ne ⟨v,hv,he⟩
    exact ⟨v,keep ne hv he,(Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) he)⟩
end HodgeAtoms
