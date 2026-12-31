module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A finite affine fiber of a representably étale morphism contains no distinct comparable
points. -/
@[blueprint "etale_finite_affine_fiber_specialization_eq"]
theorem etaleFiniteAffineFiber_specialization_eq {X : SchemePresheaf.{u}} {W : Scheme.{u}}
    (a : yoneda.obj W ⟶ X) (ha : MorphismProperty.presheaf @Etale a)
    {z y : W} (hzy : z ⤳ y)
    (hMap : Points.map a (schemePoint W z) = Points.map a (schemePoint W y))
    {U : Scheme.{u}} (j : U ⟶ W) (hU_aff : IsAffine U) (hj : IsOpenImmersion j)
    (hy : ∃ v : U, j v = y)
    (hfinite : {v : U | Points.map (yoneda.map j ≫ a) (schemePoint U v) =
      Points.map a (schemePoint W y)}.Finite) : z = y := by
  classical
  have _ := hU_aff
  let x := Points.map a (schemePoint W y)
  have hschemePoint_map {V T : Scheme.{u}} (f : V ⟶ T) (v : V) :
      Points.map (yoneda.map f) (schemePoint V v) = schemePoint T (f v) := by
    simp only [schemePoint_eq, Points.map_mk]
    refine Points.sound ⟨Spec (V.residueField v),
      ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap v), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f v).symm
  have hFieldSpec : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  let R := ha.rep.pullback a
  let s : R ⟶ W := ha.rep.fst' a
  let t : R ⟶ W := ha.rep.snd a
  have hpb : IsPullback (yoneda.map s) (yoneda.map t) a a := ha.rep.isPullback' a
  have hs : Etale s :=
    MorphismProperty.relative.property ha a (yoneda.map t) s hpb.flip
  have ht : Etale t :=
    MorphismProperty.relative.property ha a (yoneda.map s) t hpb
  have hLift : ∀ {u v : W},
      Points.map a (schemePoint W u) = Points.map a (schemePoint W v) →
      ∃ r : R, s r = u ∧ t r = v := by
    intro u v huv
    let xy : Spec (W.residueField u) ⟶ W := W.fromSpecResidueField u
    let xz : Spec (W.residueField v) ⟶ W := W.fromSpecResidueField v
    obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := X)
      (a := ⟨Spec (W.residueField u),
        ⟨W.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, a.app _ xy⟩)
      (b := ⟨Spec (W.residueField v),
        ⟨W.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩, a.app _ xz⟩)).1
      (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using huv)
    have hEq : a.app (op L) (i ≫ xy) = a.app (op L) (k ≫ xz) := by
      calc
        a.app (op L) (i ≫ xy)
            = a.app (op L) ((yoneda.obj W).map i.op xy) := by simp
        _ = X.map i.op (a.app (op (Spec (W.residueField u))) xy) := by
            simpa using (a.naturality_apply i.op xy)
        _ = X.map k.op (a.app (op (Spec (W.residueField v))) xz) := he
        _ = a.app (op L) ((yoneda.obj W).map k.op xz) := by
            simpa using (a.naturality_apply k.op xz).symm
        _ = a.app (op L) (k ≫ xz) := by simp
    have hnat : yoneda.map (i ≫ xy) ≫ a = yoneda.map (k ≫ xz) ≫ a := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    let ℓ : L ⟶ R := ha.rep.lift' (i ≫ xy) (k ≫ xz) hnat
    let pt : L := Classical.choice (hFieldSpec hL).2
    refine ⟨ℓ pt, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply ℓ (ha.rep.fst' a),
        ha.rep.lift'_fst (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply u (i pt)
    · rw [← Scheme.Hom.comp_apply ℓ (ha.rep.snd a),
        ha.rep.lift'_snd (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply v (k pt)
  have hStep : ∀ {z y : W}, z ⤳ y → z ≠ y →
      Points.map a (schemePoint W z) = Points.map a (schemePoint W y) →
      ∃ z' : W, z' ⤳ z ∧ z' ≠ z ∧
        Points.map a (schemePoint W z') = Points.map a (schemePoint W y) := by
    intro z y hzy hne hMap
    obtain ⟨r, hrs, hrt⟩ := hLift hMap
    obtain ⟨r', hr'r, hr't⟩ := Flat.generalizingMap t (hrt.symm ▸ hzy)
    let z' := s r'
    have hz'sp : z' ⤳ z := by
      simpa [z', hrs] using hr'r.map s.continuous
    have hz'map : Points.map a (schemePoint W z') =
        Points.map a (schemePoint W y) := by
      dsimp [z']
      calc
        Points.map a (schemePoint W (s r'))
            = Points.map a (Points.map (yoneda.map s) (schemePoint R r')) := by
                rw [hschemePoint_map]
        _ = Points.map (yoneda.map s ≫ a) (schemePoint R r') := by
              rw [← pointsMap_comp]
        _ = Points.map (yoneda.map t ≫ a) (schemePoint R r') := by
              rw [hpb.w]
        _ = Points.map a (Points.map (yoneda.map t) (schemePoint R r')) := by
              rw [pointsMap_comp]
        _ = Points.map a (schemePoint W (t r')) := by
              rw [hschemePoint_map]
        _ = Points.map a (schemePoint W z) := by rw [hr't]
        _ = Points.map a (schemePoint W y) := hMap
    have hz'ne : z' ≠ z := by
      intro heq
      have hs' : s r' = z := by simpa [z'] using heq
      have hrr : r' = r :=
        (s.isDiscrete_preimage_singleton z).eq_of_specializes hr'r hs' hrs
      exact hne (hr't.symm.trans ((congrArg t hrr).trans hrt))
    exact ⟨z', hz'sp, hz'ne, hz'map⟩
  by_contra hne
  let P : W × W → Prop := fun p =>
    p.2 ⤳ p.1 ∧ p.2 ≠ p.1 ∧
      Points.map a (schemePoint W p.1) = x ∧
      Points.map a (schemePoint W p.2) = x
  let hnext : ∀ p : {q : W × W // P q}, {q : W × W // P q} := fun p =>
    let ⟨⟨u, u'⟩, hsp, hne', hu, hu'⟩ := p
    let h := hStep hsp hne' (hu'.trans hu.symm)
    ⟨(u', h.choose), h.choose_spec.1, h.choose_spec.2.1, hu', h.choose_spec.2.2.trans hu⟩
  let p₀ : {q : W × W // P q} := ⟨(y, z), hzy, hne, rfl, hMap⟩
  let iter : ℕ → {q : W × W // P q} := fun n => Nat.rec p₀ (fun _ prev => hnext prev) n
  have hiter_fst : ∀ n, (iter (n + 1)).1.1 = (iter n).1.2 := fun n => by
    change (hnext (iter n)).1.1 = (iter n).1.2
    rcases iter n with ⟨⟨u, u'⟩, _⟩
    simp [hnext]
  let seq : ℕ → W := fun n => (iter n).1.1
  have hsp : ∀ n, seq (n + 1) ⤳ seq n := fun n => by
    change (iter (n + 1)).1.1 ⤳ (iter n).1.1
    rw [hiter_fst n]
    exact (iter n).2.1
  have hne_s : ∀ n, seq (n + 1) ≠ seq n := fun n => by
    change (iter (n + 1)).1.1 ≠ (iter n).1.1
    rw [hiter_fst n]
    exact (iter n).2.2.1
  have heq_s : ∀ n, Points.map a (schemePoint W (seq n)) = x :=
    fun n => (iter n).2.2.2.1
  have hle : ∀ {m n : ℕ}, m ≤ n → seq n ⤳ seq m := by
    intro m n hmn
    induction hmn with
    | refl => exact specializes_rfl
    | step _ ih => exact (hsp _).trans ih
  have hinj : Function.Injective seq := by
    intro m n hmn
    by_contra hmn_ne
    rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
    · have hback : seq m ⤳ seq (m + 1) := by
        have h := hle (Nat.succ_le_of_lt hlt)
        rw [← hmn] at h
        exact h
      exact hne_s m ((hsp m).antisymm hback).eq
    · have hback : seq n ⤳ seq (n + 1) := by
        have h := hle (Nat.succ_le_of_lt hgt)
        rw [← hmn.symm] at h
        exact h
      exact hne_s n ((hsp n).antisymm hback).eq
  have hVopen : IsOpen (Set.range j) := hj.base_open.isOpen_range
  have hyV : y ∈ Set.range j := by
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, hv⟩
  have hseqsp : ∀ n, seq n ⤳ y := by
    have hzero : seq 0 = y := by simp [seq, iter, p₀]
    intro n
    simpa [hzero] using hle (Nat.zero_le n)
  have hseq_mem : ∀ n, seq n ∈ Set.range j := fun n =>
    (hseqsp n).mem_open hVopen hyV
  let seqU : ℕ → U := fun n => Classical.choose (hseq_mem n)
  have hseqU : ∀ n, j (seqU n) = seq n := fun n => Classical.choose_spec (hseq_mem n)
  have hinjU : Function.Injective seqU := by
    intro m n hmn
    apply hinj
    calc
      seq m = j (seqU m) := (hseqU m).symm
      _ = j (seqU n) := congrArg j hmn
      _ = seq n := hseqU n
  have hmem : ∀ n, seqU n ∈
      {v : U | Points.map (yoneda.map j ≫ a) (schemePoint U v) = x} := by
    intro n
    change Points.map (yoneda.map j ≫ a) (schemePoint U (seqU n)) = x
    calc
      Points.map (yoneda.map j ≫ a) (schemePoint U (seqU n))
          = Points.map a (Points.map (yoneda.map j) (schemePoint U (seqU n))) :=
            pointsMap_comp _ _ _
      _ = Points.map a (schemePoint W (j (seqU n))) := by rw [hschemePoint_map]
      _ = x := by rw [hseqU n]; exact heq_s n
  exact Set.infinite_of_injective_forall_mem hinjU hmem hfinite

end HodgeAtoms.Stack
