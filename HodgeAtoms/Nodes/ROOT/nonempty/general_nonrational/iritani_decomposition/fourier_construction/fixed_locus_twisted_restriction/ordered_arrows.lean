module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphism.KerChart
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_iso

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Stacks.AlgebraicGeometry.KerChart
namespace HodgeAtoms

/-- The retraction collapsing all branches onto their vertex flags
detects the unique common section of a branch and the vertex. -/
theorem bigJFixed_star_node {S V : Scheme.{0}} {q : V ⟶ S} {n k : ℕ}
    {m : Fin (n+1) → ℕ} (B : ∀ i, PrestableMap q (m i))
    (H : PrestableMap q k) (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (j : ∀ i, (B i).curve.total ⟶ H.curve.total) [∀ i, IsClosedImmersion (j i)]
    (hj : ∀ w, (B 0).curve.marking (u w) ≫ j 0 = (B w.succ).curve.marking (v w) ≫ j w.succ)
    (univH : ∀ (Z : Scheme.{0}) (f : ∀ i, (B i).curve.total ⟶ Z),
      (∀ w, (B 0).curve.marking (u w) ≫ f 0 = (B w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : H.curve.total ⟶ Z, ∀ i, j i ≫ b = f i)
    (w : Fin n) (x : S ⟶ (B 0).curve.total) (y : S ⟶ (B w.succ).curve.total)
    (hy : y ≫ (B w.succ).curve.toBase = 𝟙 _) (eq : x ≫ j 0 = y ≫ j w.succ) :
    x = (B 0).curve.marking (u w) ∧ y = (B w.succ).curve.marking (v w) := by
  let f : ∀ i, (B i).curve.total ⟶ (B 0).curve.total :=
    Fin.cases (𝟙 _) (fun z => (B z.succ).curve.toBase ≫ (B 0).curve.marking (u z))
  obtain ⟨r,hr,_⟩ := univH _ f (by intro z; simp [f])
  have hx : x = (B 0).curve.marking (u w) := by
    have e := congrArg (· ≫ r) eq
    rw [Category.assoc,hr,Category.assoc,hr] at e
    simpa [f,← Category.assoc,hy] using e
  exact ⟨hx,(cancel_mono (j w.succ)).mp (by rw [← eq,hx,hj])⟩

/-- Restriction exists for every isomorphism preserving the ordered
closed subschemes. Markings at all flags are forced by the incidences. -/
theorem bigJFixed_star_restrict {S V : Scheme.{0}} {q : V ⟶ S} {n k : ℕ}
    {m : Fin (n+1) → ℕ} (A B : ∀ i, PrestableMap q (m i))
    (G H : PrestableMap q k) (u : Fin n ↪ Fin (m 0))
    (v : ∀ w : Fin n, Fin (m w.succ))
    (ι : ∀ i, (A i).curve.total ⟶ G.curve.total)
    (j : ∀ i, (B i).curve.total ⟶ H.curve.total)
    [∀ i, IsClosedImmersion (ι i)] [∀ i, IsClosedImmersion (j i)]
    (hG : ∀ i, ι i ≫ G.map = (A i).map) (hH : ∀ i, j i ≫ H.map = (B i).map)
    (hi : ∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ)
    (hj : ∀ w, (B 0).curve.marking (u w) ≫ j 0 = (B w.succ).curve.marking (v w) ≫ j w.succ)
    (c : Fin k → Fin (n+1)) (a : ∀ l, Fin (m (c l)))
    (hmG : ∀ l, (A (c l)).curve.marking (a l) ≫ ι (c l) = G.curve.marking l)
    (hmH : ∀ l, (B (c l)).curve.marking (a l) ≫ j (c l) = H.curve.marking l)
    (univH : ∀ (Z : Scheme.{0}) (f : ∀ i, (B i).curve.total ⟶ Z),
      (∀ w, (B 0).curve.marking (u w) ≫ f 0 = (B w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : H.curve.total ⟶ Z, ∀ i, j i ≫ b = f i)
    (full : ∀ i (y : Fin (m i)), (∃ l, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c l,a l⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩)
    (E : G ≅ H) (lab : ∀ i, (j i).ker = (ι i ≫ E.hom.curve.hom).ker) :
    ∃ e : ∀ i, A i ≅ B i, ∀ i, ι i ≫ E.hom.curve.hom = (e i).hom.curve.hom ≫ j i := by
  let d (i) := isoOfKerEq (j i) (ι i ≫ E.hom.curve.hom) (lab i)
  have fac (i) : (d i).hom ≫ j i = ι i ≫ E.hom.curve.hom := isoOfKerEq_hom_comp ..
  have map (i) : (d i).hom ≫ (B i).map = (A i).map := by
    rw [← hH,← Category.assoc,fac,Category.assoc,E.hom.hom_comp_map,hG]
  have base (i) : (d i).hom ≫ (B i).curve.toBase = (A i).curve.toBase := by
    rw [← (B i).w,← Category.assoc,map,(A i).w]
  have nodes (w) :
      (A 0).curve.marking (u w) ≫ (d 0).hom = (B 0).curve.marking (u w) ∧
      (A w.succ).curve.marking (v w) ≫ (d w.succ).hom = (B w.succ).curve.marking (v w) := by
    apply bigJFixed_star_node B H u v j hj univH
    · rw [Category.assoc,base,PointedPrestableFamily.marking_comp_toBase]
    · rw [Category.assoc,fac,← Category.assoc,hi,Category.assoc,Category.assoc,fac]
  have mark (i) (b) : (A i).curve.marking b ≫ (d i).hom = (B i).curve.marking b := by
    rcases full i b with ⟨l,h⟩|⟨w,h⟩|⟨w,h⟩
    · cases h
      apply (cancel_mono (j (c l))).mp
      rw [Category.assoc,fac,← Category.assoc,hmG,E.hom.curve.marking_comp_hom,hmH]
    · cases h; exact (nodes w).1
    · cases h; exact (nodes w).2
  let e (i) := PointedPrestableFamily.isoMk (d i) (base i) (mark i)
  refine ⟨fun i => PrestableMap.isoMk (e i) (by
    unfold e; rw [PointedPrestableFamily.isoMk_hom_hom,map]),?_⟩
  intro i
  simp only [PrestableMap.isoMk_hom_curve,e,PointedPrestableFamily.isoMk_hom_hom,fac]

/-- The arrows of the ordered star, defined by preservation of the
individual closed subschemes, are exactly tuples of pointed map isomorphisms. -/
theorem bigJFixed_ordered_arrows {S V : Scheme.{0}} {q : V ⟶ S} {n k : ℕ}
    {m : Fin (n+1) → ℕ} (A B : ∀ i, PrestableMap q (m i))
    (G H : PrestableMap q k) (u : Fin n ↪ Fin (m 0))
    (v : ∀ w : Fin n, Fin (m w.succ))
    (ι : ∀ i, (A i).curve.total ⟶ G.curve.total)
    (j : ∀ i, (B i).curve.total ⟶ H.curve.total)
    [∀ i, IsClosedImmersion (ι i)] [∀ i, IsClosedImmersion (j i)]
    (hG : ∀ i, ι i ≫ G.map = (A i).map) (hH : ∀ i, j i ≫ H.map = (B i).map)
    (hi : ∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ)
    (hj : ∀ w, (B 0).curve.marking (u w) ≫ j 0 = (B w.succ).curve.marking (v w) ≫ j w.succ)
    (c : Fin k → Fin (n+1)) (a : ∀ l, Fin (m (c l)))
    (hmG : ∀ l, (A (c l)).curve.marking (a l) ≫ ι (c l) = G.curve.marking l)
    (hmH : ∀ l, (B (c l)).curve.marking (a l) ≫ j (c l) = H.curve.marking l)
    (univG : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
      (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : G.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i)
    (univH : ∀ (Z : Scheme.{0}) (f : ∀ i, (B i).curve.total ⟶ Z),
      (∀ w, (B 0).curve.marking (u w) ≫ f 0 = (B w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : H.curve.total ⟶ Z, ∀ i, j i ≫ b = f i)
    (full : ∀ i (y : Fin (m i)), (∃ l, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c l,a l⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩)
    : ∃ e : {E : G ≅ H // ∀ i, (j i).ker = (ι i ≫ E.hom.curve.hom).ker} ≃
        (∀ i, A i ≅ B i), ∀ E i, ι i ≫ E.val.hom.curve.hom = (e E i).hom.curve.hom ≫ j i := by
  let D := {E : G ≅ H // ∀ i, (j i).ker = (ι i ≫ E.hom.curve.hom).ker}
  choose cut restricts using fun E : D =>
    bigJFixed_star_restrict A B G H u v ι j hG hH hi hj c a hmG hmH univH full E.val E.property
  suffices hb : Function.Bijective cut from ⟨Equiv.ofBijective cut hb,restricts⟩
  constructor
  · intro E F h
    apply Subtype.ext
    apply Iso.ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    refine (univG H.curve.total (fun i => ι i ≫ E.val.hom.curve.hom) ?_).unique
      (fun _ => rfl) (fun i => by rw [restricts, restricts, h])
    intro w
    rw [← Category.assoc, hi, Category.assoc]
  · intro e
    let d : ∀ i, (A i).curve.total ≅ (B i).curve.total := fun i =>
      asIso (e i).hom.curve.hom
    obtain ⟨D, ⟨hD, hd⟩, -⟩ := bigJFixed_star_iso G H (𝟙 V) (Category.id_comp _)
      (fun w => (A 0).curve.marking (u w)) (fun w => (A w.succ).curve.marking (v w))
      (fun w => (B 0).curve.marking (u w)) (fun w => (B w.succ).curve.marking (v w))
      ι j hi hj univG univH d (fun w => (e 0).hom.curve.marking_comp_hom _)
      (fun w => (e w.succ).hom.curve.marking_comp_hom _)
      (fun i => by
        rw [Category.comp_id, hG, hH]
        exact (e i).hom.hom_comp_map.symm)
      c (fun l => (A (c l)).curve.marking (a l)) hmG
      (fun l => by
        rw [← Category.assoc, show (d _).hom = (e (c l)).hom.curve.hom from rfl,
          (e (c l)).hom.curve.marking_comp_hom, hmH])
    rw [Category.comp_id] at hd
    let E : G ≅ H := PrestableMap.isoMk D hd
    have lab (i) : (j i).ker = (ι i ≫ E.hom.curve.hom).ker := by
      unfold E
      rw [PrestableMap.isoMk_hom_curve,hD,Scheme.Hom.ker_comp_of_isIso]
    refine ⟨⟨E,lab⟩, ?_⟩
    funext i
    apply Iso.ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    apply (cancel_mono (j i)).mp
    rw [← restricts]
    simpa only [E, PrestableMap.isoMk_hom_curve, d, asIso_hom] using hD i
end HodgeAtoms
