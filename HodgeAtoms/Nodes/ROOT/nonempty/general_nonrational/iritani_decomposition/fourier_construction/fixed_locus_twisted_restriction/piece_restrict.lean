module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphism.KerChart
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_node_kernel

public section
open CategoryTheory.Limits AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Stacks.AlgebraicGeometry.KerChart
namespace HodgeAtoms


/-- Ordered attachment points determine a unique restriction of a glued
arrow to maps into the individual targets, even over a nonreduced base. -/
theorem bigJFixed_piece_restrict {S V T : Scheme.{0}} {q : V ⟶ T} {π : S ⟶ T} {n k : ℕ}
    {m : Fin (n+1) → ℕ} {W : Fin (n+1) → Scheme.{0}}
    (r : ∀ i, W i ⟶ T) (inc : ∀ i, W i ⟶ V) [∀ i, Mono (inc i)]
    (A B : ∀ i, PrestableMap (pullback.snd (r i) π) (m i))
    (G H : PrestableMap (pullback.snd q π) k) (u : Fin n ↪ Fin (m 0))
    (v : ∀ w : Fin n, Fin (m w.succ))
    (ι : ∀ i, (A i).curve.total ⟶ G.curve.total)
    (j : ∀ i, (B i).curve.total ⟶ H.curve.total)
    [∀ i, IsClosedImmersion (ι i)] [∀ i, IsClosedImmersion (j i)]
    (pG : ∀ i, ι i ≫ G.curve.toBase = (A i).curve.toBase)
    (pH : ∀ i, j i ≫ H.curve.toBase = (B i).curve.toBase)
    (hG : ∀ i, ι i ≫ G.map ≫ pullback.fst _ _ = (A i).map ≫ pullback.fst _ _ ≫ inc i)
    (hH : ∀ i, j i ≫ H.map ≫ pullback.fst _ _ = (B i).map ≫ pullback.fst _ _ ≫ inc i)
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
    (a₀ : Fin (m 0)) (ha : a₀ ∉ Set.range u)
    (E : G ≅ H)
    (ho : (A 0).curve.marking a₀ ≫ ι 0 ≫ E.hom.curve.hom = (B 0).curve.marking a₀ ≫ j 0)
    (hn : ∀ w (z : S), ((A 0).curve.marking (u w) ≫ ι 0 ≫ E.hom.curve.hom) z =
      ((B 0).curve.marking (u w) ≫ j 0) z) :
    ∃ e : ∀ i, A i ≅ B i, ∀ i, ι i ≫ E.hom.curve.hom = (e i).hom.curve.hom ≫ j i := by
  let e₀ : G.curve.total ≅ H.curve.total :=
    ⟨E.hom.curve.hom,E.inv.curve.hom,congrArg (fun f => f.curve.hom) E.hom_inv_id,
      congrArg (fun f => f.curve.hom) E.inv_hom_id⟩
  have eb : E.hom.curve.hom ≫ H.curve.toBase = G.curve.toBase := by
    rw [← H.w,← Category.assoc,E.hom.hom_comp_map,G.w]
  have lab := bigJFixed_star_node_kernel (fun i => (A i).curve) (fun i => (B i).curve)
    u v u v ι j hi hj univG univH _ _ pG pH a₀ a₀ ha ha e₀ eb ho hn
  let d (i) := isoOfKerEq (j i) (ι i ≫ E.hom.curve.hom) (lab i)
  have fac (i) : (d i).hom ≫ j i = ι i ≫ E.hom.curve.hom := isoOfKerEq_hom_comp ..
  have base (i) : (d i).hom ≫ (B i).curve.toBase = (A i).curve.toBase := by
    rw [← pH,← Category.assoc,fac,Category.assoc,eb,pG]
  have map (i) : (d i).hom ≫ (B i).map = (A i).map := by
    apply pullback.hom_ext
    · apply (cancel_mono (inc i)).mp
      simp only [Category.assoc]
      rw [← hH,← Category.assoc,fac,Category.assoc,← Category.assoc E.hom.curve.hom,
        E.hom.hom_comp_map,hG]
    · rw [Category.assoc,(B i).w,base,(A i).w]
  have nodes (w) :
      (A 0).curve.marking (u w) ≫ (d 0).hom = (B 0).curve.marking (u w) ∧
      (A w.succ).curve.marking (v w) ≫ (d w.succ).hom = (B w.succ).curve.marking (v w) := by
    let B' (i) : PrestableMap (𝟙 S) (m i) :=
      ⟨(B i).curve,(B i).curve.toBase,Category.comp_id _⟩
    let H' : PrestableMap (𝟙 S) k := ⟨H.curve,H.curve.toBase,Category.comp_id _⟩
    apply bigJFixed_star_node B' H' u v j hj univH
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

end HodgeAtoms
