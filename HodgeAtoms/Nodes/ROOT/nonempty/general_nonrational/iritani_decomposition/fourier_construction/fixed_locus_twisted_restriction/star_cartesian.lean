module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_iso
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A cartesian change on every piece induces a cartesian change on
the glued curve. Uniqueness on the pieces enforces composition. -/
theorem bigJFixed_star_cartesian {U V Q R : Scheme.{0}} {n : ℕ}
    {m : Fin (n+1) → ℕ} (A : ∀ i, PointedPrestableFamily U (m i))
    (B : ∀ i, PointedPrestableFamily V (m i))
    (u : Fin n → Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (p : Q ⟶ U) (q : R ⟶ V)
    (a : ∀ i, (A i).total ⟶ Q) (b : ∀ i, (B i).total ⟶ R)
    (ha : ∀ i, a i ≫ p = (A i).toBase) (hb : ∀ i, b i ≫ q = (B i).toBase)
    (na : ∀ w, (A 0).marking (u w) ≫ a 0 = (A w.succ).marking (v w) ≫ a w.succ)
    (nb : ∀ w, (B 0).marking (u w) ≫ b 0 = (B w.succ).marking (v w) ≫ b w.succ)
    (glue : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).total ⟶ Z),
      (∀ w, (A 0).marking (u w) ≫ f 0 = (A w.succ).marking (v w) ≫ f w.succ) →
      ∃! d : Q ⟶ Z, ∀ i, a i ≫ d = f i)
    (g : U ⟶ V)
    (bc : ∀ (j : ∀ i, pullback (B i).toBase g ⟶ pullback q g),
      (∀ i, j i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b i) →
      (∀ i, j i ≫ pullback.snd _ _ = pullback.snd _ _) →
      ∀ (Z : Scheme.{0}) (f : ∀ i, pullback (B i).toBase g ⟶ Z),
      (∀ w, ((B 0).pullback g).marking (u w) ≫ f 0 =
        ((B w.succ).pullback g).marking (v w) ≫ f w.succ) →
      ∃! d : pullback q g ⟶ Z, ∀ i, j i ≫ d = f i)
    (r : ∀ i, (A i).total ⟶ (B i).total)
    (hr : ∀ i, IsPullback (r i) (A i).toBase (B i).toBase g)
    (hm : ∀ i k, (A i).marking k ≫ r i = g ≫ (B i).marking k) :
    ∃! d : Q ⟶ R, (∀ i, a i ≫ d = r i ≫ b i) ∧ IsPullback d p q g := by
  let j := fun i => pullback.lift (pullback.fst (B i).toBase g ≫ b i)
    (pullback.snd _ _) (by rw [Category.assoc,hb]; exact pullback.condition)
  have jf (i) : j i ≫ pullback.fst q g = pullback.fst _ _ ≫ b i := pullback.lift_fst _ _ _
  have js (i) : j i ≫ pullback.snd q g = pullback.snd _ _ := pullback.lift_snd _ _ _
  let e := fun i => (hr i).isoPullback
  have marks (i k) : (A i).marking k ≫ (e i).hom = ((B i).pullback g).marking k := by
    apply pullback.hom_ext
    · rw [Category.assoc,IsPullback.isoPullback_hom_fst,hm]
      exact ((B i).pullback_marking_fst g k).symm
    · rw [Category.assoc,IsPullback.isoPullback_hom_snd,PointedPrestableFamily.marking_comp_toBase]
      exact (((B i).pullback g).marking_comp_toBase k).symm
  have nj (w) : ((B 0).pullback g).marking (u w) ≫ j 0 =
      ((B w.succ).pullback g).marking (v w) ≫ j w.succ := by
    apply pullback.hom_ext
    · rw [Category.assoc,jf,Category.assoc,jf,← Category.assoc,
        PointedPrestableFamily.pullback_marking_fst,← Category.assoc,
        PointedPrestableFamily.pullback_marking_fst,Category.assoc,nb,Category.assoc]
    · rw [Category.assoc,js,Category.assoc,js]
      exact (((B 0).pullback g).marking_comp_toBase _).trans
        (((B w.succ).pullback g).marking_comp_toBase _).symm
  obtain ⟨E,⟨he,hs⟩,_⟩ := bigJFixed_clutch_iso
    (fun w => (A 0).marking (u w)) (fun w => (A w.succ).marking (v w))
    (fun w => ((B 0).pullback g).marking (u w))
    (fun w => ((B w.succ).pullback g).marking (v w))
    a j na nj glue (bc j jf js) p (pullback.snd q g) (𝟙 U) e
    (fun w => marks _ _) (fun w => marks _ _) (fun i => by
      rw [Category.comp_id,ha,js,IsPullback.isoPullback_hom_snd])
  rw [Category.comp_id] at hs
  have h (i) : a i ≫ E.hom ≫ pullback.fst q g = r i ≫ b i := by
    rw [← Category.assoc,he,Category.assoc,jf,← Category.assoc,IsPullback.isoPullback_hom_fst]
  refine ⟨_,⟨h,IsPullback.of_iso_pullback ⟨?_⟩ E rfl hs⟩,fun d hd => ?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hs]
  · refine (glue R (fun i => r i ≫ b i) ?_).unique hd.1 h
    intro w
    rw [← Category.assoc,hm,← Category.assoc,hm,Category.assoc,nb,Category.assoc]
end HodgeAtoms
