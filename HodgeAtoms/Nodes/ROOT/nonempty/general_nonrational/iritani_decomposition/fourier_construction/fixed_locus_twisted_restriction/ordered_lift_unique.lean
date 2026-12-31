module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public section
open CategoryTheory.Limits AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
/-- Given the independent arrows on a matching tower, the lifts of a
glued arrow preserving the output and ordered nodes form a singleton. -/
theorem bigJFixed_ordered_lift_unique {S V T : Scheme.{0}} {q : V ⟶ T} {π : S ⟶ T} {n k : ℕ}
    {m : Fin (n+1) → ℕ} {W : Fin (n+1) → Scheme.{0}}
    (r : ∀ i, W i ⟶ T) (inc : ∀ i, W i ⟶ V) [∀ i, Mono (inc i)]
    (X Y : ∀ i, MarkedMapObject (r i) π (m i))
    (M N : MarkedMapObject q π k) {D : Type*}
    (p : D → ∀ i, X i ⟶ Y i) (g : D → (M ⟶ N)) (hp : Function.Bijective p) :
    let A := fun i => (X i).of.obj
    let B := fun i => (Y i).of.obj
    let G := M.of.obj
    let H := N.of.obj
    ∀ (u : Fin n ↪ Fin (m 0))
    (v : ∀ w : Fin n, Fin (m w.succ))
    (ι : ∀ i, (A i).curve.total ⟶ G.curve.total)
    (j : ∀ i, (B i).curve.total ⟶ H.curve.total)
    [∀ i, IsClosedImmersion (ι i)] [∀ i, IsClosedImmersion (j i)]
    (_pG : ∀ i, ι i ≫ G.curve.toBase = (A i).curve.toBase)
    (_pH : ∀ i, j i ≫ H.curve.toBase = (B i).curve.toBase)
    (_hG : ∀ i, ι i ≫ G.map ≫ pullback.fst _ _ = (A i).map ≫ pullback.fst _ _ ≫ inc i)
    (_hH : ∀ i, j i ≫ H.map ≫ pullback.fst _ _ = (B i).map ≫ pullback.fst _ _ ≫ inc i)
    (_hi : ∀ w, (A 0).curve.marking (u w) ≫ ι 0 = (A w.succ).curve.marking (v w) ≫ ι w.succ)
    (_hj : ∀ w, (B 0).curve.marking (u w) ≫ j 0 = (B w.succ).curve.marking (v w) ≫ j w.succ)
    (c : Fin k → Fin (n+1)) (a : ∀ l, Fin (m (c l)))
    (_hmG : ∀ l, (A (c l)).curve.marking (a l) ≫ ι (c l) = G.curve.marking l)
    (_hmH : ∀ l, (B (c l)).curve.marking (a l) ≫ j (c l) = H.curve.marking l)
    (_univG : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).curve.total ⟶ Z),
      (∀ w, (A 0).curve.marking (u w) ≫ f 0 = (A w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : G.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i)
    (_univH : ∀ (Z : Scheme.{0}) (f : ∀ i, (B i).curve.total ⟶ Z),
      (∀ w, (B 0).curve.marking (u w) ≫ f 0 = (B w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! b : H.curve.total ⟶ Z, ∀ i, j i ≫ b = f i)
    (_full : ∀ i (y : Fin (m i)), (∃ l, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c l,a l⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩)
    (a₀ : Fin (m 0)) (_ha : a₀ ∉ Set.range u)
    (_compat : ∀ d i, ι i ≫ (g d).iso.hom.hom.curve.hom =
      (p d i).iso.hom.hom.curve.hom ≫ j i)
    (f : M ⟶ N)
    (_ho : (A 0).curve.marking a₀ ≫ ι 0 ≫ f.iso.hom.hom.curve.hom = (B 0).curve.marking a₀ ≫ j 0)
    (_hn : ∀ w (z : S), ((A 0).curve.marking (u w) ≫ ι 0 ≫ f.iso.hom.hom.curve.hom) z =
      ((B 0).curve.marking (u w) ≫ j 0) z), ∃! d, g d = f := by
  intro A B G H u v ι j _ _ pG pH hG hH hi hj c a hmG hmH univG univH full a₀ ha compat f ho hn
  let E : G ≅ H := ⟨f.iso.hom.hom,f.iso.inv.hom,
    congrArg (fun t => t.hom) f.iso.hom_inv_id, congrArg (fun t => t.hom) f.iso.inv_hom_id⟩
  obtain ⟨e,he⟩ := bigJFixed_piece_restrict r inc A B G H u v ι j pG pH hG hH hi hj
    c a hmG hmH univG univH full a₀ ha E ho hn
  let q' : ∀ i, X i ⟶ Y i := fun i => ⟨ObjectProperty.isoMk _ (e i)⟩
  obtain ⟨d,hd⟩ := hp.2 q'
  have fac (i) : ι i ≫ (g d).iso.hom.hom.curve.hom = ι i ≫ f.iso.hom.hom.curve.hom := by
    rw [compat,hd]
    exact (he i).symm
  refine ⟨d,?_,?_⟩
  · apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    refine (univG _ (fun i => ι i ≫ f.iso.hom.hom.curve.hom) ?_).unique fac (fun _ => rfl)
    intro w
    rw [← Category.assoc,hi,Category.assoc]
  · intro d' hd'
    apply hp.1
    funext i
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    apply (cancel_mono (j i)).mp
    rw [← compat,← compat,hd',fac]
end HodgeAtoms
