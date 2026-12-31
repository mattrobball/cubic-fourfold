module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_iso
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public section
open CategoryTheory.Limits AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

/-- Glue the ordered component arrows also when the centre has its own target. -/
theorem bigJFixed_projected_assembly {S V T : Scheme.{0}} {q : V ⟶ T} {π : S ⟶ T} {n k : ℕ}
    {m : Fin (n+1) → ℕ} {W : Fin (n+1) → Scheme.{0}}
    (r : ∀ i, W i ⟶ T) (inc : ∀ i, W i ⟶ V)
    (X Y : ∀ i, MarkedMapObject (r i) π (m i))
    (M N : MarkedMapObject q π k) :
    let A := fun i => (X i).of.obj
    let B := fun i => (Y i).of.obj
    let G := M.of.obj
    let H := N.of.obj
    ∀ (u : Fin n ↪ Fin (m 0))
    (v : ∀ w : Fin n, Fin (m w.succ))
    (ι : ∀ i, (A i).curve.total ⟶ G.curve.total)
    (j : ∀ i, (B i).curve.total ⟶ H.curve.total)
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
    (_f : ∀ i, X i ⟶ Y i),
    ∃ g : M ⟶ N, ∀ w, ((A 0).curve.marking (u w) ≫ ι 0) ≫ g.iso.hom.hom.curve.hom =
      (B 0).curve.marking (u w) ≫ j 0 := by
  intro A B G H u v ι j pG pH hG hH hi hj c a hmG hmH univG univH f
  let e : ∀ i, A i ≅ B i := fun i => (ObjectProperty.ι _).mapIso (f i).iso
  let d : ∀ i, (A i).curve.total ≅ (B i).curve.total := fun i =>
    asIso (e i).hom.curve.hom
  have comp (i) : ι i ≫ G.map ≫ 𝟙 _ = (d i).hom ≫ j i ≫ H.map := by
    rw [Category.comp_id]
    change _ = (e i).hom.curve.hom ≫ _
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,Category.assoc,hG,hH,
        ← Category.assoc (e i).hom.curve.hom,(e i).hom.hom_comp_map]
    · rw [Category.assoc,Category.assoc,Category.assoc,G.w,H.w,pG,pH]
      exact (e i).hom.curve.hom_comp_toBase.symm
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := bigJFixed_star_iso G H (𝟙 _) (Category.id_comp _)
    (fun w => (A 0).curve.marking (u w)) (fun w => (A w.succ).curve.marking (v w))
    (fun w => (B 0).curve.marking (u w)) (fun w => (B w.succ).curve.marking (v w))
    ι j hi hj univG univH d (fun w => (e 0).hom.curve.marking_comp_hom _)
    (fun w => (e w.succ).hom.curve.marking_comp_hom _) comp
    c (fun l => (A (c l)).curve.marking (a l)) hmG
    (fun l => by
      rw [← Category.assoc, show (d _).hom = (e (c l)).hom.curve.hom from rfl,
        (e (c l)).hom.curve.marking_comp_hom, hmH])
  rw [Category.comp_id] at hd
  let E := PrestableMap.isoMk D hd
  refine ⟨⟨ObjectProperty.isoMk _ E⟩,fun w => ?_⟩
  change _ ≫ E.hom.curve.hom = _
  rw [Category.assoc,show E.hom.curve = D.hom from PrestableMap.isoMk_hom_curve _ _,
    hD,← Category.assoc,show (d 0).hom = (e 0).hom.curve.hom from rfl,
    (e 0).hom.curve.marking_comp_hom]
end HodgeAtoms
