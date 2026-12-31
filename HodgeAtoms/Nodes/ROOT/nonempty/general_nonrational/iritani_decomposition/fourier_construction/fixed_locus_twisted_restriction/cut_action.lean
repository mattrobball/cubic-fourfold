module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A map carrying the labelled open into a second labelled open
restricts uniquely to their schematic closures. -/
theorem bigJFixed_cut_restrict {X Y C D : Scheme.{0}} (i : X ⟶ C) (j : Y ⟶ D)
    [IsClosedImmersion j] (U : C.Opens) (V : D.Opens) (hi : i.ker = U.ι.ker) (hj : j.ker = V.ι.ker)
    (e : C ⟶ D) (h : Set.MapsTo e U V) :
    ∃! d : X ⟶ Y, d ≫ j = i ≫ e := by
  have sub : Set.range (U.ι ≫ e) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨x,rfl⟩
    exact h x.property
  let k := IsOpenImmersion.lift V.ι (U.ι ≫ e) sub
  have eq : k ≫ V.ι = U.ι ≫ e := IsOpenImmersion.lift_fac ..
  have le : j.ker ≤ (i ≫ e).ker := by
    rw [hj,Scheme.Hom.ker_comp,hi,← Scheme.Hom.ker_comp,← eq]
    exact Scheme.Hom.le_ker_comp _ _
  exact ⟨IsClosedImmersion.lift j _ le,IsClosedImmersion.lift_fac ..,
    fun d hd => (cancel_mono j).mp (hd.trans (IsClosedImmersion.lift_fac ..).symm)⟩

/-- Isomorphisms matching the punctured labels induce unique isomorphisms
of the closed pieces. -/
theorem bigJFixed_cut_equiv {X Y C D : Scheme.{0}} (i : X ⟶ C) (j : Y ⟶ D)
    [IsClosedImmersion i] [IsClosedImmersion j] (U : C.Opens) (V : D.Opens)
    (hi : i.ker = U.ι.ker) (hj : j.ker = V.ι.ker)
    (e : C ≅ D) (h : e.hom ⁻¹' (V : Set D) = (U : Set C)) :
    ∃! d : X ≅ Y, d.hom ≫ j = i ≫ e.hom := by
  obtain ⟨f,hf,_⟩ := bigJFixed_cut_restrict i j U V hi hj e.hom
    (by intro x hx; change x ∈ e.hom ⁻¹' (V : Set D); rw [h]; exact hx)
  have back : Set.MapsTo e.inv V U := by
    intro y hy
    rw [← h,Set.mem_preimage,← Scheme.Hom.comp_apply,e.inv_hom_id]
    exact hy
  obtain ⟨g,hg,_⟩ := bigJFixed_cut_restrict j i V U hj hi e.inv back
  have fg : f ≫ g = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hg,← Category.assoc,hf,Category.assoc,e.hom_inv_id,Category.comp_id,Category.id_comp]
  have gf : g ≫ f = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc,hf,← Category.assoc,hg,Category.assoc,e.inv_hom_id,Category.comp_id,Category.id_comp]
  exact ⟨⟨f,g,fg,gf⟩,hf,fun d hd => Iso.ext ((cancel_mono j).mp (hd.trans hf.symm))⟩

/-- A transformation of the original marked map preserving labels restricts
to pointed isomorphisms on both pieces with the same target transformation.
Preservation of the new marking follows from the intersection pullback. -/
theorem bigJFixed_cut_action {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ} (G H : PrestableMap q n)
    {m : Fin 2 → ℕ} (A B : ∀ w, PrestableMap q (m w + 1))
    (i : ∀ w, (A w).curve.total ⟶ G.curve.total) (j : ∀ w, (B w).curve.total ⟶ H.curve.total)
    [∀ w, IsClosedImmersion (i w)] [∀ w, IsClosedImmersion (j w)]
    (U : Fin 2 → G.curve.total.Opens) (W : Fin 2 → H.curve.total.Opens)
    (hi : ∀ w, (i w).ker = (U w).ι.ker) (hj : ∀ w, (j w).ker = (W w).ι.ker)
    (ma : ∀ w, i w ≫ G.map = (A w).map) (mb : ∀ w, j w ≫ H.map = (B w).map)
    (u : ∀ w, Fin (m w) → Fin n)
    (ua : ∀ w (b : Fin (m w)), (A w).curve.marking b.castSucc ≫ i w = G.curve.marking (u w b))
    (ub : ∀ w (b : Fin (m w)), (B w).curve.marking b.castSucc ≫ j w = H.curve.marking (u w b))
    (node : (A 0).curve.marking (Fin.last _) ≫ i 0 = (A 1).curve.marking (Fin.last _) ≫ i 1)
    (pb : IsPullback ((B 0).curve.marking (Fin.last _)) ((B 1).curve.marking (Fin.last _)) (j 0) (j 1))
    (e : G.curve ≅ H.curve) (a : V ⟶ V) (ha : e.hom.hom ≫ H.map = G.map ≫ a)
    (lab : ∀ w, e.hom.hom ⁻¹' (W w : Set H.curve.total) = (U w : Set G.curve.total)) :
    ∃! d : ∀ w, (A w).curve ≅ (B w).curve, ∀ w,
      (d w).hom.hom ≫ j w = i w ≫ e.hom.hom ∧ (d w).hom.hom ≫ (B w).map = (A w).map ≫ a := by
  let E := asIso e.hom.hom
  choose f hf using fun w => (bigJFixed_cut_equiv (i w) (j w) _ _ (hi w) (hj w) E (lab w)).exists
  have fac (w) : (f w).hom ≫ j w = i w ≫ e.hom.hom := hf w
  have base (w) : (f w).hom ≫ (B w).curve.toBase = (A w).curve.toBase := by
    rw [← (B w).w,← mb,Category.assoc (j w),H.w,
      ← Category.assoc,fac,Category.assoc,e.hom.hom_comp_toBase,← G.w,← Category.assoc,ma,(A w).w]
  let l (w) := (A w).curve.marking (Fin.last _) ≫ (f w).hom
  have matchNode : l 0 ≫ j 0 = l 1 ≫ j 1 := by
    unfold l
    rw [Category.assoc,fac,← Category.assoc,node,Category.assoc,Category.assoc,fac]
  let r := pb.lift (l 0) (l 1) matchNode
  have l₀ : r ≫ (B 0).curve.marking (Fin.last _) = l 0 := pb.lift_fst ..
  have l₁ : r ≫ (B 1).curve.marking (Fin.last _) = l 1 := pb.lift_snd ..
  have rid : r = 𝟙 _ := by
    calc
      r = (r ≫ (B 0).curve.marking (Fin.last _)) ≫ (B 0).curve.toBase := by simp
      _ = 𝟙 _ := by rw [l₀]; unfold l; rw [Category.assoc,base,PointedPrestableFamily.marking_comp_toBase]
  have marks (w) (b) : (A w).curve.marking b ≫ (f w).hom = (B w).curve.marking b := by
    cases b using Fin.lastCases with
    | last =>
      rw [rid,Category.id_comp] at l₀ l₁
      fin_cases w; exact l₀.symm; exact l₁.symm
    | cast b =>
      apply (cancel_mono (j w)).mp
      rw [Category.assoc,fac,← Category.assoc,ua,e.hom.marking_comp_hom,ub]
  let d (w) := PointedPrestableFamily.isoMk (f w) (base w) (marks w)
  have dh (w) : (d w).hom.hom = (f w).hom := PointedPrestableFamily.isoMk_hom_hom ..
  refine ⟨d,?_,?_⟩
  · intro w
    rw [dh]
    exact ⟨fac w,by rw [← mb,← Category.assoc,fac,Category.assoc,ha,← Category.assoc,ma]⟩
  · intro d' hd'
    funext w
    apply Iso.ext
    apply PointedPrestableFamily.hom_ext
    apply (cancel_mono (j w)).mp
    rw [dh,fac,(hd' w).1]

end HodgeAtoms
