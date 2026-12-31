module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.degree_reindex
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
public section
open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- A common geometric point determines the sum class of a projected
star over an arbitrary base. This includes the star without branches. -/
theorem bigJFixed_star_total (Y : SmoothProjectiveComplexVariety)
    (S : Over (Spec (.of ℂ))) {n k : ℕ} {m : Fin (n+1) → ℕ}
    (A : ∀ i, (markedMapSlicePseudofunctor Y.structureMap (m i)).obj (LocallyDiscrete.mk (op S)))
    (u : Fin (n) ↪ Fin (m 0)) (v : ∀ w : Fin (n), Fin (m w.succ))
    (he : ∀ w, (A 0).of.obj.ev (u w) = (A w.succ).of.obj.ev (v w))
    (d : Fin (n+1) → AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hd : ∀ i, markedMapDescendedDegreeOpen Y.structureMap (m i) S (A i) (d i) = ⊤)
    (G : (markedMapSlicePseudofunctor Y.structureMap k).obj (LocallyDiscrete.mk (op S)))
    (ι : ∀ i, (A i).of.obj.curve.total ⟶ G.of.obj.curve.total)
    (hm : ∀ i, ι i ≫ G.of.obj.map = (A i).of.obj.map)
    (hn : ∀ w, (A 0).of.obj.curve.marking (u w) ≫ ι 0 =
      (A w.succ).of.obj.curve.marking (v w) ≫ ι w.succ)
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).of.obj.curve.total ⟶ Z),
      (∀ w, (A 0).of.obj.curve.marking (u w) ≫ f 0 =
        (A w.succ).of.obj.curve.marking (v w) ≫ f w.succ) →
        ∃! b : G.of.obj.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i)
    (p : ComplexPoint S)
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hγ : markedMapDescendedDegreeOpen Y.structureMap k S G γ = ⊤) :
    ∑ i, d i = γ := by
  cases n with
  | succ n =>
    have h := bigJFixed_star_degree Y S A u v he d hd G ι hm hn univ
    exact (oneNode_fibreDegree_of_descendedDegreeOpen_top Y G _ h p).symm.trans
      (oneNode_fibreDegree_of_descendedDegreeOpen_top Y G _ hγ p)
  | zero =>
    have : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Fin.sum_univ_one]
    obtain ⟨g,hg,_⟩ := univ (A 0).of.obj.curve.total
      (fun i => eqToHom (congrArg (fun j => (A j).of.obj.curve.total) (Subsingleton.elim i 0)))
      (fun w => Fin.elim0 w)
    have hg₀ : ι 0 ≫ g = 𝟙 _ := hg 0
    have gh : g ≫ ι 0 = 𝟙 _ := by
      apply (univ _ ι hn).unique
      · intro i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [← Category.assoc,hg₀,Category.id_comp]
      · exact fun i => Category.comp_id _
    let a : Fin 0 ↪ Fin (m 0) := ⟨Fin.elim0,fun x => Fin.elim0 x⟩
    let b : Fin 0 ↪ Fin k := ⟨Fin.elim0,fun x => Fin.elim0 x⟩
    let B : MarkedMapObject Y.structureMap S.hom 0 :=
      ⟨⟨(A 0).of.obj.reindex a,(A 0).of.property⟩⟩
    let H : MarkedMapObject Y.structureMap S.hom 0 := ⟨⟨G.of.obj.reindex b,G.of.property⟩⟩
    have base : ι 0 ≫ G.of.obj.curve.toBase = (A 0).of.obj.curve.toBase := by
      rw [← G.of.obj.w,← Category.assoc,hm,(A 0).of.obj.w]
    let e : B.of.obj.curve ≅ H.of.obj.curve := PointedPrestableFamily.isoMk
      ⟨ι 0,g,hg₀,gh⟩ base (fun j => Fin.elim0 j)
    have map : e.hom.hom ≫ H.of.obj.map = B.of.obj.map := by
      unfold e
      erw [PointedPrestableFamily.isoMk_hom_hom]
      exact hm 0
    let f : B ≅ H := Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk e map))
    have hB := (oneNode_degree_reindex Y S (A 0) a (d 0)).trans (hd 0)
    have hH := (oneNode_degree_reindex Y S G b γ).trans hγ
    exact (oneNode_fibreDegree_of_descendedDegreeOpen_top Y B _ hB p).symm.trans
      ((markedMapFibreDegree_eq_of_iso Y.scheme Y.structureMap 0
        ((markedMapPull Y.structureMap 0 p).mapIso f)).trans
          (oneNode_fibreDegree_of_descendedDegreeOpen_top Y H _ hH p))
end HodgeAtoms
