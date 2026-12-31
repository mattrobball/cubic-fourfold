module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A chart gluing through a specified node induces a gluing of the
original geometric fibre at that very node, with the original numbering. -/
theorem bigJFixed_fibre_glued {Y : Scheme.{0}} {f : Y ⟶ S}
    {U V : Over S} {m n k : ℕ} {a : Fin m} {b : Fin n}
    {e : OneNodeMarks a b ≃ Fin k}
    (P : MarkedMapObject f V.hom m) (Q : MarkedMapObject f V.hom n)
    (F : MarkedMapObject f U.hom k) (v : V ⟶ U) [LocallyOfFiniteType v.left]
    (r : Over.mk (𝟙 S) ⟶ U) :
    let fam := fun {j} (M : MarkedMapObject f V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    let G := (markedMapPull f k v).obj F
    let π := F.of.obj.curve.toBase
    let p := pullback.fst π v.left
    ∀ (d : OneNodeGlued a b e (fam P) (fam Q) (fam G)),
    d.baseLeft = Iso.refl V → d.baseRight = Iso.refl V →
    let W := Over.mk (𝟙 S)
    let fib := fun {B : Over S} {j} (z : W ⟶ B) (M : MarkedMapObject f B.hom j) =>
      (⟨W,(markedMapPull f j z).obj M⟩ :
        Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    let C := (fib r F).fiber.of.obj.curve
    ∀ (σ : S ⟶ C.total), σ ≫ C.toBase = 𝟙 _ →
    (σ ≫ pullback.fst π r.left) (IsLocalRing.closedPoint ℂ) ∈
      p '' (Set.range d.left ∩ Set.range d.right) →
    ∃ (s : W ⟶ V) (c : OneNodeGlued a b e (fib s P) (fib s Q) (fib r F)),
      s ≫ v = r ∧ c.baseLeft = Iso.refl W ∧ c.baseRight = Iso.refl W ∧
      (fib s P).fiber.of.obj.curve.marking a ≫ c.left = σ ∧
      (fib s Q).fiber.of.obj.curve.marking b ≫ c.right = σ := by
  intro fam G π p d bl br W fib C σ hσ hit
  let q := pullback.fst π r.left
  have hp : IsPullback q C.toBase π r.left := IsPullback.of_hasPullback _ _
  have hx : (σ ≫ q) ≫ π = r.left := by
    rw [Category.assoc,hp.w,← Category.assoc,hσ,Category.id_comp]
  obtain ⟨s,sv,sl,sr⟩ := bigJFixed_node_section P Q F v r d bl br _ hx hit
  obtain ⟨g,gl,gr,lg,rg⟩ := bigJFixed_pull_glued P Q G s d bl br
  obtain ⟨u,hu,eu⟩ := bigJFixed_fibre_comp F v s r sv
  obtain ⟨c,⟨cl,cr⟩,lc,rc⟩ := g.transport (Iso.refl _) (Iso.refl _) u
  have l : c.baseLeft = Iso.refl W := by
    apply Iso.ext
    rw [cl,gl,hu]
    exact (Category.id_comp _).trans (Category.id_comp _)
  have t : c.baseRight = Iso.refl W := by
    apply Iso.ext
    rw [cr,gr,hu]
    exact (Category.id_comp _).trans (Category.id_comp _)
  refine ⟨s,c,sv,l,t,?_,?_⟩
  · apply hp.hom_ext
    · change _ ≫ pullback.fst π r.left = _
      rw [lc,Iso.refl_hom,markedMapCurveMap_id,Category.id_comp,
        Category.assoc,Category.assoc,eu,← Category.assoc g.left,lg,Category.assoc,
        ← Category.assoc]
      exact (congrArg (· ≫ d.left ≫ p) (P.of.obj.curve.pullback_marking_fst s.left a)).trans
        ((Category.assoc _ _ _).trans sl)
    · have h := c.left_base
      rw [l] at h
      rw [Category.assoc,hσ]
      exact (congrArg (_ ≫ ·) (h.trans (Category.comp_id _))).trans
        ((fib s P).fiber.of.obj.curve.marking_comp_toBase a)
  · apply hp.hom_ext
    · change _ ≫ pullback.fst π r.left = _
      rw [rc,Iso.refl_hom,markedMapCurveMap_id,Category.id_comp,
        Category.assoc,Category.assoc,eu,← Category.assoc g.right,rg,Category.assoc,
        ← Category.assoc]
      exact (congrArg (· ≫ d.right ≫ p) (Q.of.obj.curve.pullback_marking_fst s.left b)).trans
        ((Category.assoc _ _ _).trans sr)
    · have h := c.right_base
      rw [t] at h
      rw [Category.assoc,hσ]
      exact (congrArg (_ ≫ ·) (h.trans (Category.comp_id _))).trans
        ((fib s Q).fiber.of.obj.curve.marking_comp_toBase b)
end HodgeAtoms
