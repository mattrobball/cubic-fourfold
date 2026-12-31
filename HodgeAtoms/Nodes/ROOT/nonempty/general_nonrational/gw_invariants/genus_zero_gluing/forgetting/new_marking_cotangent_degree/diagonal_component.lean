module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_base_change
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_square
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Restriction of the diagonal expansion to the normalization of one fibre component
is an expansion along the normalization map, with the pulled back marked line. -/
@[blueprint "HodgeAtoms.Stack.diagonalExpansionOnComponent"]
theorem diagonalExpansionOnComponent
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (T : Over (Spec (.of ℂ)))
    (A : PrestableMap (pullback.snd Y.structureMap T.hom) n) (hA : GenusZero A.curve.toBase)
    (F : PrestableMap (pullback.snd Y.structureMap (A.curve.toBase ≫ T.hom)) (n + 1))
    (hF : GenusZero F.curve.toBase) :
    let G := A.pullback A.curve.toBase
    ∀ (e : pullback (pullback.snd Y.structureMap T.hom) A.curve.toBase ≅
            pullback Y.structureMap (A.curve.toBase ≫ T.hom))
          (r : F.curve.total ⟶ G.curve.total)
          (hb : r ≫ G.curve.toBase = F.curve.toBase)
          (hs : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
          (_ : F.curve.marking 0 ≫ r ≫ pullback.fst A.curve.toBase A.curve.toBase = 𝟙 _)
          (_ : extraMarkFiberDescription (Nat.succ_pos n) F G e r hb (F.curve.marking 0 ≫ r) hs),
    let P := F.curve
    let N : InvertibleSheaf A.curve.total := ⟨HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine P.toBase (P.marking 0),
          gwMarkedSectionCotangentLine_isInvertible_ofPointed P 0⟩
    ∀ (t : Spec (.of ℂ) ⟶ T.left), t ≫ T.hom = 𝟙 _ →
      let G₀ := A.pullback t
      let L := (InvertibleSheaf.pullback (pullback.fst A.curve.toBase t)).obj N
      ∀ (v : Set G₀.curve.total) (hv : v ∈ irreducibleComponents G₀.curve.total),
        let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        let a := ν ≫ G₀.curve.toBase
        let H := G₀.pullback a
        ∃ (B : PrestableMap (pullback.snd (pullback.snd (pullback.snd Y.structureMap T.hom) t) a)
            (n + 1))
          (u : B.curve.total ⟶ H.curve.total)
          (hu : u ≫ H.curve.toBase = B.curve.toBase)
          (hδ : (B.curve.marking 0 ≫ u) ≫ H.curve.toBase = 𝟙 _),
          GenusZero B.curve.toBase ∧
          B.curve.marking 0 ≫ u ≫ pullback.fst G₀.curve.toBase a = ν ∧
          extraMarkFiberDescription (Nat.succ_pos n) B H (Iso.refl _) u hu
            (B.curve.marking 0 ≫ u) hδ ∧
          Nonempty (((InvertibleSheaf.pullback ν).obj L).obj ≅
            HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine B.curve.toBase
              (B.curve.marking 0)) := by
  intro G e r hb hs h0 hx P N t _ G₀ L v hv g ν a H
  let j := pullback.fst A.curve.toBase t
  let b := ν ≫ j
  let k := pullback.fst G₀.curve.toBase a
  let l := pullback.fst A.curve.toBase A.curve.toBase
  have pj : IsPullback j G₀.curve.toBase A.curve.toBase t := IsPullback.of_hasPullback _ _
  have pk : IsPullback k H.curve.toBase G₀.curve.toBase a := IsPullback.of_hasPullback _ _
  obtain ⟨c,hc,cl,hm⟩ := diagonalPointedPullback A t ν
  change c ≫ l = k ≫ j at cl
  change IsPullback c H.curve.toBase G.curve.toBase b at hc
  let Q := F.curve.pullback b
  let f := pullback.fst F.curve.toBase b
  have pf : IsPullback f Q.toBase F.curve.toBase b := IsPullback.of_hasPullback _ _
  let u := hc.lift (f ≫ r) Q.toBase (by erw [Category.assoc, hb, pf.w])
  have hu : u ≫ H.curve.toBase = Q.toBase := hc.lift_snd _ _ _
  have hr : u ≫ c = f ≫ r := hc.lift_fst _ _ _
  have hδ : (Q.marking 0 ≫ u) ≫ H.curve.toBase = 𝟙 _ := by
    erw [Category.assoc, hu, Q.marking_comp_toBase]
  have hq : Q.marking 0 ≫ f = b ≫ F.curve.marking 0 := F.curve.pullback_marking_fst b 0
  refine ⟨⟨Q, u ≫ H.map, by erw [Category.assoc, H.w, hu]⟩, u, hu, hδ,
    GenusZero.of_isPullback pf hF, ?_,
    extraMarkFiberDescription_baseChange hx b H c hc hm u hu hr hδ, ?_⟩
  · change Q.marking 0 ≫ u ≫ k = ν
    apply pj.hom_ext
    · change F.curve.marking 0 ≫ r ≫ l = 𝟙 _ at h0
      erw [Category.assoc, Category.assoc, ← cl, ← Category.assoc u, hr,
        Category.assoc, ← Category.assoc, hq, Category.assoc, h0, Category.comp_id]
    · erw [Category.assoc, Category.assoc, pk.w, ← Category.assoc u, hu,
        ← Category.assoc, Q.marking_comp_toBase, Category.id_comp]
  · exact markedLinePullbackComp F.curve 0 ν j

end HodgeAtoms.Stack
