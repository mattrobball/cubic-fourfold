module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_global_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_genus_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_contraction_equations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_marked_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_marked_chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
open MarkedCurveSections

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Expand an extra section of a genus-zero marked family and contract the resulting
family to the old one, retaining on every chart the stable prestable-map model and
all marking, contraction and chart-description data. -/
@[blueprint "HodgeAtoms.Stack.expansion_marked_stable_charts"]
theorem expansion_marked_stable_charts {S : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (h : A.GenusZero) (d : SplitEpi A.space.hom) :
    ∃ (M : Family (n + 1) S) (r : (familyOf M).space ⟶ A.space),
      (familyOf M).marking 0 ≫ r.left = d.section_ ∧
      (∀ k, (familyOf M).marking k.succ ≫ r.left = A.marking k) ∧
      ∃ cover : Scheme.Cover.{u} Scheme.etalePrecoverage S, ∀ j : cover.I₀,
        let U := cover.X j
        let f := cover.f j
        ∃ (Q : PointedPrestableFamily U n)
          (b : A.pullback f ≅ MarkedCurveFamily.ofPointed Q)
          (δ : U ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 U)
          (F : PrestableMap Q.toBase (n + 1))
          (a : (familyOf M).pullback f ≅ MarkedCurveFamily.ofPointed F.curve),
          GenusZero Q.toBase ∧
          GenusZero F.curve.toBase ∧ F.IsStableMap ∧
          (F.curve.marking 0 ≫ F.map = δ) ∧
          (∀ l : Fin n, F.curve.marking l.succ ≫ F.map = Q.marking l) ∧
          IsForgottenMarkFiberContraction F
            (⟨Q, 𝟙 _, Category.id_comp _⟩ : PrestableMap Q.toBase n) 0 F.map F.w ∧
          yoneda.map δ ≫ b.inv.1.left.hom ≫
              pullback.fst A.space.hom.hom (yoneda.map f) =
            yoneda.map f ≫ d.section_.hom ∧
          (InducedCategory.Hom.mk
              (SplitEpi.pullback (f := A.space.hom.hom)
                ⟨d.section_.hom, congrArg (·.hom) d.id⟩
                (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f))).section_ :
              AlgSpace.ofScheme.obj U ⟶ (A.pullback f).space.left) ≫ b.hom.1.left =
            AlgSpace.ofScheme.map δ ∧
          a.hom.1.left.hom ≫ yoneda.map F.map ≫ b.inv.1.left.hom ≫
              pullback.fst A.space.hom.hom (yoneda.map f) =
            pullback.fst (familyOf M).space.hom.hom (yoneda.map f) ≫ r.left.hom ∧
          extraMarkFiberDescription (Nat.succ_pos n)
            (PrestableMap.const (q := 𝟙 U) F.curve (𝟙 U) (by simp))
            (PrestableMap.const (q := 𝟙 U) Q (𝟙 U) (by simp)) (Iso.refl U)
            F.map F.w δ hδ := by
  obtain ⟨𝒰, h𝒰⟩ := A.etaleLocally
  have charts : ∀ i, ∃ Q : PointedPrestableFamily (𝒰.X i) n,
      Nonempty (A.pullback (𝒰.f i) ≅ MarkedCurveFamily.ofPointed Q) := by
    intro i
    obtain ⟨Q, e, he, hm⟩ := h𝒰 i
    have hb : e.inv ≫ pullback.snd _ _ = yoneda.map Q.toBase := by
      rw [← he, Iso.inv_hom_id_assoc]
    obtain ⟨a⟩ := MarkedCurveFamily.nonempty_ofPointed_iso Q
      (F := A.pullback (𝒰.f i)) e.symm hb (by
        intro j
        change yoneda.map (Q.marking j) ≫ e.inv = pullback.lift _ _ _
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          exact hm j
        · rw [Category.assoc, hb, ← yoneda.map_comp, Q.marking_comp_toBase,
            yoneda.map_id, pullback.lift_snd]
          rfl)
    exact ⟨Q, ⟨a.symm⟩⟩
  choose Q b' using charts
  let b := fun i => (b' i).some
  let p := fun i => (b i).inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map (𝒰.f i))
  have hp := fun i => (expansion_marked_chart_data A (𝒰.f i) (Q i) (b i)).1
  have hm := fun i => (expansion_marked_chart_data A (𝒰.f i) (Q i) (b i)).2
  have hQ := fun i => genusZero_of_markedChart A h (𝒰.f i) (𝒰.map_prop i) (Q i) (b i)
  have hf : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfTopology S :=
    Scheme.etaleTopology_le_fppfTopology S 𝒰.mem_grothendieckTopology
  have hw : Presieve.IsSheaf Scheme.fppfTopology A.space.left.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp A.space.left.property.isSheaf
  let D : SplitEpi A.space.hom.hom := ⟨d.section_.hom, congrArg (·.hom) d.id⟩
  obtain ⟨δ, hδ, F, hd, hF, sF, h0, hs, hc, he, M, c, a, ha⟩ :=
    expansion_global_contraction 𝒰.f hf A.space.hom.hom Q p hQ hp
      (fun j => (A.marking j).hom) hm D.section_ D.id hw
  obtain ⟨hce, hmk⟩ := expansion_contraction_equations 𝒰.f hf A.space.hom.hom hw
    (familyOf M) c (fun i => (F i).curve) a (fun i => yoneda.map (F i).map ≫ p i) ha (by
      intro i
      rw [Category.assoc, show p i ≫ A.space.hom.hom = _ from (hp i).w,
        ← Category.assoc, ← yoneda.map_comp, (F i).w])
  refine ⟨M, Over.homMk (InducedCategory.Hom.mk c) (by ext1; exact hce), ?_, ?_, 𝒰, ?_⟩
  · ext1
    apply hmk 0 D.section_
    intro i
    rw [← Category.assoc, ← yoneda.map_comp, h0]
    exact hd i
  · intro k
    ext1
    apply hmk k.succ (A.marking k).hom
    intro i
    rw [← Category.assoc, ← yoneda.map_comp, hs]
    exact hm i k
  · intro i
    refine ⟨Q i, b i, δ i, hδ i, F i, a i, hQ i, hF i, sF i, h0 i, hs i, hc i, ?_,
      ?_, (ha i).symm, he i⟩
    · simpa only [p, D] using hd i
    · ext1
      exact expansion_marked_chart_lift A (𝒰.f i) (Q i) (b i) D (δ i) (hδ i) (hd i)

end HodgeAtoms.Stack
