module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_degree_partition
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeAtoms
open IntegralKronecker Stack

local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint Y)

private theorem seidelComponentSum {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Finite I]
    (f g k : A →+ B) (v : I → A) (h : ∀ i, f (v i) = g (v i) + k (v i)) :
    f (∑ᶠ i, v i) = g (∑ᶠ i, v i) + k (∑ᶠ i, v i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

private theorem seidelNormalizedSum {X : Scheme.{0}} {b : X ⟶ Pt} {Y : Over Pt}
    {f g k : Over.mk b ⟶ Y} {N : Scheme.{0}} {ν : N ⟶ (Over.mk b).left}
    [hN : AlgebraicGeometry.IsNoetherian N]
    (hW : ∀ W : irreducibleComponents N,
      let D : Over Pt := Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      SmoothOfRelativeDimension 1 D.hom ∧ IsProjective D.hom ∧ ConnectedSpace D.left)
    {d e r : H₂[Y]}
    (hd :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      d = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f)
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (he :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      e = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map g)
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (hr :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      r = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map k)
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (hs : ∀ (D : Over Pt) [AlgebraicGeometry.IsReduced D.left] [IrreducibleSpace D.left]
        (i : D ⟶ Over.mk b) (z : H₂[D]),
      integralHomologyMap 2 (complexAnalytification.map f)
        (integralHomologyMap 2 (complexAnalytification.map i) z) =
      integralHomologyMap 2 (complexAnalytification.map g)
        (integralHomologyMap 2 (complexAnalytification.map i) z) +
      integralHomologyMap 2 (complexAnalytification.map k)
        (integralHomologyMap 2 (complexAnalytification.map i) z)) :
    d = e + r := by
  classical
  let : Finite (irreducibleComponents N) :=
    finite_irreducibleComponents_of_isNoetherian (X := N)
  refine hd.trans (Eq.trans ?_ (congrArg₂ (· + ·) he hr).symm)
  refine seidelComponentSum _ _ _ _ fun W => ?_
  let D : Over Pt := Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
  let : SmoothOfRelativeDimension 1 D.hom := (hW W).1
  let : Smooth D.hom := SmoothOfRelativeDimension.smooth 1 D.hom
  let : AlgebraicGeometry.IsReduced D.left := isReduced_of_smooth D.hom
  let : IrreducibleSpace D.left :=
    inferInstanceAs (IrreducibleSpace (N.irreducibleComponent W.1 W.2))
  exact hs D (Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl) _

/-- A common source covered by two closed pieces splits the fibre degree when
each of two maps agrees with the given map on one piece and is constant on the other. -/
@[blueprint "HodgeAtoms.seidelComponentSplit"]
theorem seidelComponentSplit (Y : Over Pt) {n : ℕ}
    (P : PointedPrestableFamily Pt n) (hz : GenusZero P.toBase)
    {A B : Scheme.{0}} (a : A ⟶ P.total) (b : B ⟶ P.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (hc : ∀ x : P.total, x ∈ Set.range a ∨ x ∈ Set.range b)
    (f g k : P.total ⟶ pullback Y.hom (𝟙 Pt))
    (hf : f ≫ pullback.snd Y.hom (𝟙 Pt) = P.toBase)
    (hg : g ≫ pullback.snd Y.hom (𝟙 Pt) = P.toBase)
    (hk : k ≫ pullback.snd Y.hom (𝟙 Pt) = P.toBase)
    (y : Pt ⟶ Y.left)
    (ha : a ≫ f ≫ pullback.fst Y.hom (𝟙 Pt) = a ≫ g ≫ pullback.fst Y.hom (𝟙 Pt))
    (hb : b ≫ f ≫ pullback.fst Y.hom (𝟙 Pt) = b ≫ k ≫ pullback.fst Y.hom (𝟙 Pt))
    (hgb : b ≫ g ≫ pullback.fst Y.hom (𝟙 Pt) = (b ≫ P.toBase) ≫ y)
    (hka : a ≫ k ≫ pullback.fst Y.hom (𝟙 Pt) = (a ≫ P.toBase) ≫ y) :
    markedMapFibreDegree Y.left Y.hom n ⟨⟨⟨P, f, hf⟩, hz⟩⟩ =
      markedMapFibreDegree Y.left Y.hom n ⟨⟨⟨P, g, hg⟩, hz⟩⟩ +
      markedMapFibreDegree Y.left Y.hom n ⟨⟨⟨P, k, hk⟩, hz⟩⟩ := by
  classical
  let C := Over.mk P.toBase
  let overMap (l : P.total ⟶ pullback Y.hom (𝟙 Pt))
      (hl : l ≫ pullback.snd Y.hom (𝟙 Pt) = P.toBase) : C ⟶ Y :=
    Over.homMk (l ≫ pullback.fst Y.hom (𝟙 Pt)) (by
      rw [Category.assoc, pullback.condition, Category.comp_id, hl]
      rfl)
  let η : MarkedMapObject Y.hom (𝟙 Pt) n := ⟨⟨⟨P, f, hf⟩, hz⟩⟩
  let I := markedMapFibreNodalAndNormalizationComponents ℂ Y.hom n η
  let hN := I.2.2.2.2.2.2.1 I.2.2.2.2.1 I.2.2.2.2.2.1
  refine seidelNormalizedSum (X := P.total) (b := P.toBase) (Y := Y)
    (f := overMap f hf) (g := overMap g hg) (k := overMap k hk) (hN := ?hN) (hW := ?hW)
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y.left Y.hom n η)
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y.left Y.hom n ⟨⟨⟨P, g, hg⟩, hz⟩⟩)
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y.left Y.hom n ⟨⟨⟨P, k, hk⟩, hz⟩⟩) ?_
  case hN => exact hN
  case hW => exact I.2.2.2.2.2.2.2 I.2.2.2.2.1 I.2.2.2.2.2.1 hN
  intro D _ _ i z
  exact seidelDegreePartition (C := C) (Y := Y) (D := D) a b hc
    (overMap f hf) (overMap g hg) (overMap k hk) y ha hb hgb hka i z

end HodgeAtoms
