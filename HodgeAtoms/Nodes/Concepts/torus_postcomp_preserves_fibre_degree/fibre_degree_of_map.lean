module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Two classes that are the images, under two maps from a curve inducing the same map on second
integral homology, of the sum of the fundamental classes of the components of a curve `N` over it
are equal. The curve, the maps and the hypotheses are implicit, so a caller supplies them by
matching the equations of `markedMapFibreDegree_eq_finsum_fundamental_choose`. -/
private theorem eq_of_eq_map_componentSum
    {X : Scheme.{0}} {b : X ⟶ Spec (.of ℂ)} {Yo : Over (Spec (.of ℂ))}
    {f f' : Over.mk b ⟶ Yo} {N : Scheme.{0}} {ν : N ⟶ (Over.mk b).left}
    [hN : AlgebraicGeometry.IsNoetherian N]
    (hW : ∀ W : irreducibleComponents N,
      let D : Over (Spec (.of ℂ)) := Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      SmoothOfRelativeDimension 1 D.hom ∧ IsProjective D.hom ∧ ConnectedSpace D.left)
    {d d' : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Yo)}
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
    (hd' :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      d' = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (i W))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (h : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f')) :
    d = d' :=
  hd.trans ((DFunLike.congr_fun h _).trans hd'.symm)

/-- Two marked maps from the same pointed curve over `Spec ℂ` to `Y` that induce the same map on
second integral homology of complex points have the same fibre degree. -/
@[blueprint "marked_map_fibre_degree_eq_of_homology_map_eq"]
theorem markedMapFibreDegree_eq_of_homologyMap_eq
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (c : PointedPrestableFamily (Spec (.of ℂ)) n) (hc : Stack.GenusZero c.toBase)
    (m m' : c.total ⟶ pullback sY (𝟙 (Spec (.of ℂ))))
    (w : m ≫ pullback.snd sY (𝟙 (Spec (.of ℂ))) = c.toBase)
    (w' : m' ≫ pullback.snd sY (𝟙 (Spec (.of ℂ))) = c.toBase)
    (hf : (m ≫ pullback.fst sY (𝟙 (Spec (.of ℂ)))) ≫ sY = c.toBase)
    (hf' : (m' ≫ pullback.fst sY (𝟙 (Spec (.of ℂ)))) ≫ sY = c.toBase)
    (h : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map
          (Over.homMk (m ≫ pullback.fst _ _) hf : Over.mk c.toBase ⟶ Over.mk sY)) =
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map
          (Over.homMk (m' ≫ pullback.fst _ _) hf' : Over.mk c.toBase ⟶ Over.mk sY))) :
    markedMapFibreDegree Y sY n ⟨⟨⟨c, m, w⟩, hc⟩⟩ =
      markedMapFibreDegree Y sY n ⟨⟨⟨c, m', w'⟩, hc⟩⟩ := by
  let I := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n ⟨⟨⟨c, m, w⟩, hc⟩⟩
  let hN := I.2.2.2.2.2.2.1 I.2.2.2.2.1 I.2.2.2.2.2.1
  refine eq_of_eq_map_componentSum (hN := ?hN) (hW := ?hW)
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y sY n ⟨⟨⟨c, m, w⟩, hc⟩⟩)
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y sY n ⟨⟨⟨c, m', w'⟩, hc⟩⟩) h
  case hN => exact hN
  case hW => exact I.2.2.2.2.2.2.2 I.2.2.2.2.1 I.2.2.2.2.2.1 hN

end HodgeAtoms
