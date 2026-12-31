module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.«def».concept.gw.chart_normalized_class_pushforward_sq_fundamental
import HodgeAtoms.Nodes.«def».concept.gw.generic_point_coproduct_iso_of_scheme_iso
import HodgeAtoms.Nodes.«def».concept.gw.normalization_iso_of_square_iso
import HodgeAtoms.Nodes.«def».concept.gw.irreducible_component_iso_of_scheme_iso
import TauCeti.Topology.Irreducible
import TauCeti.Topology.NoetherianSpace.Decomposition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import StacksFrontier.AlgebraicGeometry.Morphisms.ResidueFieldMapIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology.Singular HodgeAtoms.IntegralKronecker
open scoped Manifold ContDiff

namespace HodgeAtoms

private theorem overIrreducibleComponentIso_of_square_iso
    {C C' : Over (Spec (.of ℂ))} (eC : C ≅ C')
    {N N' : Scheme.{0}} [AlgebraicGeometry.IsNoetherian N] [AlgebraicGeometry.IsNoetherian N']
    (ν : N ⟶ C.left) (ν' : N' ⟶ C'.left) (E : N ≅ N')
    (hEν : E.hom ≫ ν' = ν ≫ eC.hom.left)
    (hsm : ∀ W : irreducibleComponents N, SmoothOfRelativeDimension 1
      ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ C.hom))
    (hsm' : ∀ W : irreducibleComponents N', SmoothOfRelativeDimension 1
      ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ C'.hom)) :
    let σ : irreducibleComponents N ≃ irreducibleComponents N' :=
      (TopCat.homeoOfIso ((Scheme.forgetToTop).mapIso E)).irreducibleComponentsEquiv
    ∀ W : irreducibleComponents N,
      ∃ j : (Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ C.hom) :
          Over (Spec (.of ℂ))) ≅
        (Over.mk ((N'.irreducibleComponentι (σ W).1 (σ W).2 ≫ ν') ≫ C'.hom) :
          Over (Spec (.of ℂ))),
        j.hom ≫ Over.homMk (N'.irreducibleComponentι (σ W).1 (σ W).2 ≫ ν') rfl =
          Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl ≫ eC.hom := by
  intro σ W
  let ιW : N.irreducibleComponent W.1 W.2 ⟶ N := N.irreducibleComponentι W.1 W.2
  let ιW' : N'.irreducibleComponent (σ W).1 (σ W).2 ⟶ N' :=
    N'.irreducibleComponentι (σ W).1 (σ W).2
  have hred : AlgebraicGeometry.IsReduced (N.irreducibleComponent W.1 W.2) := by
    letI : SmoothOfRelativeDimension 1 ((ιW ≫ ν) ≫ C.hom) := hsm W
    haveI : Smooth ((ιW ≫ ν) ≫ C.hom) :=
      SmoothOfRelativeDimension.smooth (n := 1) (f := ((ιW ≫ ν) ≫ C.hom))
    exact Scheme.Hom.isReduced_of_smooth ((ιW ≫ ν) ≫ C.hom)
  have hred' : AlgebraicGeometry.IsReduced (N'.irreducibleComponent (σ W).1 (σ W).2) := by
    letI : SmoothOfRelativeDimension 1 ((ιW' ≫ ν') ≫ C'.hom) := hsm' (σ W)
    haveI : Smooth ((ιW' ≫ ν') ≫ C'.hom) :=
      SmoothOfRelativeDimension.smooth (n := 1) (f := ((ιW' ≫ ν') ≫ C'.hom))
    exact Scheme.Hom.isReduced_of_smooth ((ιW' ≫ ν') ≫ C'.hom)
  let hNtop : N ≃ₜ N' := TopCat.homeoOfIso ((Scheme.forgetToTop).mapIso E)
  have hσW : ((σ W) : Set N') = E.hom '' (W : Set N) :=
    Homeomorph.coe_irreducibleComponentsEquiv_apply hNtop W
  obtain ⟨jS, hjS⟩ := irreducibleComponentIso_of_scheme_iso E W (σ W) hσW hred hred'
  have hew : eC.hom.left ≫ C'.hom = C.hom := eC.hom.w
  have hjcompat : jS.hom ≫ ((ιW' ≫ ν') ≫ C'.hom) = (ιW ≫ ν) ≫ C.hom := by
    calc jS.hom ≫ ((ιW' ≫ ν') ≫ C'.hom)
        = ((jS.hom ≫ ιW') ≫ ν') ≫ C'.hom := by
          rw [Category.assoc ιW' ν' _, ← Category.assoc jS.hom ιW' (ν' ≫ _),
            Category.assoc (jS.hom ≫ ιW') ν' _]
      _ = ((ιW ≫ E.hom) ≫ ν') ≫ C'.hom :=
          congrArg (fun t => (t ≫ ν') ≫ C'.hom) hjS
      _ = ((ιW ≫ ν) ≫ eC.hom.left) ≫ C'.hom := by
          rw [Category.assoc ιW E.hom ν', hEν, ← Category.assoc ιW ν eC.hom.left]
      _ = (ιW ≫ ν) ≫ C.hom := by
          rw [Category.assoc (ιW ≫ ν) eC.hom.left _, hew]
  refine ⟨Over.isoMk jS hjcompat, ?_⟩
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.homMk_left]
  show jS.hom ≫ (ιW' ≫ ν') = (ιW ≫ ν) ≫ eC.hom.left
  calc jS.hom ≫ (ιW' ≫ ν') = (jS.hom ≫ ιW') ≫ ν' := (Category.assoc ..).symm
    _ = (ιW ≫ E.hom) ≫ ν' := congrArg (· ≫ ν') hjS
    _ = ιW ≫ (E.hom ≫ ν') := Category.assoc ..
    _ = ιW ≫ (ν ≫ eC.hom.left) := by rw [hEν]
    _ = (ιW ≫ ν) ≫ eC.hom.left := (Category.assoc ..).symm

private theorem normalizationFinsumFundamentalPushforward_eq_of_square_iso
    {C C' Y : Over (Spec (.of ℂ))} (f : C ⟶ Y) (f' : C' ⟶ Y) (eC : C ≅ C')
    (he : eC.hom ≫ f' = f)
    {N N' : Scheme.{0}} [AlgebraicGeometry.IsNoetherian N] [AlgebraicGeometry.IsNoetherian N']
    (ν : N ⟶ C.left) (ν' : N' ⟶ C'.left) (E : N ≅ N')
    (hEν : E.hom ≫ ν' = ν ≫ eC.hom.left)
    (hsm : ∀ W : irreducibleComponents N, SmoothOfRelativeDimension 1
      ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ C.hom))
    (hproj : ∀ W : irreducibleComponents N,
      IsProjective
        ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ C.hom))
    (hconn : ∀ W : irreducibleComponents N,
      ConnectedSpace (N.irreducibleComponent W.1 W.2))
    (hsm' : ∀ W : irreducibleComponents N', SmoothOfRelativeDimension 1
      ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ C'.hom))
    (hproj' : ∀ W : irreducibleComponents N',
      IsProjective
        ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ C'.hom))
    (hconn' : ∀ W : irreducibleComponents N',
      ConnectedSpace (N'.irreducibleComponent W.1 W.2)) :
    let σ : irreducibleComponents N ≃ irreducibleComponents N' :=
      (TopCat.homeoOfIso ((Scheme.forgetToTop).mapIso E)).irreducibleComponentsEquiv
    let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
      Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ C.hom)
    let i (W : irreducibleComponents N) : D W ⟶ C :=
      Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
    let D' (W : irreducibleComponents N') : Over (Spec (.of ℂ)) :=
      Over.mk ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ C'.hom)
    let i' (W : irreducibleComponents N') : D' W ⟶ C' :=
      Over.homMk (N'.irreducibleComponentι W.1 W.2 ≫ ν') rfl
    integralHomologyMap 2 (complexAnalytification.map f)
        (∑ᶠ W, integralHomologyMap 2 (complexAnalytification.map (i W))
          ((homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hsm W) (hproj W) (hconn W))))) =
      integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W', integralHomologyMap 2 (complexAnalytification.map (i' W'))
          ((homologyComparison (TopCat.of (ComplexPoint (D' W'))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D' W')
              (hsm' W') (hproj' W') (hconn' W'))))) := by
  intro σ D i D' i'
  haveI : ∀ W, SmoothOfRelativeDimension 1 (D W).hom := fun W => hsm W
  haveI : ∀ W, IsProjective (D W).hom :=
    fun W => hproj W
  haveI : ∀ W, ConnectedSpace (D W).left := fun W => hconn W
  haveI : ∀ W, SmoothOfRelativeDimension 1 (D' W).hom := fun W => hsm' W
  haveI : ∀ W, IsProjective (D' W).hom :=
    fun W => hproj' W
  haveI : ∀ W, ConnectedSpace (D' W).left := fun W => hconn' W
  have hj := overIrreducibleComponentIso_of_square_iso eC ν ν' E hEν hsm hsm'
  refine chartNormalizedClass_pushforward_sq_fundamental f f' eC he σ D D' i i' hj ?_
  exact Set.Finite.subset Set.finite_univ (Set.subset_univ _)

/-- Continuation form of the normalization-sum comparison: any two classes `d` and `d'` equal to
the normalized component sums over `Over.mk b` and `Over.mk b'` (in the exact shape of
`markedMapFibreDegree_eq_finsum_fundamental_choose`) are equal. The curves, normalizations and
maps are implicit, so a caller supplies them by matching the two API equations. -/
private theorem normalizationFinsumFundamentalPushforward_eq_of_square_iso_mk
    {X X' : Scheme.{0}} {b : X ⟶ Spec (.of ℂ)} {b' : X' ⟶ Spec (.of ℂ)}
    {Yo : Over (Spec (.of ℂ))} {f : Over.mk b ⟶ Yo} {f' : Over.mk b' ⟶ Yo}
    {N N' : Scheme.{0}} {ν : N ⟶ (Over.mk b).left} {ν' : N' ⟶ (Over.mk b').left}
    [hN : AlgebraicGeometry.IsNoetherian N] [hN' : AlgebraicGeometry.IsNoetherian N']
    (hW : ∀ W : irreducibleComponents N,
      let C_W : Over (Spec (.of ℂ)) := Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      SmoothOfRelativeDimension 1 C_W.hom ∧
        IsProjective C_W.hom ∧ ConnectedSpace C_W.left)
    (hW' : ∀ W : irreducibleComponents N',
      let C_W : Over (Spec (.of ℂ)) := Over.mk ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ b')
      SmoothOfRelativeDimension 1 C_W.hom ∧
        IsProjective C_W.hom ∧ ConnectedSpace C_W.left)
    {d d' : IntegralSingularHomology 2 (ComplexPoint Yo)}
    (hd :
      let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
        Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ b)
      let i (W : irreducibleComponents N) : D W ⟶ Over.mk b :=
        Over.homMk (N.irreducibleComponentι W.1 W.2 ≫ ν) rfl
      d = integralHomologyMap 2 (complexAnalytification.map f)
        (∑ᶠ W, integralHomologyMap 2 (complexAnalytification.map (i W))
          ((homologyComparison (TopCat.of (ComplexPoint (D W))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D W)
              (hW W).1 (hW W).2.1 (hW W).2.2)))))
    (hd' :
      let D' (W : irreducibleComponents N') : Over (Spec (.of ℂ)) :=
        Over.mk ((N'.irreducibleComponentι W.1 W.2 ≫ ν') ≫ b')
      let i' (W : irreducibleComponents N') : D' W ⟶ Over.mk b' :=
        Over.homMk (N'.irreducibleComponentι W.1 W.2 ≫ ν') rfl
      d' = integralHomologyMap 2 (complexAnalytification.map f')
        (∑ᶠ W', integralHomologyMap 2 (complexAnalytification.map (i' W'))
          ((homologyComparison (TopCat.of (ComplexPoint (D' W'))) 2).symm
            (Classical.choose (@integral_complex_fundamental_class 1 (D' W')
              (hW' W').1 (hW' W').2.1 (hW' W').2.2)))))
    (eC : Over.mk b ≅ Over.mk b') (he : eC.hom ≫ f' = f)
    (E : N ≅ N') (hEν : E.hom ≫ ν' = ν ≫ eC.hom.left) :
    d = d' := by
  have h := normalizationFinsumFundamentalPushforward_eq_of_square_iso f f' eC he ν ν' E hEν
    (fun W => (hW W).1) (fun W => (hW W).2.1) (fun W => (hW W).2.2)
    (fun W => (hW' W).1) (fun W => (hW' W).2.1) (fun W => (hW' W).2.2)
  exact hd.trans (h.trans hd'.symm)

@[blueprint "marked_map_fibre_degree_eq_of_source_curve_iso"]
theorem markedMapFibreDegree_eq_of_source_curve_iso
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n n' : ℕ)
    {η : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n}
    {η' : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n'} :
    let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
    let C' : Over (Spec (.of ℂ)) := Over.mk η'.of.obj.curve.toBase
    let f : C ⟶ Over.mk sY := Over.homMk
      (η.of.obj.map ≫ Limits.pullback.fst _ _) (by
        change (η.of.obj.map ≫ Limits.pullback.fst _ _) ≫ sY = η.of.obj.curve.toBase
        rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η.of.obj.w])
    let f' : C' ⟶ Over.mk sY := Over.homMk
      (η'.of.obj.map ≫ Limits.pullback.fst _ _) (by
        change (η'.of.obj.map ≫ Limits.pullback.fst _ _) ≫ sY = η'.of.obj.curve.toBase
        rw [Category.assoc, Limits.pullback.condition, Category.comp_id, η'.of.obj.w])
    ∀ (eC : C ≅ C'), eC.hom ≫ f' = f →
      markedMapFibreDegree Y sY n η = markedMapFibreDegree Y sY n' η' := by
  intro C C' f f' eC he
  obtain ⟨Aiso, hA⟩ := genericPointCoproductIso_of_iso ((Over.forget _).mapIso eC)
  obtain ⟨E, hE⟩ := @normalizationIso_of_square_iso _ _ _ _ _ _
    (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.1
    (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.1
    (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.1
    (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.1
    Aiso _ hA
  refine normalizationFinsumFundamentalPushforward_eq_of_square_iso_mk
    (hN := ?hN) (hN' := ?hN') (hW := ?hW) (hW' := ?hW')
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y sY n η)
    (markedMapFibreDegree_eq_finsum_fundamental_choose Y sY n' η')
    eC he E hE
  case hN =>
    exact (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.2.1
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.1
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.1
  case hN' =>
    exact (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.2.1
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.1
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.1
  case hW =>
    exact (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.2.2
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.1
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.1
      ((Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.2.1
        (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.1
        (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η).2.2.2.2.2.1)
  case hW' =>
    exact (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.2.2
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.1
      (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.1
      ((Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.2.1
        (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.1
        (Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n' η').2.2.2.2.2.1)

end HodgeAtoms
