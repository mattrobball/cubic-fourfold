module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_sum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_resolution
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

/-- Riemann--Roch for the universal curve over a scheme cover of the stable maps to `F`: the Chern
character of the pulled back index is the Bernoulli sum of the terms of the dualizing class and of
the nodes, one for each splitting type in the ambient projective space. -/
theorem qrrFlowGRRCoverFormula (F A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1)
    (σ : ∀ i : Fin (n+1), ForgettingMarkedSection F (n+1) β stable i)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (Λ : QrrFlowGRRDualizingLine F (n+1) β stable σ) (t : ℕ)
    (c : QrrFlowGRRCover F A j n β stable pf(j,β))
    {U : StableMapUniversalCurve F (n+1) β}
    (R : StableMapIndexResolution U (hM(F,n+1,β)).1 ((normalChartEtaleModule F.scheme).obj V.obj))
    (S : Finset (H₂(A) × H₂(A)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = pf(j,β) ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = pf(j,β) →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2)
    (y : CH[h(c.base)]) :
    qrrFlowGRRIndexAlong R c.hbase c.chart t y =
      ∑ z : Fin (t+2),
        let k := z.val
        let l := t + 1 - k
        (bernoulli k / (k.factorial : ℚ)) •
          (qrrFlowGRRMainAlong c.hcurve c.hbase c.map c.stackProj c.flatProj c.pureProj c.properProj
              E r hr ((SheafOfModules.restrictScalars.{1}
                (structureSheafComparison M(F,n+2,β).X).inv).obj (Λ.line 0)) (Λ.invertible 0) k l y +
            ∑ m ∈ Finset.range (k-1), (-1 : ℤ)^m • ∑ I : Finset (Fin n), ∑ d ∈ S,
              if h : d.1 + d.2 = pf(j,β) ∧ (d.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧
                  (d.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2)
              then (D I d h.1 h.2.1 h.2.2).termAlong c.hcurve c.hbase c.map c.stackProj c.flatProj
                c.pureProj c.properProj E r hr l m (k-2-m) y else 0) := by
  have hcl := c.closed
  have hec := c.embed_closed
  have hsB := c.smoothBase
  obtain ⟨hlf, hfl, hpr, hrd, hpd⟩ := qrrFlowGRRCover_family c
  obtain ⟨hreg, Q, ⟨eN⟩, ⟨eL⟩, ⟨B, hB, eB, eW⟩, Z, ι, hι, hx⟩ :=
    qrrFlowGRRCover_resolution F A m hA j n β stable σ Λ c S hS D
  have hk : AlgebraicGeometry.IsClosedImmersion c.incCurve.left :=
    MorphismProperty.of_isPullback c.pull.flip hcl
  have hq' : IsProper c.proj.left := MorphismProperty.of_isPullback c.pull hpr
  have hf' : Flat c.proj.left := MorphismProperty.of_isPullback c.pull hfl
  have hT := Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback c.pull hrd
  have hP : PureRelativeDimension 1 c.proj.left := PureRelativeDimension.of_isPullback c.pull
  have nV : IsLocallyNoetherian c.ambientBase.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.ambientBase.hom
  have nT : IsLocallyNoetherian c.base.left := LocallyOfFiniteType.isLocallyNoetherian c.incBase.left
  have nX : IsLocallyNoetherian c.ambientCurve.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.ambientProj.left
  have nC : IsLocallyNoetherian c.curve.left := LocallyOfFiniteType.isLocallyNoetherian c.proj.left
  have qV : QuasiCompact c.ambientBase.hom :=
    schemeStack_quasiCompact_of_isFiniteTypeStack c.ambientBase c.hambientBase.2.2
  have qT : QuasiCompact c.base.hom :=
    schemeStack_quasiCompact_of_isFiniteTypeStack c.base c.hbase.2.2
  have kV : CompactSpace c.ambientBase.left := QuasiCompact.compactSpace_of_compactSpace c.ambientBase.hom
  have kT : CompactSpace c.base.left := QuasiCompact.compactSpace_of_compactSpace c.base.hom
  have hc (x) : AlgebraicGeometry.IsClosedImmersion (ι x ≫ Q.inc) := (hx x).1
  have fin : Finite {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = pf(j,β) ∧
      (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)} :=
    Finite.of_injective (β := Finset (Fin n) × S) (fun x => (x.1.1, ⟨x.1.2, x.2.1⟩)) fun a b h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
  have := Fintype.ofFinite {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧
    x.2.1 + x.2.2 = pf(j,β) ∧ (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)}
  have eT : c.base.hom = c.incBase.left ≫ c.ambientBase.hom := (Over.w c.incBase).symm
  exact qrrFlowGRRScheme_injective c.base (c.incBase.left ≫ c.ambientBase.hom) eT
    (qrrFlowGRRCover_sum c hrd hT V E r hr e R S D _ (Λ.invertible 0) hreg Q eN eL B hB eB eW Z ι hι
      (fun x => (hx x).2.1) (fun x => (hx x).2.2) _ rfl eT t y)

end HodgeAtoms
