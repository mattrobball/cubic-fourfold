module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_lines
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_resolution
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_dualizing
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_residue
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_branches
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_locus
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_nodal
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_resolution_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist

/-! # The nodal resolution of the universal curve over an ambient scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

private theorem dual_line_rank {Z : Scheme.{0}} {Y : StackInGroupoids.{0}}
    (g : (schemeStack Z).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (L : StackFiniteLocallyFreeModule Y)
    (h : ∀ x t, (L.pullback x).rank t = 1) {M : Z.Modules}
    (e : Nonempty (M ≅ dualSheaf ((stackFiniteLocallyFree_pullback g L).pullback
      ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj)) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} M 1 := by
  have h' := isFiniteLocallyFreeOfRank_dualSheaf _ 1 (isFiniteLocallyFreeOfRank_of_forall_rank_eq
    ((stackFiniteLocallyFree_pullback g L).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩) 1
    fun t => stackFiniteLocallyFree_pullback_rank g L 1 h _ t)
  exact Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{0, 0, 0} e.some.symm h'

/-- The normal bundle of one piece of the nodes, with the ranks of the two lines. -/
private theorem piece_branches {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (h : d₁ + d₂ = δ) {Z : Scheme.{0}}
    (inc : Z ⟶ c.ambientCurve.left) [AlgebraicGeometry.IsClosedImmersion inc]
    (hr : IsRegularClosedImmersionOfCodim inc 2)
    (hu : ∃ u : (schemeStack Z).toSchPseudofunctor ⟶ D.U.X.toSchPseudofunctor,
      IsTwoCartesian u (schemeStackMap inc) D.node.left
        (cast (by rw [h]) c.ambientMap : StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁+d₂)).left) :
    ∃ S : ShortComplex Z.Modules, S.ShortExact ∧
      Nonempty (S.X₂ ≅ dualSheaf (conormalModule inc)) ∧
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} S.X₁ 1 ∧
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} S.X₃ 1 ∧
      QrrFlowGRRNodePiece c D h inc S.X₁ S.X₃ := by
  obtain ⟨u, sq⟩ := hu
  obtain ⟨S, hS, h₂, h₁, h₃⟩ := qrrFlowGRRCover_branches c D h inc hr u sq
  exact ⟨S, hS, h₂, dual_line_rank _ D.lineLeft D.isLineLeft.rank_one h₁,
    dual_line_rank _ D.lineRight D.isLineRight.rank_one h₃, ⟨u, sq, h₁, h₃⟩⟩

private theorem piece_iso {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    {c : QrrFlowGRRCover F A j n β stable δ} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂} {h : d₁ + d₂ = δ} {Z : Scheme.{0}}
    {inc : Z ⟶ c.ambientCurve.left} {L₁ L₂ L₁' L₂' : Z.Modules}
    (p : QrrFlowGRRNodePiece c D h inc L₁ L₂) (e₁ : Nonempty (L₁' ≅ L₁)) (e₂ : Nonempty (L₂' ≅ L₂)) :
    QrrFlowGRRNodePiece c D h inc L₁' L₂' := by
  obtain ⟨u, sq, ⟨a₁⟩, ⟨a₂⟩⟩ := p
  exact ⟨u, sq, ⟨e₁.some ≪≫ a₁⟩, ⟨e₂.some ≪≫ a₂⟩⟩

/-- The nodal resolution of the ambient curve, when its nodes are the disjoint union of pieces `Z x`
of splitting types `D x`. -/
private theorem resolution_of_pieces {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) [LocallyOfFinitePresentation c.ambientProj.left]
    (ω : c.ambientCurve.left.Modules)
    (hω : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} ω 1)
    (e : Nonempty ((Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj ω ≅
      (Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials c.ambientProj.left)))
    {I : Type} [Finite I] (J : I → Finset (Fin n)) (d₁ d₂ : I → H₂(A)) (h : ∀ x, d₁ x + d₂ x = δ)
    (D : ∀ x, QrrFlowGRRNodeDatum F A j n β stable (J x) (d₁ x) (d₂ x)) (Z : I → Scheme.{0})
    (ι : ∀ x, Z x ⟶ (Stacks.AlgebraicGeometry.relativeSingularIdeal c.ambientProj.left).subscheme)
    (hι : IsColimit (Cofan.mk _ ι))
    (hu : ∀ x, ∃ u : (schemeStack (Z x)).toSchPseudofunctor ⟶ (D x).U.X.toSchPseudofunctor,
      IsTwoCartesian u (schemeStackMap (ι x ≫
          (Stacks.AlgebraicGeometry.relativeSingularIdeal c.ambientProj.left).subschemeι))
        (D x).node.left (cast (by rw [h x]) c.ambientMap :
          StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁ x+d₂ x)).left) :
    haveI := c.embed_closed
    ∃ (_ : IsRegularClosedImmersionOfCodim c.embed c.codim)
      (N : SchemeGRR.NodalResolution c.ambientCurve.left c.codim (c.codim+2)),
      Nonempty (N.normal ≅ dualSheaf (conormalModule c.embed)) ∧
      Nonempty (N.hyper ≅ (Scheme.Modules.pullback c.embed).obj
        (twistOver (c.codim+1) c.ambientBase.left 1)) ∧
      Nonempty (N.dualizing ≅ ω) ∧
      ∃ κ : ∀ x, Z x ⟶ N.nodes, Nonempty (IsColimit (Cofan.mk N.nodes κ)) ∧
        ∀ x, AlgebraicGeometry.IsClosedImmersion (κ x ≫ N.inc) ∧
          IsRegularClosedImmersionOfCodim (κ x ≫ N.inc) 2 ∧
          QrrFlowGRRNodePiece c (D x) (h x) (κ x ≫ N.inc)
            ((Scheme.Modules.pullback (κ x)).obj N.branchSeq.X₁)
            ((Scheme.Modules.pullback (κ x)).obj N.branchSeq.X₃) := by
  have := c.embed_closed
  have := c.smoothBase
  have := c.smoothCurve
  have hf := qrrFlowGRRCover_nodal c
  have : Smooth (c.ambientProj.left ≫ c.ambientBase.hom) := by
    rw [Over.w]
    infer_instance
  have : IsLocallyNoetherian c.ambientBase.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.ambientBase.hom
  have : IsLocallyNoetherian c.ambientCurve.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.ambientCurve.hom
  have hp := SchemeGRR.nodes_piece c.ambientBase.hom c.ambientProj.left hf ι hι
  have := fun x => (hp x).1
  choose T hT t₂ t₁ t₃ t using fun x => piece_branches c (D x) (h x) _ (hp x).2 (hu x)
  obtain ⟨hr, N, n₁, n₂, n₃, κ, hκ, q⟩ := SchemeGRR.exists_nodalResolution_disjoint
    c.ambientBase.hom c.ambientProj.left hf c.codim c.embed c.embed_proj ω hω e ι hι T hT t₂ t₁ t₃
    (fun x => (hu x).elim fun u sq => qrrFlowGRRCover_residue c ω hω e (D x) (h x) _ u sq)
  refine ⟨hr, N, n₁, n₂, n₃, κ, hκ, fun x => ?_⟩
  rw [(q x).1]
  exact ⟨(hp x).1, (hp x).2, piece_iso (t x) (q x).2.1 (q x).2.2⟩

/-- The ambient curve of a cover, embedded in a projective space, has a nodal resolution: its nodes
are the disjoint union of the nodes of the splitting types, with their branches, and its dualizing
bundle restricts to the dualizing line of the stable maps to `F`. -/
theorem qrrFlowGRRCover_resolution (F A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1)
    (σ : ∀ i : Fin (n+1), ForgettingMarkedSection F (n+1) β stable i)
    (Λ : QrrFlowGRRDualizingLine F (n+1) β stable σ)
    (c : QrrFlowGRRCover F A j n β stable pf(j,β)) (S : Finset (H₂(A) × H₂(A)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = pf(j,β) ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = pf(j,β) →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2) :
    haveI := c.embed_closed
    ∃ (_ : IsRegularClosedImmersionOfCodim c.embed c.codim)
      (N : SchemeGRR.NodalResolution c.ambientCurve.left c.codim (c.codim+2)),
      Nonempty (N.normal ≅ dualSheaf (conormalModule c.embed)) ∧
      Nonempty (N.hyper ≅ (Scheme.Modules.pullback c.embed).obj
        (twistOver (c.codim+1) c.ambientBase.left 1)) ∧
      (∃ B : StackFiniteLocallyFreeModule h(c.curve).X, (∀ x t, (B.pullback x).rank t = 1) ∧
        QrrFlowGRRPullbackLine c.map c.hcurve hM(F,n+2,β) ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison M(F,n+2,β).X).inv).obj (Λ.line 0)) B ∧
        Nonempty ((B.pullback ⟨c.curve.left, ⟨⟨𝟙 c.curve.left⟩⟩⟩).obj ≅
          (Scheme.Modules.pullback c.incCurve.left).obj N.dualizing)) ∧
      ∃ (Z : {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = pf(j,β) ∧
            (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)} → Scheme.{0})
        (ι : ∀ x, Z x ⟶ N.nodes),
        Nonempty (IsColimit (Cofan.mk N.nodes ι)) ∧
        ∀ x, AlgebraicGeometry.IsClosedImmersion (ι x ≫ N.inc) ∧
          IsRegularClosedImmersionOfCodim (ι x ≫ N.inc) 2 ∧
          QrrFlowGRRNodePiece c (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2) x.2.2.1 (ι x ≫ N.inc)
            ((Scheme.Modules.pullback (ι x)).obj N.branchSeq.X₁)
            ((Scheme.Modules.pullback (ι x)).obj N.branchSeq.X₃) := by
  classical
  have : LocallyOfFinitePresentation c.ambientProj.left :=
    Stacks.AlgebraicGeometry.locallyOfFinitePresentation (qrrFlowGRRCover_nodal c).1.1
  obtain ⟨ω, hω, e, B, hB, hL, ⟨b⟩⟩ := qrrFlowGRRCover_dualizing Λ c
  obtain ⟨Z, ι, ⟨hι⟩, hZ⟩ := qrrFlowGRRCover_nodes c S hS D
  have hI : Finite {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = pf(j,β) ∧
      (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)} :=
    Finite.of_injective (β := Finset (Fin n) × S) (fun x => (x.1.1, ⟨x.1.2, x.2.1⟩)) fun x y h => by
      have h' := Prod.mk.inj h
      exact Subtype.ext (Prod.ext h'.1 (congrArg Subtype.val h'.2))
  obtain ⟨hr, N, n₁, n₂, ⟨n₃⟩, κ, hκ, h⟩ := resolution_of_pieces c ω hω e (fun x => x.1.1)
    (fun x => x.1.2.1) (fun x => x.1.2.2) (fun x => x.2.2.1)
    (fun x => D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2) Z ι hι hZ
  exact ⟨hr, N, n₁, n₂, ⟨B, hB, hL,
    ⟨b ≪≫ (Scheme.Modules.pullback c.incCurve.left).mapIso n₃.symm⟩⟩, Z, κ, hκ, h⟩

end HodgeAtoms
