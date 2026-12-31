module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_geometry
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_pushout
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_conormal
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_unramified
import HodgeAtoms.Nodes.«def».qrr_flow.grr.residue_epi
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_nodal
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DirectSum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers

/-! # The branches of the nodes of one splitting type in the ambient curve of a scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

/-- Dualising a short exact sequence `L₂ → conormal → L₁` of finite locally free modules on `Z`
gives a short exact sequence whose middle term is the dual of the conormal module and whose end
terms are the duals of `L₁` and `L₂`. -/
theorem qrrFlowGRRCover_branches_dual {Z X : Scheme.{0}} (inc : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion inc] {L₁ L₂ : Z.Modules} (T : ShortComplex Z.Modules)
    (hT : T.ShortExact)
    (h₁ : Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{0, 0, 0} (R := Z.ringCatSheaf) T.X₁)
    (h₂ : Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{0, 0, 0} (R := Z.ringCatSheaf) T.X₂)
    (h₃ : Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{0, 0, 0} (R := Z.ringCatSheaf) T.X₃)
    (e₂ : Nonempty (T.X₂ ≅ conormalModule inc)) (e₁ : Nonempty (T.X₁ ≅ L₂))
    (e₃ : Nonempty (T.X₃ ≅ L₁)) :
    ∃ S : ShortComplex Z.Modules, S.ShortExact ∧
      Nonempty (S.X₂ ≅ dualSheaf (conormalModule inc)) ∧
      Nonempty (S.X₁ ≅ dualSheaf L₁) ∧ Nonempty (S.X₃ ≅ dualSheaf L₂) := by
  obtain ⟨w', hw'⟩ := Stacks.AlgebraicGeometry.ReflexiveModules.exists_dualSheaf_shortExact
    T.f T.g T.zero hT.mono_f hT.epi_g hT.exact h₁ h₂ h₃
  exact ⟨ShortComplex.mk (dualMap T.g) (dualMap T.f) w', hw',
    ⟨dualSheafIsoOfIso e₂.some.symm⟩, ⟨dualSheafIsoOfIso e₃.some.symm⟩,
    ⟨dualSheafIsoOfIso e₁.some.symm⟩⟩

local notation "Ω(" p ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p

set_option quotPrecheck false
local notation "z(" A "," n "," b ";" Z "," w ")" =>
  (⟨Z, w⟩ : Pseudofunctor.CoGrothendieck M(A,n,b).X.toSchPseudofunctor)
/-- For a regular codimension two inclusion into a nodal curve with an ordered pushout description over the node, the normal bundle is an extension of the duals of the two given branch cotangent lines. -/
theorem qrrCoverBranchSchemeAssembly {X V Z B D : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion inc] (hr : IsRegularClosedImmersionOfCodim inc 2)
    (hp : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne p)
    (g₁ : B ⟶ Z) (g₂ : D ⟶ Z) (s₁ : Z ⟶ B) (s₂ : Z ⟶ D)
    (hs₁ : s₁ ≫ g₁ = 𝟙 Z) (hs₂ : s₂ ≫ g₂ = 𝟙 Z)
    (H : qrrSchemeBranchSquare p inc g₁ g₂ s₁ s₂)
    (L R : FiniteLocallyFreeSheaf Z) (hL' : ∀ t, L.rank t = 1) (hR' : ∀ t, R.rank t = 1)
    (eL' : Nonempty (L.obj ≅ (Scheme.Modules.pullback s₁).obj Ω(g₁)))
    (eR' : Nonempty (R.obj ≅ (Scheme.Modules.pullback s₂).obj Ω(g₂))) :
    ∃ S : ShortComplex Z.Modules, S.ShortExact ∧
      Nonempty (S.X₂ ≅ dualSheaf (conormalModule inc)) ∧
      Nonempty (S.X₁ ≅ dualSheaf L.obj) ∧ Nonempty (S.X₃ ≅ dualSheaf R.obj) := by
  obtain ⟨C,a,g,l,r,pb,po,hl,hr',hi⟩ := (qrrSchemeBranchSquare_iff _ _ _ _ _ _).mp H
  obtain ⟨e, he⟩ := qrrCoverBranchEpi p inc a g l r g₁ g₂ s₁ s₂ hs₁ hs₂ pb po hl hr' hi
  obtain ⟨eL⟩ := eL'
  obtain ⟨eR⟩ := eR'
  have hL := isFiniteLocallyFreeOfRank_of_forall_rank_eq L 1 hL'
  have hR := isFiniteLocallyFreeOfRank_of_forall_rank_eq R 1 hR'
  let d := e ≫ (biprod.mapIso eR eL).inv
  have hd : Epi d := by unfold d; infer_instance
  have hu := qrrCoverNode_unramified _ hp inc _
    (Stacks.Chow.isFiniteLocallyFreeOfRank_biprod R.obj L.obj 1 1) d hd
  obtain ⟨T, hT, h₁, h₂, h₃, e₂, e₁, e₃⟩ :=
    qrrCoverConormalSequence _ inc hr hu L.obj R.obj hL hR d hd
  exact qrrFlowGRRCover_branches_dual inc T hT h₁ h₂ h₃ e₂ e₁ e₃

/-- For a regular codimension two inclusion in a nodal family whose pullback is glued from two marked stable maps, the normal bundle is an extension of the tangent lines at the two gluing marks. -/
theorem qrrCoverBranchAssembly {X V Z : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion inc] (hr : IsRegularClosedImmersionOfCodim inc 2)
    (hp : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne p)
    {A : SmoothProjectiveComplexVariety} {n m : ℕ} {d₁ d₂ : H₂(A)} {i : Fin n} {j : Fin m}
    (v : (schemeStack Z).toSchPseudofunctor ⟶ M(A,n,d₁).X.toSchPseudofunctor)
    (w : (schemeStack Z).toSchPseudofunctor ⟶ M(A,m,d₂).X.toSchPseudofunctor)
    {P : StackFiniteLocallyFreeModule M(A,n,d₁).X} {Q : StackFiniteLocallyFreeModule M(A,m,d₂).X}
    (hP : QrrFlowGRRCotangentBundle A n d₁ i P) (hQ : QrrFlowGRRCotangentBundle A m d₂ j Q)
    (H : qrrStableBranchSquare p inc i j v w) :
    ∃ S : ShortComplex Z.Modules, S.ShortExact ∧
      Nonempty (S.X₂ ≅ dualSheaf (conormalModule inc)) ∧
      Nonempty (S.X₁ ≅ dualSheaf ((stackFiniteLocallyFree_pullback v
        P).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) ∧
      Nonempty (S.X₃ ≅ dualSheaf ((stackFiniteLocallyFree_pullback w
        Q).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) := by

  let x := (v.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
  let y := (w.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
  exact qrrCoverBranchSchemeAssembly p inc hr hp _ _ _ _
    (stableMapCurveMark i z(A,n,d₁;Z,x)).2 (stableMapCurveMark j z(A,m,d₂;Z,y)).2
    ((qrrStableBranchSquare_iff _ _ _ _ _ _).mp H)
    ((stackFiniteLocallyFree_pullback v P).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩)
    ((stackFiniteLocallyFree_pullback w Q).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩)
    (hP.rank_one z(A,n,d₁;Z,x)) (hQ.rank_one z(A,m,d₂;Z,y))
    (qrrCoverCotangentIso hP v x rfl) (qrrCoverCotangentIso hQ w y rfl)

/-- The normal bundle of the nodes of one splitting type is an extension of the tangent line of the
second branch by the tangent line of the first. -/
@[blueprint "HodgeAtoms.qrrFlowGRRCover_branches"]
theorem qrrFlowGRRCover_branches {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (h : d₁ + d₂ = δ) {Z : Scheme.{0}}
    (inc : Z ⟶ c.ambientCurve.left) [AlgebraicGeometry.IsClosedImmersion inc]
    (hr : IsRegularClosedImmersionOfCodim inc 2)
    (u : (schemeStack Z).toSchPseudofunctor ⟶ D.U.X.toSchPseudofunctor)
    (sq : IsTwoCartesian u (schemeStackMap inc) D.node.left
      (cast (by rw [h]) c.ambientMap : StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁+d₂)).left) :
    ∃ S : ShortComplex Z.Modules, S.ShortExact ∧
      Nonempty (S.X₂ ≅ dualSheaf (conormalModule inc)) ∧
      Nonempty (S.X₁ ≅ dualSheaf ((stackFiniteLocallyFree_pullback (u ≫ D.left.left)
        D.lineLeft).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) ∧
      Nonempty (S.X₃ ≅ dualSheaf ((stackFiniteLocallyFree_pullback (u ≫ D.right.left)
        D.lineRight).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) := by
  exact qrrCoverBranchAssembly c.ambientProj.left inc hr (qrrFlowGRRCover_nodal c)
    (u ≫ D.left.left) (u ≫ D.right.left) D.isLineLeft D.isLineRight
    (qrrCoverBranchPushout c D h inc u sq)

end HodgeAtoms
