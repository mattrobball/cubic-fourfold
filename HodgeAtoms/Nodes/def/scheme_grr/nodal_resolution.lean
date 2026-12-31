module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)

universe u

namespace HodgeAtoms.SchemeGRR

/-- The sheaves which compute the relative differentials of a nodal curve `X` embedded in a
projective space: the normal bundle, the hyperplane bundle and the dualizing bundle, with the
conormal, Euler and node sequences, and the locus of the nodes with its two normal branches. -/
@[blueprint "scheme_grr.nodal_resolution"]
structure NodalResolution (X : Scheme.{u}) (r m : ℕ) where
  /-- The normal bundle of the embedding. -/
  normal : X.Modules
  /-- The hyperplane bundle. -/
  hyper : X.Modules
  /-- The relative dualizing bundle. -/
  dualizing : X.Modules
  normal_rank : IsFiniteLocallyFreeOfRank.{u, u, u} normal r
  hyper_rank : IsFiniteLocallyFreeOfRank.{u, u, u} hyper 1
  dualizing_rank : IsFiniteLocallyFreeOfRank.{u, u, u} dualizing 1
  /-- The conormal sequence. -/
  conormalSeq : ShortComplex X.Modules
  /-- The Euler sequence. -/
  eulerSeq : ShortComplex X.Modules
  /-- The sequence from the differentials to the dualizing bundle. -/
  nodeSeq : ShortComplex X.Modules
  conormal_exact : conormalSeq.ShortExact
  euler_exact : eulerSeq.ShortExact
  node_exact : nodeSeq.ShortExact
  conormalIso : conormalSeq.X₁ ≅ dualSheaf normal
  ambientIso : eulerSeq.X₁ ≅ conormalSeq.X₂
  differentialIso : nodeSeq.X₁ ≅ conormalSeq.X₃
  eulerIso : eulerSeq.X₂ ≅ ⨁ fun _ : Fin m => dualSheaf hyper
  eulerUnit : eulerSeq.X₃ ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  dualizingIso : nodeSeq.X₂ ≅ dualizing
  /-- The locus of the nodes. -/
  nodes : Scheme.{u}
  /-- The inclusion of the nodes. -/
  inc : nodes ⟶ X
  closed : IsClosedImmersion inc
  regular : IsRegularClosedImmersionOfCodim inc 2
  nodeIso : nodeSeq.X₃ ≅ (Scheme.Modules.pushforward inc).obj
    (SheafOfModules.unit nodes.ringCatSheaf : nodes.Modules)
  /-- The two branches in the normal bundle of the nodes. -/
  branchSeq : ShortComplex nodes.Modules
  branch_exact : branchSeq.ShortExact
  branchIso : branchSeq.X₂ ≅ dualSheaf (conormalModule inc)
  left_rank : IsFiniteLocallyFreeOfRank.{u, u, u} branchSeq.X₁ 1
  right_rank : IsFiniteLocallyFreeOfRank.{u, u, u} branchSeq.X₃ 1
  dualizingUnit : (Scheme.Modules.pullback inc).obj dualizing ≅
    (SheafOfModules.unit nodes.ringCatSheaf : nodes.Modules)

end HodgeAtoms.SchemeGRR
