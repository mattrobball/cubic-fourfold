module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- If two component branches have the same generic value in a marked map to a separated target,
their proper extensions have the same target value over the DVR. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.node_branch_values_agree"]
theorem reglueNodeBranchValuesAgree {S Y : Scheme.{u}} (sY : Y ⟶ S) [IsSeparated sY]
    (n : ℕ) {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (sR : Spec (.of R) ⟶ S)
    (ξ : MarkedMapObject sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) n)
    {m : ℕ} (ν : Fin m → (projectiveLine K ⟶ ξ.of.obj.curve.total))
    (N : Fin m → TauCeti.Model R K (projectiveLine K)
      (projectiveLine K ↘ Spec (.of K)))
    [∀ i, (N i).IsProper]
    (g : ∀ i, (N i).total ⟶ Y) (hg : ∀ i, g i ≫ sY = (N i).toBase ≫ sR)
    (hgen : ∀ i, (N i).genericι ≫ g i =
      ν i ≫ ξ.of.obj.map ≫ pullback.fst sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
    {i j : Fin m} (p p' : Spec (.of K) ⟶ projectiveLine K)
    (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
    (hbranch : p ≫ ν i = p' ≫ ν j) :
    (N i).extendSection p hp ≫ g i = (N j).extendSection p' hp' ≫ g j := by
  let a := (N i).extendSection p hp ≫ g i
  let b := (N j).extendSection p' hp' ≫ g j
  have haBase : a ≫ sY = sR := by
    dsimp [a]
    simp [Category.assoc, hg]
  have hbBase : b ≫ sY = sR := by
    dsimp [b]
    simp [Category.assoc, hg]
  have hbase : a ≫ sY = b ≫ sY := haBase.trans hbBase.symm
  have hKspec :
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ a =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b := by
    have hi : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ a =
        p ≫ ν i ≫ ξ.of.obj.map ≫ pullback.fst sY
          (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) := by
      dsimp [a]
      calc
        _ = (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            (N i).extendSection p hp) ≫ g i := by simp [Category.assoc]
        _ = (p ≫ (N i).genericι) ≫ g i := by
          rw [(N i).specMap_extendSection]
        _ = p ≫ ((N i).genericι ≫ g i) := by simp [Category.assoc]
        _ = _ := by rw [hgen i]
    have hj : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b =
        p' ≫ ν j ≫ ξ.of.obj.map ≫ pullback.fst sY
          (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) := by
      dsimp [b]
      calc
        _ = (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            (N j).extendSection p' hp') ≫ g j := by simp [Category.assoc]
        _ = (p' ≫ (N j).genericι) ≫ g j := by
          rw [(N j).specMap_extendSection]
        _ = p' ≫ ((N j).genericι ≫ g j) := by simp [Category.assoc]
        _ = _ := by rw [hgen j]
    rw [hi, hj]
    exact congrArg (fun f => f ≫ ξ.of.obj.map ≫ pullback.fst sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) hbranch
  let κ := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let sq : ValuativeCommSq sY :=
    { R := R
      K := K
      i₁ := κ ≫ a
      i₂ := sR
      commSq := ⟨by rw [Category.assoc, haBase]⟩ }
  let la : sq.commSq.LiftStruct :=
    { l := a
      fac_left := rfl
      fac_right := haBase }
  let lb : sq.commSq.LiftStruct :=
    { l := b
      fac_left := hKspec.symm
      fac_right := hbBase }
  letI : Subsingleton sq.commSq.LiftStruct :=
    (IsSeparated.valuativeCriterion (f := sY)) sq
  have hl : la = lb := Subsingleton.elim _ _
  have hl' := congrArg CommSq.LiftStruct.l hl
  simpa [la, lb, a, b] using hl

end HodgeAtoms.Stack
