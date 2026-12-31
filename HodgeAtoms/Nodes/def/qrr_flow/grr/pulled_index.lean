module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.common_resolution
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}


attribute [local irreducible] Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false

variable (S : ShortComplex (ModEt[schemeStack Y.scheme])) (hs : S.ShortExact)
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) S.X₁)
    (hA : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) S.X₂)
    (hB : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) S.X₃)
    {Q : StackOver (Spec (CommRingCat.of ℂ))} (hQ : IsSeparatedDMFiniteType Q)

include hs hA hB in
/-- For a fixed resolution on the target, the pullback family provides
representatives for both terms whose difference projects to the index. -/
theorem qrrFlowGRRPulledIndex
    (ga : ∃ s : S.X₂.GeneratingSections, s.IsFiniteType)
    (gb : ∃ s : S.X₃.GeneratingSections, s.IsFiniteType)
    (U : StableMapUniversalCurve Y n β)
    (A₀ : NodalSchemeChart U.proj)
    (het : IsRepresentableWith (HoldsViaSome @Etale) A₀.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) A₀.toBase)
    (f : StackOver.Hom Q (stableMapDMRealization Y n β))
    (hf : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm Y n β) f)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    {l : StackInGroupoids.Hom D U.curve} {q : StackInGroupoids.Hom D Q.X}
    (sq : TwoCartesianSquareAt (Y := D.toSchPseudofunctor) U.proj f.left l q)
    (ev : StackInGroupoids.Hom D (schemeStack Y.scheme))
    (compat : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor)) (l.vcomp U.f) ev) :
    let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison Q.X).hom
    let P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ev
      (schemeStack_isDeligneMumford Y.scheme) hD)
    let R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism q hQ.1 hD)
    ∃ (A B : StackFiniteLocallyFreeModule Q.X) (a b : ℕ)
      (ha : ∀ x t, (A.pullback x).rank t = a) (hb : ∀ x t, (B.pullback x).rank t = b),
      Nonempty (F.obj (stackFiniteLocallyFree_toEtale A) ≅ R.obj (P.obj S.X₂)) ∧
      Nonempty (F.obj (stackFiniteLocallyFree_toEtale B) ≅ R.obj (P.obj S.X₃)) ∧
      ∀ (k : ℕ) (m : ℤ) (x : rationalChowGroup Q.X m),
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y n β) f hf
          (((dmStackChernCharacter Q hQ).1 A a ha k m -
            (dmStackChernCharacter Q hQ).1 B b hb k m) x) =
        stableMapIndexChernCharacter n β S.X₁ hV k m
          (chowProperPushforward ℂ m hQ (stableMapDMRealization_dm Y n β) f hf x) := by
  intro F P R
  obtain ⟨A,B,a,b,ha,hb,⟨eA⟩,⟨eB⟩,proj⟩ :=
    qrrFlowGRRCommonResolution S hs hV hA hB hQ ga gb U f hf
  exact ⟨stackFiniteLocallyFree_pullback f.left A, stackFiniteLocallyFree_pullback f.left B,
    a,b,stackFiniteLocallyFree_pullback_rank f.left A a ha,
    stackFiniteLocallyFree_pullback_rank f.left B b hb,
    qrrFlowGRRGeneratedPull U A₀ het hsurj hQ.1 hD sq ev compat S.X₂ hA ga A eA,
    qrrFlowGRRGeneratedPull U A₀ het hsurj hQ.1 hD sq ev compat S.X₃ hB gb B eB,proj⟩

/-- A target module of finite locally free type has a constant rank
Cartesian representative on the connected target. -/
theorem qrrFlowGRRTargetModel (Y : SmoothProjectiveComplexVariety)
    (V : ModEt[schemeStack Y.scheme])
    (hv : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) :
    ∃ (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (r : ℕ),
      (∀ x t, (E.pullback x).rank t = r) ∧
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ V) := by
  obtain ⟨M,hM,⟨i⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree Y.scheme V hv
  obtain ⟨E,r,hr,_,⟨j⟩⟩ := qrrFlowZero_model Y ⟨M,hM⟩
  exact ⟨E,r,hr,⟨j ≪≫ i⟩⟩

include hs hV hA hB in
/-- Realize the node terms of the common resolution while retaining
the specified Cartesian model for the original target bundle. -/
theorem qrrFlowGRRNodeModel
    (ev : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (V : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (v : ℕ)
    (hv : ∀ x t, (V.pullback x).rank t = v)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale V) ≅ S.X₁) :
    let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison Q.X).hom
    let P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ev
      (schemeStack_isDeligneMumford Y.scheme) hQ.1)
    ∃ (A B : StackFiniteLocallyFreeModule Q.X) (a b : ℕ)
      (ha : ∀ x t, (A.pullback x).rank t = a) (hb : ∀ x t, (B.pullback x).rank t = b),
      Nonempty (F.obj (stackFiniteLocallyFree_toEtale A) ≅ P.obj S.X₂) ∧
      Nonempty (F.obj (stackFiniteLocallyFree_toEtale B) ≅ P.obj S.X₃) ∧
      ∀ k m, (dmStackChernCharacter Q hQ).1 A a ha k m -
        (dmStackChernCharacter Q hQ).1 B b hb k m =
          (dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback ev V) v
            (stackFiniteLocallyFree_pullback_rank ev V v hv) k m := by
  intro F P
  obtain ⟨A,a,ha,⟨i⟩⟩ := qrrFlowGRRTargetModel Y S.X₂ hA
  obtain ⟨B,b,hb,⟨j⟩⟩ := qrrFlowGRRTargetModel Y S.X₃ hB
  have pull := qrrFlowGRRRepresentative (schemeStack_isDeligneMumford Y.scheme) hQ.1 ev
  obtain ⟨i'⟩ := pull A _ i
  obtain ⟨j'⟩ := pull B _ j
  have rank := stackFiniteLocallyFree_pullback_rank ev
  exact ⟨stackFiniteLocallyFree_pullback ev A, stackFiniteLocallyFree_pullback ev B,
    a,b,rank A a ha,rank B b hb,⟨i'⟩,⟨j'⟩,
    qrrFlowGRRNodeValue S hs hV hA hB hQ ev _ _ _ v a b (rank V v hv) (rank A a ha)
      (rank B b hb) (pull V _ e).some i' j'⟩

end HodgeAtoms.Stack
