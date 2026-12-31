module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_base
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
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
local notation "h(" U ")" => schemeOverStack U

/-- In the stable ambient range a smooth approximation carrying an embedded universal curve induces a Chow-detecting cover for the closed target. -/
theorem qrrCoverStable {F A : SmoothProjectiveComplexVariety} (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    (s : β ≠ 0 ∨ 3 ≤ n + 1) (t : pf(j,β) ≠ 0 ∨ 3 ≤ n + 1)
    {g : StackOver.Hom M(F,n+1,β) M(A,n+1,pf(j,β))} (hg : QrrFlowGRRPostcomp j g)
    {P : Over B₀} (prop : Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom)
    (q : StackOver.Hom h(P) M(A,n+1,pf(j,β))) (l : ℕ)
    (fq : IsFlatMorphismDMStacks q.left) (dq : IsPureRelativeDimensionDMStacks q.left l)
    (sq : IsRepresentableWith (HoldsViaSome @Smooth) q.left)
    (inj : ∃ (hD : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
      (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
      (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left l),
      ∀ i : ℤ, Function.Injective
      (rationalChowFlatPullback hD hM(F,n+1,β) (StackOver.twoFibreProductFst g q) flat l rel i))
    {R : Over B₀} (v : R ⟶ P) (u : StackOver.Hom h(R) M(A,n+2,pf(j,β)))
    (su : IsTwoCartesian u.left (schemeStackMap v.left) fg(A,n+1,pf(j,β),t).left q.left)
    (c : ℕ) (e : R.left ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver (c+1) P.left)
    (he : AlgebraicGeometry.IsClosedImmersion e)
    (pe : e ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver (c+1) P.left ↘ P.left) = v.left) :
    Nonempty (QrrFlowGRRCover F A j n β s pf(j,β)) := by
  obtain ⟨sm, sep, qc⟩ := prop
  have hP : IsSeparatedDMFiniteType h(P) := schemeStackOver_dm_ft P
  obtain ⟨hD, flat, rel, hinj⟩ := inj
  obtain ⟨X, i, hi, a, hX, fa, da, sa, ha⟩ :=
    qrrCoverBase hM(F,n+1,β) hM(A,n+1,pf(j,β)) g (qrrPostcompClosed hg) hP q l fq dq hD flat rel hinj
  obtain ⟨p, hp⟩ := qrrFlowGRRPostcomp_exists F A j (n+2) β
  obtain ⟨C, π, k, w, pb, sw, hw⟩ := qrrCoverCurve s t hg hp i v a q u sa su
  obtain ⟨hC, f, hf, ff, df, pr⟩ := qrrCoverProjection s hX π a w sw
  obtain ⟨hR, sr, fu⟩ := qrrCoverSmooth hM(A,n+1,pf(j,β)) hM(A,n+2,pf(j,β))
    (qrrFlowGRRProjectiveAmbient_smooth A m hA (n+2) pf(j,β)) fg(A,n+1,pf(j,β),t) hP v q u sq l fq dq su
  exact ⟨⟨X,C,P,R,hX,hC,hP,hR,sm,sr,π,v,i,k,hi,pb,a,l,fa,da,ha,w,f,hf,ff,df,pr,
    by rw [hf]; exact sw, q,fq,u,fu,fun _ => su,p,hp,hw,c,e,he,pe⟩⟩

end HodgeAtoms
