module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.smooth_atlas_dimension
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_chart_tools
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.expected_dimension
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.evaluation_atlas
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matching_atlas
public noncomputable section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)
theorem qrrSmoothMatchDimension {X Y U : StackOver B₀} {Z P Q : Over B₀}
    {a : StackOver.Hom U X} {b : StackOver.Hom U Y}
    {x : StackInGroupoids.Hom X.X (schemeStack Z.left)}
    {y : StackInGroupoids.Hom Y.X (schemeStack Z.left)}
    (cart : IsTwoCartesian a.left b.left x y)
    (hU : IsSeparatedDMFiniteType U) (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (p : StackOver.Hom (schemeOverStack P) X) (q : StackOver.Hom (schemeOverStack Q) Y)
    (i : P ⟶ Z) (j : Q ⟶ Z)
    (pet : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (psu : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (qet : IsRepresentableWith (HoldsViaSome @Etale) q.left)
    (qsu : IsRepresentableWith (HoldsViaSome @Surjective) q.left)
    (hp : p.left.vcomp x = schemeStackMap i.left)
    (hq : q.left.vcomp y = schemeStackMap j.left)
    (si : Smooth i.left) (sj : Smooth j.left) (N : ℕ) (sZ : SmoothOfRelativeDimension N Z.hom)
    (d e : ℤ) (sx : SmoothAlgebraicStackOfDimension X d) (sy : SmoothAlgebraicStackOfDimension Y e) :
    SmoothAlgebraicStackOfDimension U (d + e - N) := by
  obtain ⟨w, wet, wsu⟩ := qrrMatchingAtlas cart p q i j pet psu qet qsu hp hq
  have : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Z.hom)
  have sP : Smooth P.hom := by rw [← Over.w i]; infer_instance
  have sQ : Smooth Q.hom := by rw [← Over.w j]; infer_instance
  refine qrrSmoothAtlasDimension U hU _ w wet wsu
    (show Smooth (pullback.fst i.left j.left ≫ P.hom) by infer_instance) _ ?_
  intro h
  have atlas {V : Over B₀} {M : StackOver B₀} {r : ℤ}
      (hM : IsSeparatedDMFiniteType M) (u : StackOver.Hom (schemeOverStack V) M)
      (he : IsRepresentableWith (HoldsViaSome @Etale) u.left)
      (hs : IsRepresentableWith (HoldsViaSome @Surjective) u.left)
      (sm : Smooth V.hom) (dim : SmoothAlgebraicStackOfDimension M r) (ne : Nonempty V.left) :
      ∃ a : ℕ, r = (a : ℤ) ∧ SmoothOfRelativeDimension a V.hom := by
    obtain ⟨x⟩ := ne
    obtain ⟨K, instK, instAlg, ι, hι⟩ := exists_geometric_lift x
    let := instK
    let := instAlg
    have hc : u.left.vcomp M.toBase = schemeStackMap V.hom := Over.w u
    obtain ⟨m, -, hm⟩ := exists_topologicalKrullDimAt_eq_of_atlas_point dim.1 V.hom u.left
      hc he hs dim.2.2 ι x hι
    exact ⟨m, hm, smoothOfRelativeDimension_of_atlas dim.1 V.hom u.left hc he hs sm hm dim.2.2⟩
  obtain ⟨r, rfl, sr⟩ := atlas hX p pet psu sP sx ⟨pullback.fst i.left j.left h.some⟩
  obtain ⟨s, rfl, ss⟩ := atlas hY q qet qsu sQ sy ⟨pullback.snd i.left j.left h.some⟩
  exact qrrMatchChartDimension i j (N := N) r s h

theorem qrrProjectiveMatchDimension (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) B₀)))
    {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (d₁ d₂ : H₂(A))
    (U : StackOver B₀) (hU : IsSeparatedDMFiniteType U)
    (a : StackOver.Hom U M(A,n₁,d₁)) (b : StackOver.Hom U M(A,n₂,d₂))
    (cart : IsTwoCartesian a.left b.left ev(A,n₁,d₁,i₁) ev(A,n₂,d₂,i₂))
    : SmoothAlgebraicStackOfDimension U (gwVirtualDimension A n₁ d₁ +
      gwVirtualDimension A n₂ d₂ - TopologicalSpace.dim A.over.left) := by
  let N := TopologicalSpace.dim A.over.left
  have sA : SmoothOfRelativeDimension N A.structureMap := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim A.scheme) A.structureMap
    infer_instance
  have dim (n : ℕ) (β : H₂(A)) :
      SmoothAlgebraicStackOfDimension M(A,n,β) (gwVirtualDimension A n β) := by
    have h := qrrFlowGRRProjectiveAmbient_smooth A m hA n β
    exact ⟨(stableMapDMRealization_dm A n β).1.isAlgebraicStack, h,
      qrrExpectedDimension A m hA n β h⟩
  obtain ⟨P, p, u, pe, ps, pu, su⟩ := qrrEvaluationAtlas A m hA n₁ i₁ d₁ (dim n₁ d₁).2.1
  obtain ⟨Q, q, v, qe, qs, qv, sv⟩ := qrrEvaluationAtlas A m hA n₂ i₂ d₂ (dim n₂ d₂).2.1
  exact qrrSmoothMatchDimension cart hU (stableMapDMRealization_dm A n₁ d₁)
    (stableMapDMRealization_dm A n₂ d₂) p q u v pe ps qe qs pu qv su sv N sA _ _ (dim n₁ d₁) (dim n₂ d₂)

end HodgeAtoms
