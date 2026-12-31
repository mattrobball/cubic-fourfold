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
open Stacks.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- Matching along a smooth evaluation on the right. The left atlas need only be smooth
over the ground field. This allows a second matching after forming the first cut. -/
theorem trrSmoothMatchDimension {X Y U : StackOver B₀} {Z P Q : Over B₀}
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
    (sP : Smooth P.hom) (sj : Smooth j.left) (N : ℕ) (sZ : SmoothOfRelativeDimension N Z.hom)
    (d e : ℤ) (sx : SmoothAlgebraicStackOfDimension X d) (sy : SmoothAlgebraicStackOfDimension Y e) :
    SmoothAlgebraicStackOfDimension U (d + e - N) := by
  obtain ⟨w, wet, wsu⟩ := qrrMatchingAtlas cart p q i j pet psu qet qsu hp hq
  have : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Z.hom)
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
  obtain ⟨d₁, rfl, sr⟩ := atlas hX p pet psu sP sx ⟨pullback.fst i.left j.left h.some⟩
  obtain ⟨e₁, rfl, ss⟩ := atlas hY q qet qsu sQ sy ⟨pullback.snd i.left j.left h.some⟩
  have sj : SmoothOfRelativeDimension (e₁ - N) j.left := by
    refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq j.left (e₁ - N) fun x => ?_
    let n := relativeDimensionFunction j.left (isCohenMacaulay_fiber_of_smooth j.left) x
    let V := relativeDimensionOpen j.left (isCohenMacaulay_fiber_of_smooth j.left) n
    have hx : x ∈ V := (mem_relativeDimensionOpen j.left _ _ x).2 rfl
    have hn : SmoothOfRelativeDimension n (V.ι ≫ j.left) :=
      smoothOfRelativeDimension_relativeDimensionOpen j.left n
    have he : SmoothOfRelativeDimension (n + N) (V.ι ≫ Q.hom) := by
      rw [← Over.w j, ← Category.assoc]
      exact smoothOfRelativeDimension_comp n N _ _
    have ha : SmoothOfRelativeDimension (0 + e₁) (V.ι ≫ Q.hom) := inferInstance
    have eq : n + N = 0 + e₁ :=
      SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (V.ι ≫ Q.hom) ⟨x, hx⟩
    rw [show e₁ - N = n by omega]
    exact fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (n := n) j.left (U := V) ⟨x, hx⟩
  have hj : SmoothOfRelativeDimension (e₁ - N + N) Q.hom := by
    rw [← Over.w j]
    exact smoothOfRelativeDimension_comp _ _ _ _
  have eq : e₁ - N + N = e₁ :=
    SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension Q.hom (pullback.snd i.left j.left h.some)
  exact ⟨e₁ - N + d₁, by omega, smoothOfRelativeDimension_comp (e₁ - N) d₁ _ _⟩

end HodgeAtoms
