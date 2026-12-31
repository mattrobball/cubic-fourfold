module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.initial_ambient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smaller_ambient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.excess_equation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.slice_ambient
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_minimalAmbient
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (η : StackPoints X.X) :
    ∃ (c : RelativeConeEmbeddingChart p.left) (x : c.U),
      StackPoints.ofScheme c.toSource x = η ∧ IsAffine c.U ∧ IsAffine c.P ∧
      AlgebraicGeometry.IsIntegral c.P ∧ ∃ (s : c.P ⟶ Spec (.of K)),
        c.toTarget.vcomp B.toBase = schemeStackMap s ∧
        SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s ∧ 0 ≤ b + (r₀ : ℤ) := by
  classical
  let Good (d : ℕ) := ∃ (c : RelativeConeEmbeddingChart p.left) (x : c.U),
    StackPoints.ofScheme c.toSource x = η ∧ IsAffine c.U ∧ IsAffine c.P ∧
    AlgebraicGeometry.IsIntegral c.P ∧ ∃ (s : c.P ⟶ Spec (.of K)),
      c.toTarget.vcomp B.toBase = schemeStackMap s ∧ SmoothOfRelativeDimension d s
  have h : ∃ d, Good d := coneSpecialization_initialAmbient hX hB p η
  let n := Nat.find h
  obtain ⟨a,y,hy,hU,hP,hI,s,hs,hn⟩ := Nat.find_spec h
  have hle : (n : ℤ) ≤ b + (r₀ : ℤ) := by
    by_contra! bad
    obtain ⟨c,x,hx,hU',hP',hI',t,d,hd,hdt,A,M,hM,δ,hδ,L,hL,u,hu,φ,F,hF⟩ :=
      coneSpecialization_excessEquation hX hB p E W a y s hs n hn bad
    let := c.isClosedImmersion
    obtain ⟨a',z,hz,j,hj,hnd⟩ :=
      coneSpecialization_sliceAmbient hB p c x A M δ hδ L u hu φ F hF
    obtain ⟨e,hed,c',w,hw,hw'⟩ := coneSpecialization_smallerAmbient hB p t d hdt a' z j hj hnd
    exact (not_lt_of_ge (Nat.find_min' h (m := e)
      ⟨c',w,hw.trans (hz.trans (hx.trans hy)),hw'⟩)) (hed.trans_le hd)
  obtain ⟨c,x,hx,hu,hp,hi,t,ht,hdt⟩ :=
    coneSpecialization_padAmbient (p := p) a y s hs n hn ((b + (r₀ : ℤ)).toNat - n)
  rw [Nat.sub_add_cancel (by omega)] at hdt
  exact ⟨c,x,hx.trans hy,hu,hp,hi,t,ht,hdt,by omega⟩

end HodgeAtoms.Stack
