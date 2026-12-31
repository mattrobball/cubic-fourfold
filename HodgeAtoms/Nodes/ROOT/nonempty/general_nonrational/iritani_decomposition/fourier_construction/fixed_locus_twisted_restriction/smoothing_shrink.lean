module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_baseChange
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
import Mathlib.AlgebraicGeometry.PullbackCarrier

import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- Shrink the parameter base so the smoothing equation is regular
everywhere, retaining a lift of the chosen node. -/
theorem bigJFixed_smoothing_shrink {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) (x : A.locus) :
    ∃ (R : Type) (_ : CommRing R) (t : R) (T : Scheme.{0}) (_ : IsAffine T)
      (b : Spec (.of R) ⟶ A.chart.base) (g : T ⟶ A.chart.curve)
      (ψ : T ⟶ Spec (.of (NodeAlgebra R t))) (y : T),
      IsSMulRegular R t ∧ Etale b ∧ Etale g ∧ Etale ψ ∧ g y = A.inclusion x ∧
      g ≫ A.chart.family = ψ ≫ Spec.algebraMap R (NodeAlgebra R t) ≫ b := by
  obtain ⟨R,T,_,_,t,b,g,ψ,y,hb,hg,hψ,hy,he,_,_,f,hf,hreg⟩ := bigJFixed_smoothing_regular A x
  let S := Localization.Away f
  let r := Spec.algebraMap R S
  have hr : IsOpenImmersion r := by unfold r S Spec.algebraMap; infer_instance
  let q := ψ ≫ Spec.algebraMap R (NodeAlgebra R t)
  have hy' : q y ∈ Set.range r := by
    change q y ∈ Set.range (PrimeSpectrum.comap (algebraMap R S))
    rw [PrimeSpectrum.localization_away_comap_range S f]
    exact hf
  obtain ⟨w,hw⟩ := hy'
  obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := r) y w hw.symm
  let u := pullback.fst q r
  let j := pullback.snd q r
  have hu : IsPullback u j q r := IsPullback.of_hasPullback q r
  have hn := (bigJFixed_smoothing_baseChange (algebraMap R S) (t := t) rfl).flip
  have hj := hu.of_bot' hn
  have ej := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hj hψ
  refine ⟨S,_,_,pullback q r,inferInstance,r ≫ b,u ≫ g,_,v,hreg,inferInstance,?_,ej,?_,?_⟩
  · unfold u; infer_instance
  · rw [Scheme.Hom.comp_apply,show u v = y from hv,hy]
  · have H : u ≫ q = j ≫ r := hu.w
    unfold q at H
    rw [Category.assoc,he,← Category.assoc ψ,← Category.assoc,H,
      Category.assoc,← Category.assoc _ _ (r ≫ b),hn.lift_snd]
end HodgeAtoms.Stack
