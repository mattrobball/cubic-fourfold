module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_shrink
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_cover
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
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Every DM test of the node stack has an affine étale cover lifting to
regular parameter charts, with the node given by the scheme-theoretic origin. -/
theorem bigJFixed_smoothing_models {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (z : StackInGroupoids.Hom Q A.nodes.X) :
    ∃ (I : Type) (R : I → CommRingCat.{0})
      (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (R i))) Q)
      (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i)),
      (etaleTopology Q.toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (Spec (R i)), t i, ht i⟩) ∧
      ∀ i, ∃ (P : Type) (_ : CommRing P) (r : P) (T : Scheme.{0}) (_ : IsAffine T)
        (b : Spec (.of P) ⟶ A.chart.base) (g : T ⟶ A.chart.curve)
        (ψ : T ⟶ Spec (.of (NodeAlgebra P r)))
        (l : pullback g A.inclusion ⟶ Spec (.of (P ⧸ Ideal.span {r})))
        (a : Spec (R i) ⟶ pullback g A.inclusion),
        IsSMulRegular P r ∧ Etale b ∧ Etale g ∧ Etale ψ ∧ Etale l ∧
        g ≫ A.chart.family = ψ ≫ Spec.algebraMap P (NodeAlgebra P r) ≫ b ∧
        IsPullback (pullback.fst g A.inclusion) l ψ
          (Spec.map (CommRingCat.ofHom (NodeAlgebra.evalZero r).toRingHom)) ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap (a ≫ pullback.snd g A.inclusion)).vcomp A.toNodes) ((t i).vcomp z)) := by
  obtain ⟨hp,hs,_⟩ := bigJFixed_smoothing_atlas A
  choose P c r T aff b g ψ y reg hb hg hψ hy he using bigJFixed_smoothing_shrink A
  have origin (x : A.locus) := bigJFixed_smoothing_origin A (r x) (g x) (b x) (ψ x) (he x)
  have hc (x : A.locus) : x ∈ Set.range (pullback.snd (g x) A.inclusion) := by
    obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := g x)
      (g := A.inclusion) (y x) x (hy x)
    exact ⟨w,hw⟩
  obtain ⟨I,R,t,ht,cov,h⟩ := bigJFixed_smoothing_cover hQ z A.toNodes hp hs
    (fun x => pullback (g x) A.inclusion) (fun x => pullback.snd (g x) A.inclusion)
    (fun x => (origin x).1) hc
  refine ⟨I,R,t,ht,cov,fun i => ?_⟩
  obtain ⟨x,a,ha⟩ := h i
  obtain ⟨l,hl,ho⟩ := (origin x).2
  exact ⟨P x,c x,r x,T x,aff x,b x,g x,ψ x,l,a,reg x,hb x,hg x,hψ x,hl,he x,ho,ha⟩
end HodgeAtoms.Stack
