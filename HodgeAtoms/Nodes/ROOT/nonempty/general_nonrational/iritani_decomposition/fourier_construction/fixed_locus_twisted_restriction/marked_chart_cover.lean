module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_pointed
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

set_option cleanup.letToHave false in
/-- Every DM test of the node stack admits an affine étale cover with
marked charts and compatible regular ambient models. -/
theorem bigJFixed_marked_chart_cover {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase))
    (e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve))
    (hc : IsTwoCartesianWithCell (F := A.total.X) (X := A.base.X)
      (F' := schemeStack A.chart.curve) (X' := schemeStack A.chart.base)
      A.family.left A.chart.toBase A.chart.toCurve (schemeStackMap A.chart.family) c)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (z : St[Q] ⟶ St[A.nodes.X]) :
    ∃ (I : Type) (R : I → CommRingCat.{0})
      (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (R i))) Q)
      (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i)),
      (etaleTopology Q.toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (Spec (R i)), t i, ht i⟩) ∧
      ∀ i, ∃ H : BigJFixedMarkedChart A z (t i), Nonempty (BigJFixedChartModel A c e H) := by
  obtain ⟨I,R,t,ht,hcov,h⟩ := bigJFixed_smoothing_models A hQ z
  refine ⟨I,R,t,ht,hcov,?_⟩
  intro i
  obtain ⟨P,inst,r,T,aff,b,g,ψ,l,a,reg,hb,hg,hψ,hl,sq,origin,⟨ζ⟩⟩ := h i
  let a₀ := a ≫ pullback.snd g A.inclusion
  let r₀ := (a₀ ≫ A.inclusion) ≫ A.chart.family
  let D := pullback A.chart.family r₀
  let d : D ⟶ A.chart.curve := pullback.fst _ _
  let s : D ⟶ Spec (R i) := pullback.snd _ _
  have hd : IsPullback d s A.chart.family r₀ := IsPullback.of_hasPullback _ _
  let δ := hd.lift (a₀ ≫ A.inclusion) (𝟙 _) (Category.id_comp r₀).symm
  have hδ : δ ≫ s = 𝟙 _ := hd.lift_snd _ _ _
  have he : δ ≫ d = a₀ ≫ A.inclusion := hd.lift_fst _ _ _
  have hd' : IsPullback d s A.chart.family (δ ≫ d ≫ A.chart.family) := by
    rw [← Category.assoc,he]
    exact hd
  obtain ⟨φ,hφ,hbase,B,instB,alg,k,σ,x,y,hxy,u,hk,hks,hσ,hx,hy,hj,hσu,hu,cart⟩ :=
    bigJFixed_smoothing_pointed A r b g ψ sq l origin.w a d s δ hd' hδ he
  obtain ⟨q,η,χ,hχ,norm,E,F,hη,β,Hχ⟩ := bigJFixed_marked_cells
    (C := A.total.X) (M := A.base.X) (N := A.nodes.X)
    (f := A.chart.family) (m := A.inclusion) (p := A.family.left)
    (l := A.chart.toBase) (t := A.chart.toCurve) (n := A.toNodes) (j := A.inc.left)
    c hc e a₀ d s δ hd hδ he
  refine ⟨⟨a₀,ζ,D,d,s,δ,hd,hδ,he,q,η,χ,hχ,norm,.of B,k,σ,x,y,hxy,hk,hks,hσ,hx,hy,hj⟩,
    ⟨⟨.of P,r,T,b,g,ψ,l,a,rfl,reg,hb,hg,hψ,hl,sq,origin,φ,hφ,hbase,u,hσu,hu,cart,E,F,hη,β,Hχ⟩⟩⟩
end HodgeAtoms.Stack
