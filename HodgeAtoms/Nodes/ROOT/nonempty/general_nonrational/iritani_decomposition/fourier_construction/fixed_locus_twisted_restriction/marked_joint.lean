module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_origins
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_specialization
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
/-- Every comparison of two marked tests has a simultaneous model
étale locally at each point, including the common regular divisor. -/
theorem bigJFixed_marked_joint {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R₁ R₂ : CommRingCat.{0}}
    {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]} {t₂ : St[schemeStack (Spec R₂)] ⟶ St[Q]}
    {H₁ : BigJFixedMarkedChart A z t₁} {H₂ : BigJFixedMarkedChart A z t₂}
    (U₁ : BigJFixedChartModel A c e H₁) (U₂ : BigJFixedChartModel A c e H₂)
    {S : Scheme.{0}} (g₁ : S ⟶ Spec R₁) (g₂ : S ⟶ Spec R₂)
    (η : sm(g₁ ≫ H₁.a ≫ A.inclusion;S,A.chart.curve) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≅
      sm(g₂ ≫ H₂.a ≫ A.inclusion;S,A.chart.curve) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve))
    (hc : IsTwoCartesianWithCell (F := A.total.X) (X := A.base.X)
      (F' := schemeStack A.chart.curve) (X' := schemeStack A.chart.base)
      A.family.left A.chart.toBase A.chart.toCurve (schemeStackMap A.chart.family) c)
    [Etale g₁] [Etale g₂] (x : S) :
    ∃ J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η, x ∈ Set.range J.E := by
  have := U₁.hb
  have := U₁.hg
  have := U₁.hψ
  have := U₂.hb
  have := U₂.hg
  have := U₂.hψ
  have : AlgebraicGeometry.IsClosedImmersion A.inclusion := A.closed
  obtain ⟨R,A₀,e₀,f₁,f₂,he₀,hf₁,hf₂,Z,r,y₁,y₂,a₀,β,γ,hγ,hη,B,F,j,hj,hx,u,j₁,j₂,hu,
    hj₁,hj₂,uy₁,uy₂,ub₁,ub₂,w,hw,hw₁,hw₂⟩ :=
    bigJFixed_marked_span (C := A.total.X) (M := A.base.X) (f := A.chart.family)
      (p := A.family.left) (l := A.chart.toBase) (v := A.chart.toCurve) hc A.baseDM.1 A.etale
      U₁.b U₁.g (U₁.ψ ≫ Spec.algebraMap U₁.P (NodeAlgebra U₁.P U₁.r))
      (by rw [Category.assoc]; exact U₁.sq)
      U₂.b U₂.g (U₂.ψ ≫ Spec.algebraMap U₂.P (NodeAlgebra U₂.P U₂.r))
      (by rw [Category.assoc]; exact U₂.sq)
      (g₁ ≫ U₁.a ≫ pullback.fst _ _) (g₂ ≫ U₂.a ≫ pullback.fst _ _) _ _
      (by rw [U₁.ha,Category.assoc,Category.assoc,pullback.condition,Category.assoc])
      (by rw [U₂.ha,Category.assoc,Category.assoc,pullback.condition,Category.assoc]) η x
  obtain ⟨p,hp⟩ := hx
  obtain ⟨F₁,F₂,a,b,c₀,d,L,T,_,_,s,E₀,k,m,t,φ₁,φ₂,q,HF₁,HF₂,hq,hs,hE,hp',hbase,hφ₁,hφ₂,
    reg,ht₁,ht₂,ha,hb,hac,hbd,hm,W,O,l,v,θ₁,θ₂,h₁,h₂,hl,hθ₁,hθ₂,hO,hv,hk,ho₁,ho₂,
    hv₁,hv₂,hL₁,hL₂,hi₁,hi₂⟩ := bigJFixed_marked_origins U₁.r U₁.reg _ U₁.l U₁.ψ U₁.origin
      U₂.r U₂.reg _ U₂.l U₂.ψ U₂.origin f₁ f₂ j₁ j₂ (u ≫ r) ub₁ ub₂ w
      (((j ≫ e₀) ≫ g₁) ≫ U₁.a) (((j ≫ e₀) ≫ g₂) ≫ U₂.a)
      (by simp only [hw₁,Category.assoc]) (by simp only [hw₂,Category.assoc]) p
  let E' := Spec.map (CommRingCat.ofHom E₀)
  let D := Spec.map (CommRingCat.ofHom s)
  let E := E' ≫ j ≫ e₀
  let K := Spec.map (CommRingCat.ofHom k)
  have he : Etale E := by unfold E E'; infer_instance
  have hpt : x ∈ Set.range E := by
    obtain ⟨y,hy⟩ := hp'
    exact ⟨y,(congrArg (fun z => (j ≫ e₀) z) hy).trans hp⟩
  let := H₁.alg
  let := H₂.alg
  have hv₁' : v ≫ θ₁ = (E ≫ g₁) ≫ U₁.a := by
    rw [hv₁]; simp only [E,E',Category.assoc]
  have hg₁ : (E ≫ g₁) ≫ Spec.map (CommRingCat.ofHom U₁.φ) = (K ≫ D) ≫ f₁ := by
    rw [U₁.hbase,← Category.assoc,← Category.assoc,← hv₁',Category.assoc v θ₁,
      hL₁,Category.assoc,Category.assoc l h₁,hi₁,← Category.assoc v l,← Category.assoc (v ≫ l),hk,hφ₁,Category.assoc K]
  have hσ₁ : Spec.map (CommRingCat.ofHom (E₀.comp q)) ≫ j₁ =
      (E ≫ g₁) ≫ Spec.map (CommRingCat.ofHom H₁.σ.toRingHom) ≫ U₁.u := by
    have hqw : Spec.map (CommRingCat.ofHom (E₀.comp q)) = E' ≫ w := by
      unfold E'
      rw [← hq,← Spec.map_comp]
      rfl
    rw [hqw,Category.assoc,hw₁,U₁.hσ]
    simp only [E,Category.assoc]
  have hv₂' : v ≫ θ₂ = (E ≫ g₂) ≫ U₂.a := by
    rw [hv₂]; simp only [E,E',Category.assoc]
  have hg₂ : (E ≫ g₂) ≫ Spec.map (CommRingCat.ofHom U₂.φ) = (K ≫ D) ≫ f₂ := by
    rw [U₂.hbase,← Category.assoc,← Category.assoc,← hv₂',Category.assoc v θ₂,
      hL₂,Category.assoc,Category.assoc l h₂,hi₂,← Category.assoc v l,← Category.assoc (v ≫ l),hk,hφ₂,Category.assoc K]
  have hσ₂ : Spec.map (CommRingCat.ofHom (E₀.comp q)) ≫ j₂ =
      (E ≫ g₂) ≫ Spec.map (CommRingCat.ofHom H₂.σ.toRingHom) ≫ U₂.u := by
    have hqw : Spec.map (CommRingCat.ofHom (E₀.comp q)) = E' ≫ w := by
      unfold E'
      rw [← hq,← Spec.map_comp]
      rfl
    rw [hqw,Category.assoc,hw₂,U₂.hσ]
    simp only [E,Category.assoc]
  obtain ⟨V,_,alg,τ,m₁,m₂,b₀,em₁,em₂,hm₁,hm₂,hs₁,hs₂,δ₁,δ₂,hb₀,_,hx',hy',hac',hbd',hm'⟩ :=
    bigJFixed_marked_specialization (u ≫ r) (K ≫ D) (E₀.comp q)
      (by rw [hbase,← hq,← Spec.map_comp]; rfl)
      U₁.r U₁.φ U₁.hφ H₁.x H₁.y H₁.hxy H₁.σ U₁.ψ U₁.u U₁.cart f₁ j₁ ub₁ F₁ HF₁
      (E ≫ g₁) hg₁ hσ₁
      U₂.r U₂.φ U₂.hφ H₂.x H₂.y H₂.hxy H₂.σ U₂.ψ U₂.u U₂.cart f₂ j₂ ub₂ F₂ HF₂
      (E ≫ g₂) hg₂ hσ₂ a b c₀ d ha hb hac hbd
  refine ⟨⟨R,A₀,e₀,f₁,f₂,Z,r,y₁,y₂,a₀,β,γ,hγ,hη,.of L,.of T,t,m,reg,D,φ₁,φ₂,ht₁,ht₂,hφ₁,hφ₂,
    ?_,?_,E' ≫ j,E,(Category.assoc ..).symm,he,W,O ≫ u,l,hl,v,?_,?_,
    θ₁,h₁,hθ₁,hL₁,hi₁,hv₁',?_,θ₂,h₂,hθ₂,hL₂,hi₂,hv₂',?_,.of V,τ,
    Spec.map (CommRingCat.ofHom b₀) ≫ u,?_,m₁,em₁,?_,?_,δ₁,m₂,em₂,?_,?_,δ₂,
    b₀ a,b₀ b,b₀ c₀,b₀ d,hx',hy',hac',hbd',k,hk,hm.trans hm'.symm⟩,hpt⟩
  · rw [hφ₁]; infer_instance
  · rw [hφ₂]; infer_instance
  · rw [Category.assoc]; exact hO
  · rw [← Category.assoc,hv,Category.assoc,hw,Category.assoc]
  · rw [Category.assoc,uy₁,← Category.assoc,← ho₁,Category.assoc,pullback.condition,Category.assoc]
  · rw [Category.assoc,uy₂,← Category.assoc,← ho₂,Category.assoc,pullback.condition,Category.assoc]
  · rw [Category.assoc,hb₀,Category.assoc O,hO,← Category.assoc v,← Category.assoc v,hk]
  · rw [Category.assoc,H₁.hks,hs₁]
  · rw [Category.assoc,← U₁.hu,← Category.assoc,hm₁,Category.assoc,← uy₁,Category.assoc]
  · rw [Category.assoc,H₂.hks,hs₂]
  · rw [Category.assoc,← U₂.hu,← Category.assoc,hm₂,Category.assoc,← uy₂,Category.assoc]
end HodgeAtoms.Stack
