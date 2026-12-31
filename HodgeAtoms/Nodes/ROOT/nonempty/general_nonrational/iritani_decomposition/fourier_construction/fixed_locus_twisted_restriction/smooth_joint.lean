module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import TauCeti.RingTheory.Node.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_origins
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_specialization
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

/-- A simultaneous refinement of two marked charts with one parameter
divisor, a comparison of the ambient curves and a pointed coordinate change. -/
structure BigJFixedSmoothJoint {C M : StackOver Ground} {π : StackOver.Hom C M}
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
    {C' B' : StackInGroupoids.{0}} (q₀ : St[C'] ⟶ St[B'])
    (l₀ : St[schemeStack A.chart.base] ⟶ St[B']) (v₀ : St[schemeStack A.chart.curve] ⟶ St[C'])
    (d₀ : v₀ ≫ q₀ ≅ sm(A.chart.family;A.chart.curve,A.chart.base) ≫ l₀)
    (η : sm(g₁ ≫ H₁.a ≫ A.inclusion;S,A.chart.curve) ≫
      v₀ ≅
      sm(g₂ ≫ H₂.a ≫ A.inclusion;S,A.chart.curve) ≫
      v₀) where
  R : CommRingCat.{0}
  A₀ : CommRingCat.{0}
  e₀ : Spec A₀ ⟶ S
  f₁ : Spec R ⟶ Spec U₁.P
  f₂ : Spec R ⟶ Spec U₂.P
  Z : Scheme.{0}
  r : Z ⟶ Spec R
  y₁ : Z ⟶ A.chart.curve
  y₂ : Z ⟶ A.chart.curve
  a₀ : Spec A₀ ⟶ Z
  β : sm(f₁;Spec R,Spec U₁.P) ≫ (sm(U₁.b;Spec U₁.P,A.chart.base) ≫
    l₀) ≅
    sm(f₂;Spec R,Spec U₂.P) ≫ (sm(U₂.b;Spec U₂.P,A.chart.base) ≫
    l₀)
  γ : sm(y₁;Z,A.chart.curve) ≫ v₀ ≅
    sm(y₂;Z,A.chart.curve) ≫ v₀
  hγ : ∀ V (t : St[schemeStack Z].obj V),
        ∃ (i : fib[schemeStackMap A.chart.family,V].obj (fib[schemeStackMap y₁,V].obj t) ⟶
            fib[schemeStackMap U₁.b,V].obj (fib[schemeStackMap f₁,V].obj (fib[schemeStackMap r,V].obj t)))
          (j : fib[schemeStackMap A.chart.family,V].obj (fib[schemeStackMap y₂,V].obj t) ⟶
            fib[schemeStackMap U₂.b,V].obj (fib[schemeStackMap f₂,V].obj (fib[schemeStackMap r,V].obj t))),
          cellAt d₀.hom V (fib[schemeStackMap y₁,V].obj t) ≫ fib[l₀,V].map i ≫ cellAt β.hom V (fib[schemeStackMap r,V].obj t) =
          fib[q₀,V].map (cellAt γ.hom V t) ≫ cellAt d₀.hom V (fib[schemeStackMap y₂,V].obj t) ≫ fib[l₀,V].map j
  hη : ∀ V (t : St[schemeStack (Spec A₀)].obj V),
        ∃ (i : fib[schemeStackMap y₁,V].obj (fib[schemeStackMap a₀,V].obj t) ⟶
            fib[schemeStackMap (g₁ ≫ H₁.a ≫ A.inclusion),V].obj (fib[schemeStackMap e₀,V].obj t))
          (j : fib[schemeStackMap y₂,V].obj (fib[schemeStackMap a₀,V].obj t) ⟶
            fib[schemeStackMap (g₂ ≫ H₂.a ≫ A.inclusion),V].obj (fib[schemeStackMap e₀,V].obj t)),
          cellAt γ.hom V (fib[schemeStackMap a₀,V].obj t) ≫ fib[v₀,V].map j =
          fib[v₀,V].map i ≫ cellAt η.hom V (fib[schemeStackMap e₀,V].obj t)
  L : CommRingCat.{0}
  T : CommRingCat.{0}
  t : L
  m : L
  reg : IsSMulRegular L t
  D : Spec L ⟶ Spec R
  φ₁ : U₁.P →+* L
  φ₂ : U₂.P →+* L
  hφ₁ : φ₁ U₁.r = t
  hφ₂ : φ₂ U₂.r = m*t
  hf₁ : Spec.map (CommRingCat.ofHom φ₁) = D ≫ f₁
  hf₂ : Spec.map (CommRingCat.ofHom φ₂) = D ≫ f₂
  et₁ : Smooth (Spec.map (CommRingCat.ofHom φ₁))
  et₂ : Smooth (Spec.map (CommRingCat.ofHom φ₂))
  j : Spec T ⟶ Spec A₀
  E : Spec T ⟶ S
  hj : E = j ≫ e₀
  he : Etale E
  W : Scheme.{0}
  o : W ⟶ Z
  l : W ⟶ Spec (.of (L ⧸ Ideal.span {t}))
  hl : Etale l
  v : Spec T ⟶ W
  ho : o ≫ r = (l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))) ≫ D
  hv : v ≫ o = j ≫ a₀
  θ₁ : W ⟶ pullback U₁.g A.inclusion
  h₁ : Spec (.of (L ⧸ Ideal.span {t})) ⟶ Spec (.of (U₁.P ⧸ Ideal.span {U₁.r}))
  hθ₁ : θ₁ ≫ U₁.l = l ≫ h₁
  hh₁ : h₁ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {U₁.r}))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) ≫ Spec.map (CommRingCat.ofHom φ₁)
  hv₁ : v ≫ θ₁ = (E ≫ g₁) ≫ U₁.a
  hy₁ : o ≫ y₁ = (θ₁ ≫ pullback.snd U₁.g A.inclusion) ≫ A.inclusion
  θ₂ : W ⟶ pullback U₂.g A.inclusion
  h₂ : Spec (.of (L ⧸ Ideal.span {t})) ⟶ Spec (.of (U₂.P ⧸ Ideal.span {U₂.r}))
  hθ₂ : θ₂ ≫ U₂.l = l ≫ h₂
  hh₂ : h₂ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {U₂.r}))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) ≫ Spec.map (CommRingCat.ofHom φ₂)
  hv₂ : v ≫ θ₂ = (E ≫ g₂) ≫ U₂.a
  hy₂ : o ≫ y₂ = (θ₂ ≫ pullback.snd U₂.g A.inclusion) ≫ A.inclusion
  V : CommRingCat.{0}
  [alg : Algebra T V]
  τ : V →ₐ[T] T
  u : Spec V ⟶ Z
  hu : u ≫ r = Spec.algebraMap T V ≫ v ≫ o ≫ r
  m₁ : H₁.B →+* V
  em₁ : Etale (Spec.map (CommRingCat.ofHom m₁))
  hs₁ : (Spec.map (CommRingCat.ofHom m₁) ≫ H₁.k) ≫ H₁.s = Spec.algebraMap T V ≫ E ≫ g₁
  hd₁ : (Spec.map (CommRingCat.ofHom m₁) ≫ H₁.k) ≫ H₁.d = u ≫ y₁
  hσ₁ : (letI := H₁.alg
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom m₁) =
      (E ≫ g₁) ≫ Spec.map (CommRingCat.ofHom H₁.σ.toRingHom))
  m₂ : H₂.B →+* V
  em₂ : Etale (Spec.map (CommRingCat.ofHom m₂))
  hs₂ : (Spec.map (CommRingCat.ofHom m₂) ≫ H₂.k) ≫ H₂.s = Spec.algebraMap T V ≫ E ≫ g₂
  hd₂ : (Spec.map (CommRingCat.ofHom m₂) ≫ H₂.k) ≫ H₂.d = u ≫ y₂
  hσ₂ : (letI := H₂.alg
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom m₂) =
      (E ≫ g₂) ≫ Spec.map (CommRingCat.ofHom H₂.σ.toRingHom))
  a : V
  b : V
  c₀ : V
  d : V
  hx : m₂ H₂.x = a*m₁ H₁.x + b*m₁ H₁.y
  hy : m₂ H₂.y = c₀*m₁ H₁.x + d*m₁ H₁.y
  hac : τ (a*c₀) = 0
  hbd : τ (b*d) = 0
  k : L →+* T
  hk : (v ≫ l) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) =
    Spec.map (CommRingCat.ofHom k)
  hm : k m = τ (a*d+b*c₀)

set_option cleanup.letToHave false in
/-- Every comparison of two marked tests has a simultaneous model
étale locally at each point, including the common regular divisor. -/
theorem bigJFixed_smooth_joint {C M : StackOver Ground} {π : StackOver.Hom C M}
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
    {C' B' : StackInGroupoids.{0}} (q₀ : St[C'] ⟶ St[B'])
    (l₀ : St[schemeStack A.chart.base] ⟶ St[B']) (v₀ : St[schemeStack A.chart.curve] ⟶ St[C'])
    (d₀ : v₀ ≫ q₀ ≅ sm(A.chart.family;A.chart.curve,A.chart.base) ≫ l₀)
    (η : sm(g₁ ≫ H₁.a ≫ A.inclusion;S,A.chart.curve) ≫
      v₀ ≅
      sm(g₂ ≫ H₂.a ≫ A.inclusion;S,A.chart.curve) ≫
      v₀)
    (hc : IsTwoCartesianWithCell q₀ l₀ v₀ (schemeStackMap A.chart.family) d₀)
    (hB : IsAlgebraicStack B') (hl₀ : IsRepresentableWith (HoldsViaSome @Smooth) l₀)
    [Etale g₁] [Etale g₂] (x : S) :
    ∃ J : BigJFixedSmoothJoint A U₁ U₂ g₁ g₂ q₀ l₀ v₀ d₀ η, x ∈ Set.range J.E := by
  have := U₁.hb
  have := U₁.hg
  have := U₁.hψ
  have := U₂.hb
  have := U₂.hg
  have := U₂.hψ
  have : AlgebraicGeometry.IsClosedImmersion A.inclusion := A.closed
  obtain ⟨R,A₀,e₀,f₁,f₂,he₀,hf₁,hf₂,Z,r,y₁,y₂,a₀,β,γ,hγ,hη,B,F,j,hj,hx,u,j₁,j₂,hu,
    uy₁,uy₂,ub₁,ub₂,hj₁,hj₂,w,hw,hw₁,hw₂⟩ :=
    bigJFixed_smooth_span (f := A.chart.family) hc hB hl₀
      U₁.b U₁.g (U₁.ψ ≫ Spec.algebraMap U₁.P (NodeAlgebra U₁.P U₁.r))
      (by rw [Category.assoc]; exact U₁.sq)
      U₂.b U₂.g (U₂.ψ ≫ Spec.algebraMap U₂.P (NodeAlgebra U₂.P U₂.r))
      (by rw [Category.assoc]; exact U₂.sq)
      (g₁ ≫ U₁.a ≫ pullback.fst _ _) (g₂ ≫ U₂.a ≫ pullback.fst _ _) _ _
      (by rw [U₁.ha,Category.assoc,Category.assoc,pullback.condition,Category.assoc])
      (by rw [U₂.ha,Category.assoc,Category.assoc,pullback.condition,Category.assoc]) η x
  obtain ⟨p,hp⟩ := hx
  obtain ⟨F₁,F₂,a,b,c₀,d,L,T,_,_,s,E₀,k,m,t,φ₁,φ₂,q,HF₁,HF₂,hq,hs,hE,hp',hbase,hφ₁,hφ₂,
    reg,ht₁,ht₂,ha,hb,hac,hbd,hm,W,O,l,v,θ₁,θ₂,h₁,h₂,hl,hO,hv,hk,ho₁,ho₂,
    hv₁,hv₂,hL₁,hL₂,hi₁,hi₂⟩ := bigJFixed_smooth_origins U₁.r U₁.reg _ U₁.l U₁.ψ U₁.origin
      U₂.r U₂.reg _ U₂.l U₂.ψ U₂.origin f₁ f₂ j₁ j₂ (u ≫ r) ub₁ ub₂ hj₁ hj₂ w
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
    bigJFixed_smooth_specialization (u ≫ r) (K ≫ D) (E₀.comp q)
      (by rw [hbase,← hq,← Spec.map_comp]; rfl)
      U₁.r U₁.φ U₁.hφ H₁.x H₁.y H₁.hxy H₁.σ U₁.ψ U₁.u U₁.cart f₁ j₁ ub₁ hj₁ F₁ HF₁
      (E ≫ g₁) hg₁ hσ₁
      U₂.r U₂.φ U₂.hφ H₂.x H₂.y H₂.hxy H₂.σ U₂.ψ U₂.u U₂.cart f₂ j₂ ub₂ hj₂ F₂ HF₂
      (E ≫ g₂) hg₂ hσ₂ a b c₀ d ha hb hac hbd
  refine ⟨⟨R,A₀,e₀,f₁,f₂,Z,r,y₁,y₂,a₀,β,γ,hγ,hη,.of L,.of T,t,m,reg,D,φ₁,φ₂,ht₁,ht₂,hφ₁,hφ₂,
    ?_,?_,E' ≫ j,E,(Category.assoc ..).symm,he,W,O ≫ u,l,hl,v,?_,?_,
    θ₁,h₁,hL₁,hi₁,hv₁',?_,θ₂,h₂,hL₂,hi₂,hv₂',?_,.of V,τ,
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
