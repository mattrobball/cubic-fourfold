module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import TauCeti.RingTheory.Node.Basic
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
structure BigJFixedJointModel {C M : StackOver Ground} {π : StackOver.Hom C M}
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
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)) where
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
    (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)) ≅
    sm(f₂;Spec R,Spec U₂.P) ≫ (sm(U₂.b;Spec U₂.P,A.chart.base) ≫
    (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase))
  γ : sm(y₁;Z,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≅
    sm(y₂;Z,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)
  hγ : ∀ V (t : St[schemeStack Z].obj V),
        ∃ (i : fib[schemeStackMap A.chart.family,V].obj (fib[schemeStackMap y₁,V].obj t) ⟶
            fib[schemeStackMap U₁.b,V].obj (fib[schemeStackMap f₁,V].obj (fib[schemeStackMap r,V].obj t)))
          (j : fib[schemeStackMap A.chart.family,V].obj (fib[schemeStackMap y₂,V].obj t) ⟶
            fib[schemeStackMap U₂.b,V].obj (fib[schemeStackMap f₂,V].obj (fib[schemeStackMap r,V].obj t))),
          cellAt c.hom V (fib[schemeStackMap y₁,V].obj t) ≫ fib[A.chart.toBase,V].map i ≫ cellAt β.hom V (fib[schemeStackMap r,V].obj t) =
          fib[A.family.left,V].map (cellAt γ.hom V t) ≫ cellAt c.hom V (fib[schemeStackMap y₂,V].obj t) ≫ fib[A.chart.toBase,V].map j
  hη : ∀ V (t : St[schemeStack (Spec A₀)].obj V),
        ∃ (i : fib[schemeStackMap y₁,V].obj (fib[schemeStackMap a₀,V].obj t) ⟶
            fib[schemeStackMap (g₁ ≫ H₁.a ≫ A.inclusion),V].obj (fib[schemeStackMap e₀,V].obj t))
          (j : fib[schemeStackMap y₂,V].obj (fib[schemeStackMap a₀,V].obj t) ⟶
            fib[schemeStackMap (g₂ ≫ H₂.a ≫ A.inclusion),V].obj (fib[schemeStackMap e₀,V].obj t)),
          cellAt γ.hom V (fib[schemeStackMap a₀,V].obj t) ≫ fib[A.chart.toCurve,V].map j =
          fib[A.chart.toCurve,V].map i ≫ cellAt η.hom V (fib[schemeStackMap e₀,V].obj t)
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
  et₁ : Etale (Spec.map (CommRingCat.ofHom φ₁))
  et₂ : Etale (Spec.map (CommRingCat.ofHom φ₂))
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
  eθ₁ : Etale θ₁
  hθ₁ : θ₁ ≫ U₁.l = l ≫ h₁
  hh₁ : h₁ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {U₁.r}))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) ≫ Spec.map (CommRingCat.ofHom φ₁)
  hv₁ : v ≫ θ₁ = (E ≫ g₁) ≫ U₁.a
  hy₁ : o ≫ y₁ = (θ₁ ≫ pullback.snd U₁.g A.inclusion) ≫ A.inclusion
  θ₂ : W ⟶ pullback U₂.g A.inclusion
  h₂ : Spec (.of (L ⧸ Ideal.span {t})) ⟶ Spec (.of (U₂.P ⧸ Ideal.span {U₂.r}))
  eθ₂ : Etale θ₂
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
end HodgeAtoms.Stack
