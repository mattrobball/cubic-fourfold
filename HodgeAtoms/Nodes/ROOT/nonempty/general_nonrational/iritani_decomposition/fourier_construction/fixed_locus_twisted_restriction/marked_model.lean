module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_cells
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

/-- An ambient regular parameter model of a marked chart, including its
two comparison squares and the coordinate-preserving specialization. -/
structure BigJFixedChartModel {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase))
    (e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve))
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R : CommRingCat.{0}}
    {t : St[schemeStack (Spec R)] ⟶ St[Q]} (H : BigJFixedMarkedChart A z t) where
  P : CommRingCat.{0}
  r : P
  T : Scheme.{0}
  [aff : IsAffine T]
  b : Spec P ⟶ A.chart.base
  g : T ⟶ A.chart.curve
  ψ : T ⟶ Spec (.of (NodeAlgebra P r))
  l : pullback g A.inclusion ⟶ Spec (.of (P ⧸ Ideal.span {r}))
  a : Spec R ⟶ pullback g A.inclusion
  ha : H.a = a ≫ pullback.snd g A.inclusion
  reg : IsSMulRegular P r
  hb : Etale b
  hg : Etale g
  hψ : Etale ψ
  hl : Etale l
  sq : g ≫ A.chart.family = ψ ≫ Spec.algebraMap P (NodeAlgebra P r) ≫ b
  origin : IsPullback (pullback.fst g A.inclusion) l ψ
    (Spec.map (CommRingCat.ofHom (NodeAlgebra.evalZero r).toRingHom))
  φ : P →+* R
  hφ : φ r = 0
  hbase : Spec.map (CommRingCat.ofHom φ) = (a ≫ l) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))
  u : Spec H.B ⟶ T
  hσ : (letI := H.alg
        Spec.map (CommRingCat.ofHom H.σ.toRingHom) ≫ u = a ≫ pullback.fst g A.inclusion)
  hu : u ≫ g = H.k ≫ H.d
  cart : (letI := H.alg
          IsPullback u (Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) H.x H.y
            (by rw [H.hxy,map_zero])).toRingHom)) ψ (Spec.map (CommRingCat.ofHom (NodeAlgebra.mapRingHom φ hφ))))
  E : sm(H.δ;Spec R,H.D) ≫ sm(H.d;H.D,A.chart.curve) ≅ sm(H.a;Spec R,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve)
  F : sm(H.d;H.D,A.chart.curve) ≫ sm(A.chart.family;A.chart.curve,A.chart.base) ≅
    sm(H.s;H.D,Spec R) ≫ sm((H.a ≫ A.inclusion) ≫ A.chart.family;Spec R,A.chart.base)
  hη : ∀ V x, cellAt H.η.hom V x = fib[A.chart.toCurve,V].map (cellAt E.hom V x) ≫
    cellAt e.inv V (fib[schemeStackMap H.a,V].obj x)
  β : sm((H.a ≫ A.inclusion) ≫ A.chart.family;Spec R,A.chart.base) ≫
    (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase) ≅
    ((sm(H.a;Spec R,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes)) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫
      (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)
  hχ : ∀ V x, cellAt H.χ.hom V x = cellAt c.hom V (fib[schemeStackMap H.d,V].obj x) ≫
    fib[A.chart.toBase,V].map (cellAt F.hom V x) ≫ cellAt β.hom V (fib[schemeStackMap H.s,V].obj x)
end HodgeAtoms.Stack
