module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_normalize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import TauCeti.RingTheory.Node.Basic
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- A marked étale node chart on an affine test. The chosen Cartesian
cell is normalized at the section, and the node coordinates vanish there. -/
structure BigJFixedMarkedChart {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) {Q : StackInGroupoids.{0}} (z : St[Q] ⟶ St[A.nodes.X])
    {R : CommRingCat.{0}} (t : St[schemeStack (Spec R)] ⟶ St[Q]) where
  a : Spec R ⟶ A.locus
  ζ : sm(a;Spec R,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≅ t ≫ z
  D : Scheme.{0}
  d : D ⟶ A.chart.curve
  s : D ⟶ Spec R
  δ : Spec R ⟶ D
  hd : IsPullback d s A.chart.family ((a ≫ A.inclusion) ≫ A.chart.family)
  hδ : δ ≫ s = 𝟙 _
  he : δ ≫ d = a ≫ A.inclusion
  q : sm(δ;Spec R,D) ≫ sm(s;D,Spec R) ≅ 𝟙 _
  η : sm(δ;Spec R,D) ≫ (sm(d;D,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)) ≅ ((sm(a;Spec R,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes)) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left))
  χ : (sm(d;D,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)) ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅ sm(s;D,Spec R) ≫ (((sm(a;Spec R,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes)) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left))
  hχ : IsTwoCartesianWithCell (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) (((sm(a;Spec R,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes)) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)) (sm(d;D,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)) sm(s;D,Spec R) χ
  norm : ∀ V x, cellAt χ.hom V (((schemeStackMap δ).app V).toFunctor.obj x) ≫
    ((((sm(a;Spec R,A.locus) ≫ (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes)) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)).app V).toFunctor.map (cellAt q.hom V x) =
      ((show St[A.total.X] ⟶ St[A.base.X] from A.family.left).app V).toFunctor.map (cellAt η.hom V x)
  B : CommRingCat.{0}
  [alg : Algebra R B]
  k : Spec B ⟶ D
  σ : B →ₐ[R] R
  x : B
  y : B
  hxy : x*y = 0
  hk : Etale k
  hks : k ≫ s = Spec.algebraMap R B
  hσ : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k = δ
  hx : σ x = 0
  hy : σ y = 0
  hj : Etale (Spec.map (CommRingCat.ofHom
    (NodeAlgebra.lift (0 : R) x y (by rw [hxy,map_zero])).toRingHom))
end HodgeAtoms.Stack
