module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_tensor_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_chart_eval
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans Bicategory AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

/-- Affine local coordinates for the two normal directions, including the projection
of the chosen target deformation chart. -/
structure SpecializationFrame {K : Type} [Field K]
    {Y' Y B : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    (D : StackDeformationSpace i) (t : StackOver.Hom B Y)
    {X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B.X)
    (hB : IsAlgebraicStack B.X) (N : StackFiniteLocallyFreeModule X) where
  W : RelativeConeEmbeddingChart p
  aff : IsAffine W.P
  affU : IsAffine W.U
  n : ℕ
  w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤)
  s : Fin n → N.carrier.val.obj (op W.point)
  atlas : SmoothAtlas B.X.toSchPseudofunctor
  Ω : W.U.Modules
  qc : Ω.IsQuasicoherent
  δ : letI := W.isClosedImmersion; W.i.conormal.obj ⟶ Ω
  diff : IsChartCotangentDifferential hB atlas W Ω δ
  T : Over (Spec (.of K))
  affT : IsAffine T.left
  a : StackInGroupoids.Hom (schemeStack T.left) Y.X
  U : Scheme.{0}
  k : U ⟶ T.left
  closed : AlgebraicGeometry.IsClosedImmersion k
  j : StackInGroupoids.Hom (schemeStack U) Y'.X
  cart : IsTwoCartesian j (schemeStackMap k) i.left a
  r : W.P ⟶ T.left
  comparison : @Iso _ Pseudofunctor.StrongTrans.homCategory
    ((schemeStackMap r).vcomp a) (W.toTarget.vcomp t.left)
  R : (map t.left).obj (schemePointObject W.toTarget) ⟶ schemePointObject a
  base : R.base = r
  aD : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k.ker).left) D.total.X
  parameter : aD.vcomp D.parameter = schemeStackMap
    ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ AffineSpace.map PUnit.{1} T.hom)
  l : (map D.projection.left).obj (schemePointObject aD) ⟶ schemePointObject a
  projection : l.base = (Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ (𝔸(PUnit.{1}; T.left) ↘ T.left)
  terminal : Nonempty (IsTerminal (CostructuredArrow.mk l))
  q : ℕ
  I : Ideal Γ(W.P, ⊤)
  centre : letI := affT; (k.ker.ideal ⟨⊤,isAffineOpen_top T.left⟩).map r.appTop.hom = I
  A : Ideal (MvPolynomial (Fin q) Γ(W.P, ⊤))
  G : Ideal (MvPolynomial (Fin q) Γ(W.P, ⊤))
  first : I.map MvPolynomial.C = A
  second : (RingHom.ker W.i.appTop.hom).map MvPolynomial.C ⊔
    Ideal.span (Set.range MvPolynomial.X) = G
end HodgeAtoms.Stack
