module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety}
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x : StackOver.Hom Q M(F,m,β))
    {B : D[Q.X]} (b : ∀ j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,j),s) → (B ⟶ tg(Y,hQ,complexDual K,s)))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (C : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- **The rank of the domain of the first component.** A first component obtained from a
relabelled curve with `m` marks over the target has a domain of rank `3 - m` at every geometric
point. -/
theorem bigJFixed_series_origin_rank (h : bigJFixed_series_origin hQ A φY i x b H C)
    (y : GeometricPoint Q.X) : bigJFixed_point_rank hQ.1 y C.P = 3 - (m : ℤ) := by
  obtain ⟨k, δ, g, P, μ, ρ, u, -, -, -, U, w, ew, j, ψ, -, hm, -, -⟩ :=
    (bigJFixed_series_origin_iff ..).mp h
  obtain ⟨L, Fp, T, a, jj, hF, -⟩ := (bigJFixed_based_model_iff ..).mp hm
  have hk : k = m := by simpa using Fintype.card_congr ρ
  subst hk
  have h₁ := bigJFixed_domain_point_rank P.theory.hB_dim (g.left.vcomp P.p) hQ.1 P.theory.hB
    (SDM base).isAlgebraicStack L Fp T hF y
  exact (bigJFixed_point_rank_iso hQ.1 y jj).trans (h₁.trans (by omega))

end HodgeAtoms.Stack
