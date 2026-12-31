module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_common
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_relabel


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
  {Y W : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
  (x : StackOver.Hom Q M(W,k,β))
  (E : D[Q.X])
  (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
      (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))

  (T : PrestableTheory W k β) (μ : T.CurveModel)
  (F : StackInGroupoids.Hom (twoFibreProductStack T.p T.q) (schemeStack Y.scheme))
  (e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(fst(T.p,T.q),T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)))


/-- The values of a marked model at two coordinates of the same mark differ by the comparison of
the two coordinates. -/
theorem bigJFixed_model_marks_cell (hv : bigJFixed_model_marks hQ Z i x E v T μ F e) (j : Fin k)
    {t t' : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)}
    (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t))
    (θ : Cell(Q.X,schemeStack Y.scheme; t, t')) :
    v j t' (ζ ≪≫ θ) = v j t ζ ≫ (dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 θ).hom.app Z := by
  obtain ⟨s,c,η,-,h⟩ := (bigJFixed_model_marks_iff hQ Z i x E v T μ F e).mp hv j
  rw [h t' (ζ ≪≫ θ), h t ζ]
  have e1 : ∀ {r : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)}
      (ξ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), r)),
      ((dmDerivedPullbackCompIso (value(W,k,β,j).vcomp (schemeStackMap i.left)) x.left (SDM Y.scheme)
        T.theory.hM hQ.1).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ξ).hom.app Z =
      (dmDerivedPullbackCompIso (value(W,k,β,j).vcomp (schemeStackMap i.left)) x.left (SDM Y.scheme)
        T.theory.hM hQ.1).inv.app Z ≫ (dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ξ).hom.app Z :=
    fun _ => rfl
  rw [e1, e1]
  have ht := dmEtaleDerivedTwoMorphism_trans_app (SDM Y.scheme) hQ.1 ζ θ Z
  refine (congrArg (fun z => e.hom ≫ _ ≫ _ ≫ z) ht).trans ?_
  exact (congrArg (fun z => e.hom ≫ z) ((congrArg (fun z => _ ≫ z)
    (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
      (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
