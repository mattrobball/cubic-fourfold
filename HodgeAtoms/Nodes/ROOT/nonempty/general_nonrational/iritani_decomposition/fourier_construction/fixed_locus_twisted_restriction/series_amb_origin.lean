module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_amb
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
/-- **The first component against the ambient obstruction theory.** A first component obtained
from a relabelled curve over the target has a presentation of its cotangent complex over the base
of the prestable theory, with the comparisons of the based model, such that each of its
evaluations followed by its obstruction arrow and the comparison of cotangent complexes over any
common base is the cotangent descent map of the target along that evaluation. -/
theorem bigJFixed_series_amb_origin (h : bigJFixed_series_origin hQ A φY i x b H C) :
    ∃ (k : ℕ) (δ : H₂(Y)) (g : StackOver.Hom Q M(Y,k,δ)) (P : PrestableTheory Y k δ)
      (_ : P.CurveModel) (ρ : Fin k ≃ Fin m)
      (u : CoGrothendieck.map g.left ⋙ stableMapCurve Y k δ ≅
        CoGrothendieck.map x.left ⋙ stableMapCurve F m β),
      (∀ z, u.hom.app z ≫ stableMapCurveBase ((CoGrothendieck.map x.left).obj z) =
        stableMapCurveBase ((CoGrothendieck.map g.left).obj z)) ∧
      (∀ z, u.hom.app z ≫
        ((stableMapFamily F m β).obj ((CoGrothendieck.map x.left).obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj ((CoGrothendieck.map g.left).obj z)).fiber.of.obj.map ≫
          pullback.fst _ _) ∧
      (∀ z l, (stableMapCurveMark l ((CoGrothendieck.map g.left).obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) ((CoGrothendieck.map x.left).obj z)).1) ∧
      ∃ (L : RelativeDmCotangentPresentation (g.left.vcomp P.p))
        (Fp : RelativeDmCotangentPresentation ((g.left.vcomp P.p).vcomp P.theory.b))
        (T : StackCotangentTransitivityForComposite (g.left.vcomp P.p) P.theory.b hQ.1
          P.theory.hB (SDM base).isAlgebraicStack L Fp)
        (a : C.G ≅ L.cotangentObject hQ.1 P.theory.hB)
        (jj : C.P ≅ T.pullback⟦(1 : ℤ)⟧),
        Fp.base = schemeStackSmoothAtlas base ∧
        C.t ≫ jj.hom = a.hom ≫ T.transitivity ∧
        C.l ≫ a.hom = a.hom ≫ bigJFixed_loop_map (X := Q.X) (C := P.B) (D := P.B)
          (p := g.left.vcomp P.p) (q := g.left.vcomp P.p) hQ.1 P.theory.hB P.theory.hB (𝟙 _)
          ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p)) ≪≫
            (Iso.refl _ : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p)) ≪≫
            (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p)).symm) L L ∧
        (∃ (e : Cell(Q.X,schemeStack base;
            (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp Q.toBase,
            (g.left.vcomp P.p).vcomp P.theory.b))
          (d : Cell(Q.X,schemeStack base;
            (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp ((g.left.vcomp P.p).vcomp P.theory.b),
            Q.toBase.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base))))),
          C.p ≫ a.hom = bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := P.B)
            (p := Q.toBase) (q := g.left.vcomp P.p) hQ.1 (SDM base).isAlgebraicStack
            P.theory.hB P.theory.b e H L ∧
          C.m = jj.hom ≫ T.middle ≫
            (shiftFunctor D[Q.X] (1 : ℤ)).map (bigJFixed_loop_map (X := Q.X)
              (C := schemeStack base) (D := schemeStack base)
              (p := (g.left.vcomp P.p).vcomp P.theory.b) (q := Q.toBase) hQ.1
              (SDM base).isAlgebraicStack (SDM base).isAlgebraicStack (𝟙 _) d Fp H)) ∧
        ∀ {D : StackOver base} (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base)
          (e : Cell(Q.X,P.B;(Pseudofunctor.StrongTrans.id (St Q.X)).vcomp (g.left.vcomp P.p),
            q.left.vcomp γ.left))
          (hD : IsAlgebraicStack D.X) (R : RelativeDmCotangentPresentation q.left)
          (d : St D.X ⟶ St (schemeStack base))
          (_ : Cell(D.X,schemeStack base;γ.left.vcomp P.theory.b,d))
          (j : Fin m) (t : I(Q,Y))
          (η : Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,j),t))
          (dt : Cell(Q.X,schemeStack base;t.vcomp (schemeStackMap Y.structureMap),
            q.left.vcomp d)),
          pullbackToDual hQ.1 (SDM Y.scheme) t K ≫ complexDualMap (b j t η) ≫ C.ψ ≫ a.hom ≫
              bigJFixed_loop_map (X := Q.X) (C := P.B) (D := D.X) (p := g.left.vcomp P.p)
                (q := q.left) hQ.1 P.theory.hB hD γ.left e L R =
            (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).map φY.hom ≫
              (RelativeDmCotangentDescent (SDM Y.scheme) hQ.1 (SDM base).isAlgebraicStack hD
                (schemeStackMap Y.structureMap) q.left t d dt A R).val := by
  obtain ⟨k, δ, g, P, μ, ρ, u, hb, ht, hm, U, w, ew, jU, ψ, hmarks, hmodel, hψ, he⟩ :=
    (bigJFixed_series_origin_iff ..).mp h
  obtain ⟨L, Fp, T, a, jj, hF, htr, hl, htest, e0, d0, hp, hmm⟩ :=
    (bigJFixed_based_model_iff ..).mp hmodel
  refine ⟨k, δ, g, P, μ, ρ, u, hb, ht, hm, L, Fp, T, a, jj, hF, htr, hl, ⟨e0, d0, hp, hmm⟩, ?_⟩
  intro D q γ e hD R d θ j' t η dt
  obtain ⟨l, rfl⟩ := ρ.surjective j'
  obtain ⟨κ⟩ := bigJFixed_value_relabel i g x ρ u ht hm l
  have key := bigJFixed_series_amb hQ A φY i x b g P μ ρ w ew jU ψ L a hmarks htest he
    q γ e hD R d θ l t (κ ≪≫ η) η dt
  rw [hψ]
  exact key

end HodgeAtoms.Stack
