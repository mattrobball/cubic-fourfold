module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_amb
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

open CategoryTheory.Limits Opposite
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- The evaluation of a relabelled first component at a marking, followed by its obstruction
arrow and the comparison of cotangent complexes over any common base, is the cotangent descent
map of the target along that evaluation. -/
theorem bigJFixed_series_amb
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety}
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x : StackOver.Hom Q M(F,m,β))
    {B : D[Q.X]} (b : ∀ j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,j),s) → (B ⟶ tg(Y,hQ,complexDual K,s)))
    {k : ℕ} {δ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ)) (P : PrestableTheory Y k δ)
    (μ : P.CurveModel) (ρ : Fin k ≃ Fin m)
    {U : D[Q.X]} (w : ∀ j (s : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ,𝟙 Y.over,j),s) →
          (U ⟶ tg(Y,hQ,complexDual K,s)))
    (ew : _) (j : U ≅ B) {G : D[Q.X]} (ψ : complexDual U ⟶ G)
    (L : RelativeDmCotangentPresentation (g.left.vcomp P.p))
    (a : G ≅ L.cotangentObject hQ.1 P.theory.hB)
    (hmarks : bigJFixed_model_marks (Y := Y) (W := Y) (k := k) (β := δ) hQ (complexDual K)
      (𝟙 Y.over) g U w P μ P.theory.F ew)
    (ht : bigJFixed_test_arrow hQ A φY P g ew L (ψ ≫ a.hom))
    (he : ∀ l s (ε : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),s))
        (η : Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,ρ l),s)),
        w l s ε = j.hom ≫ b (ρ l) s η)
    {D : StackOver base} (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base)
    (e : Cell(Q.X,P.B;(Pseudofunctor.StrongTrans.id (St Q.X)).vcomp (g.left.vcomp P.p),
      q.left.vcomp γ.left))
    (hD : IsAlgebraicStack D.X) (R : RelativeDmCotangentPresentation q.left)
    (d : St D.X ⟶ St (schemeStack base))
    (θ : Cell(D.X,schemeStack base;γ.left.vcomp P.theory.b,d))
    (l : Fin k) (t : I(Q,Y))
    (ε : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),t))
    (η : Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,ρ l),t))
    (dt : Cell(Q.X,schemeStack base;t.vcomp (schemeStackMap Y.structureMap),q.left.vcomp d)) :
    pullbackToDual hQ.1 (SDM Y.scheme) t K ≫ complexDualMap (b (ρ l) t η) ≫
        (complexDualMap j.hom ≫ ψ) ≫ a.hom ≫
        bigJFixed_loop_map (X := Q.X) (C := P.B) (D := D.X) (p := g.left.vcomp P.p)
          (q := q.left) hQ.1 P.theory.hB hD γ.left e L R =
      (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).map φY.hom ≫
        (RelativeDmCotangentDescent (SDM Y.scheme) hQ.1 (SDM base).isAlgebraicStack hD
          (schemeStackMap Y.structureMap) q.left t d dt A R).val := by
  let c : Cell(Q.X,P.B;g.left.vcomp P.p,q.left.vcomp γ.left) :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p)).symm ≪≫ e
  obtain ⟨Θ, hχ, recov, hfac⟩ :=
    bigJFixed_test_arrow_factor hQ A φY P g ew L (ψ ≫ a.hom) q γ c hD R ht
  have hloop : bigJFixed_loop_map (X := Q.X) (C := P.B) (D := D.X) (p := g.left.vcomp P.p)
      (q := q.left) hQ.1 P.theory.hB hD γ.left
      ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p)) ≪≫ c) L R =
      bigJFixed_loop_map (X := Q.X) (C := P.B) (D := D.X) (p := g.left.vcomp P.p)
        (q := q.left) hQ.1 P.theory.hB hD γ.left e L R :=
    congrArg (fun z => bigJFixed_loop_map (X := Q.X) (C := P.B) (D := D.X)
      (p := g.left.vcomp P.p) (q := q.left) hQ.1 P.theory.hB hD γ.left z L R)
      (Iso.self_symm_id_assoc _ _)
  have hw' : bigJFixed_model_marks (Y := Y) (W := Y) (k := k) (β := δ) hQ (complexDual K)
      (𝟙 Y.over) g _ (fun j t ζ => ew.inv ≫ w j t ζ) P μ P.theory.F (Iso.refl _) := by
    refine (bigJFixed_model_marks_iff ..).mpr fun j => ?_
    obtain ⟨s, c', η', hs, hval⟩ := (bigJFixed_model_marks_iff ..).mp hmarks j
    refine ⟨s, c', η', hs, fun t ζ => ?_⟩
    exact (congrArg (fun z => ew.inv ≫ z) (hval t ζ)).trans
      ((Iso.inv_hom_id_assoc ew _).trans (Category.id_comp _).symm)
  have hs := bigJFixed_seed_amb P μ g q.left γ.left d c θ hQ hD R A φY Θ recov hχ
    (fun j t ζ => ew.inv ≫ w j t ζ) hw' l t ε ew.symm (w l t ε) rfl dt
  have h2 := (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => (ψ ≫ a.hom) ≫ z) hloop).symm.trans hfac)
  have hw : complexDualMap (w l t ε) = complexDualMap (b (ρ l) t η) ≫ complexDualMap j.hom :=
    (congrArg (fun z => complexDualMap z) (he l t ε η)).trans (complexDualMap_comp _ _)
  refine Eq.trans ?_ hs
  refine whisker_eq _ ?_
  refine Eq.trans ?_ (eq_whisker hw.symm _)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  refine (Category.assoc _ _ _).trans ?_
  refine whisker_eq _ ?_
  exact h2

end HodgeAtoms.Stack
