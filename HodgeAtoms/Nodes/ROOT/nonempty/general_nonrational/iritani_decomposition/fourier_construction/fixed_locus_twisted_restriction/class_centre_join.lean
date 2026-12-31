module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_centre_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_node_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_side_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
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
attribute [local instance] Abelian.hasFiniteBiproducts Limits.hasBinaryBiproducts_of_finite_biproducts

open CategoryTheory.Limits Opposite MarkedCurveSections
open scoped ZeroObject
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))



local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm base).isAlgebraicStack
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

variable {Fv Yv : SmoothProjectiveComplexVariety} {mc : ℕ} {βm : H₂(Fv)} (iv : Fv.over ⟶ Yv.over)
    (T₂ : PrestableTheory Fv mc βm) (μ₂ : T₂.CurveModel)
    (hQ : IsSeparatedDMFiniteType M(Fv,mc,βm))
    (PF : RelativeDmCotangentPresentation (sm Fv.over.hom))
    {BY : D[schemeStack Yv.over.left]}
    (Rt : Retract (complexDual (PF.cotangentObject (dm Fv.over.left) bas))
      ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY)))
    {B : StackOver base} (hB : IsSeparatedDMFiniteType B) (xc : StackOver.Hom B M(Fv,mc,βm))
    {A' : D[B.X]}
    (u₂ : A' ≅ (dmStackDerivedPullback xc.left T₂.theory.hM hB.1).obj
      ((R*(fst(T₂.p,T₂.q),T₂.theory.hM,T₂.theory.hU)).obj
        ((dmStackDerivedPullback (T₂.theory.F.vcomp (schemeStackMap iv.left)) (SDM Yv.scheme)
          T₂.theory.hU).obj (complexDual BY))))
    (bc : ∀ jY (s : I(B,Yv)),
      Cell(B.X,schemeStack Yv.scheme;xc.left.vcomp ev(Fv,mc,βm,iv,jY),s) →
        (A' ⟶ tg(Yv,hB,complexDual BY,s)))
    {n : ℕ} (Jn : schemePower Fv.over (n+1) ⟶ schemePower Yv.over (n+1))
    (hk : ∀ k : Fin (n+1), (sm pr(Fv.over,(n+1),k) ≫ sm iv.left : rep (schemePower Fv.over (n+1)).left ⟶ rep Yv.over.left) =
      sm Jn.left ≫ sm pr(Yv.over,(n+1),k))
    (u : St B.X ⟶ rep (schemePower Fv.over (n+1)).left)
    (emb : Fin (n+1) → Fin mc)
    (ηk : ∀ k : Fin (n+1), Cell(B.X,schemeStack Yv.scheme;xc.left.vcomp ev(Fv,mc,βm,iv,emb k),
      (u ≫ sm Jn.left) ≫ sm pr(Yv.over,n+1,k)))

include hQ in
seal stableMapDMRealization in
/-- The centre of the class in the coordinates of the power. On a test stack with a map to the
moduli stack of the fixed target and a map to a power of the fixed target, take sections with
values at the marks that realize a curve model. The sections of the tangent complex of the fixed
target have a value at every mark that satisfies the evaluation identity with zero moving part,
and at the marks that are the coordinates of the power the pullback of this value to the test
stack is the value of the given sections on the pulled back summand, read in the coordinates of
the power of the ambient variety and restricted to the fixed target. -/
theorem bigJFixed_class_centre_join
    (hw : bigJFixed_model_marks hB (complexDual BY) iv xc A' bc T₂ μ₂
      (T₂.theory.F.vcomp (schemeStackMap iv.left)) u₂) :
    let K := PF.cotangentObject (dm Fv.over.left) bas
    let M₀ := M(Fv,mc,βm).X
    let U := twoFibreProductStack T₂.p T₂.q
    let π : StackInGroupoids.Hom U M₀ := fst(T₂.p,T₂.q)
    let X₂ := (R*(π,T₂.theory.hM,T₂.theory.hU)).obj
      ((dmStackDerivedPullback T₂.theory.F (dm Fv.over.left) T₂.theory.hU).obj (complexDual K))
    let V₂ := DerivedCategory.Q.obj T₂.theory.pot.resolution
    let Rs : Retract X₂ _ := ((Rt.map (dmStackDerivedPullback T₂.theory.F (dm Fv.over.left) T₂.theory.hU)).trans
      ((dmDerivedPullbackCompIso (sm iv.left) T₂.theory.F (dm Yv.over.left) (dm Fv.over.left)
        T₂.theory.hU).app (complexDual BY)).symm.retract).map (R*(π,T₂.theory.hM,T₂.theory.hU))
    ∀ (Θ : V₂ ≅ complexDual X₂),
    bigJFixed_curve_recovery T₂.theory PF (Iso.refl K) Θ →
    ∃ k₂ : V₂ ⊞ (0 : D[M₀]) ≅ V₂, (biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom = 𝟙 V₂ ∧
    ∃ a₂ : ∀ j : Fin mc, X₂ ⟶
        (dmStackDerivedPullback value(Fv,mc,βm,j) (dm Fv.over.left) T₂.theory.hM).obj (complexDual K),
      (∀ j : Fin mc, ∃ dt : Cell(M₀,schemeStack base;
          value(Fv,mc,βm,j).vcomp (sm Fv.over.hom), T₂.p.vcomp T₂.theory.b),
        pullbackToDual T₂.theory.hM (dm Fv.over.left) value(Fv,mc,βm,j) K ≫
            complexDualMap (a₂ j) ≫
            Θ.inv ≫ ((biprod.inl : V₂ ⟶ V₂ ⊞ (0 : D[M₀])) ≫ k₂.hom ≫ T₂.theory.pot.morphism) =
          (RelativeDmCotangentDescent (dm Fv.over.left) T₂.theory.hM bas
            T₂.theory.hB (sm Fv.over.hom) T₂.p value(Fv,mc,βm,j) T₂.theory.b dt PF
            T₂.theory.pot.presentation).val) ∧
      ∀ (k : Fin (n+1)) {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
          (y : StackInGroupoids.Hom P M₀) (g : StackInGroupoids.Hom B.X P)
          (c₁ : Cell(B.X,M₀; g.vcomp y,xc.left))
          (q : StackInGroupoids.Hom P (schemeStack Fv.over.left))
          (e₁ : Cell(P,schemeStack Fv.over.left; y.vcomp value(Fv,mc,βm,emb k),q))
          (e₂ : Cell(B.X,schemeStack Fv.over.left; g.vcomp q,u.vcomp (sm pr(Fv.over,n+1,k)))),
        (pull(g,hP,hB.1)).map
            ((dmStackDerivedPullback y T₂.theory.hM hP).map (a₂ (emb k)) ≫
              ((dmDerivedPullbackCompIso value(Fv,mc,βm,emb k) y (dm Fv.over.left) T₂.theory.hM hP).symm ≪≫
                dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP e₁).hom.app (complexDual K)) ≫
          (dmEtaleDerivedTriangleComparison q g (u.vcomp (sm pr(Fv.over,n+1,k))) e₂ hP (dm Fv.over.left)
            hB.1).hom.app (complexDual K) ≫
          (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,k)) u (dm Fv.over.left)
            (dm (schemePower Fv.over (n + 1)).left) hB.1).hom.app (complexDual K) =
        ((dmEtaleDerivedTriangleComparison y g xc.left c₁ hP T₂.theory.hM hB.1).app X₂).hom ≫
          ((Rs.map (dmStackDerivedPullback xc.left T₂.theory.hM hB.1)).trans u₂.symm.retract).i ≫
          (bc (emb k) _ (ηk k) ≫
            ((dmDerivedPullbackCompIso (sm pr(Yv.over,(n+1),k)) (u ≫ sm Jn.left) (dm Yv.over.left) (dm (schemePower Yv.over (n+1)).left) hB.1).app (complexDual BY) ≪≫
              (dmDerivedPullbackCompIso (sm Jn.left) u (dm (schemePower Yv.over (n+1)).left) (dm (schemePower Fv.over (n+1)).left) hB.1).app ((dmStackDerivedPullback (sm pr(Yv.over,(n+1),k)) (dm Yv.over.left) (dm (schemePower Yv.over (n+1)).left)).obj (complexDual BY)) ≪≫
              ((dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).mapIso (((dmDerivedPullbackCompIso (sm iv.left) (sm pr(Fv.over,(n+1),k)) (dm Yv.over.left) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).app (complexDual BY)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower Fv.over (n+1)).left ⟶ rep Yv.over.left => (dmStackDerivedPullback c (dm Yv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj (complexDual BY)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Yv.over,(n+1),k)) (sm Jn.left) (dm Yv.over.left) (dm (schemePower Yv.over (n+1)).left) (dm (schemePower Fv.over (n+1)).left)).app (complexDual BY))).symm).hom) ≫
          ((Rt.map (dmStackDerivedPullback (sm pr(Fv.over,n+1,k)) (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left))).map (pull(u,(dm (schemePower Fv.over (n + 1)).left),hB.1))).r := by
  intro K M₀ U π X₂ V₂ Rs Θ recov
  obtain ⟨k₂,hk₂,a₂,ha₂,H⟩ := bigJFixed_class_centre_mark iv T₂ μ₂ hQ PF (complexDual BY) Rt hB xc
    u₂ bc hw Θ recov
  refine ⟨k₂,hk₂,a₂,ha₂,fun k P hP y g c₁ q e₁ e₂ => ?_⟩
  let κ : Cell(B.X,schemeStack Yv.scheme; (u ≫ sm Jn.left) ≫ sm pr(Yv.over,n+1,k),
      (u.vcomp (sm pr(Fv.over,n+1,k))).vcomp (schemeStackMap iv.left)) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) u (sm Jn.left) (sm pr(Yv.over,n+1,k)) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u (eqToIso (hk k).symm) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u (sm pr(Fv.over,n+1,k)) (sm iv.left)).symm
  have h1 := H (emb k) hP (dm (schemePower Fv.over (n+1)).left) y g c₁ q (sm pr(Fv.over,n+1,k)) u
    e₁ e₂ (ηk k ≪≫ κ)
  have h2 := bigJFixed_model_marks_cell hB (complexDual BY) iv xc A' bc T₂ μ₂ _ u₂ hw (emb k)
    (ηk k) κ
  have h3 := bigJFixed_power_coordinate hB.1 (dm (schemePower Fv.over (n+1)).left)
    (dm (schemePower Yv.over (n+1)).left) (dm Fv.over.left) (dm Yv.over.left) u
    (sm pr(Fv.over,n+1,k)) (sm iv.left) (sm Jn.left) (sm pr(Yv.over,n+1,k)) (hk k) (complexDual BY)
  have h4 := (congrArg (fun z => z ≫
      (dmDerivedPullbackCompIso (sm iv.left) (u ≫ sm pr(Fv.over,n+1,k)) (dm Yv.over.left)
        (dm Fv.over.left) hB.1).hom.app (complexDual BY) ≫
      (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,k)) u (dm Fv.over.left)
        (dm (schemePower Fv.over (n+1)).left) hB.1).hom.app
          ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj
            (complexDual BY))) h2).trans
    ((Category.assoc _ _ _).trans (congrArg (fun z => bc (emb k) _ (ηk k) ≫ z) h3))
  exact h1.trans (congrArg (fun z => _ ≫ _ ≫ z ≫ _) h4)

end HodgeAtoms.Stack
