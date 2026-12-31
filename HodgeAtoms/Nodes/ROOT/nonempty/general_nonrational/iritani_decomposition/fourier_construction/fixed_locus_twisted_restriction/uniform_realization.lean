module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uniform_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realized_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)


variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p))
    (d : (dmStackDerivedPullback x.left P.theory.hM hQ.1).obj (DerivedCategory.Q.obj P.theory.pot.resolution) ⟶
      (dmStackDerivedPullback x.left P.theory.hM hQ.1).obj (DerivedCategory.Q.obj P.theory.pot.resolution))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))

/-- Use the model identification of the actual pulled sections for all actions and recover the obstruction morphism on the whole curve. -/
def bigJFixed_uniform_realization : Prop :=
  let U := Us(P.p,P.q)
  let π : St U ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
  let ρ : St U ⟶ St P.C := snd(P.p,P.q)
  let eComm := twoFibreProductComm.{0,1} P.p P.q
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap) (SDM Y.scheme) (SDM base).isAlgebraicStack P.theory.aS
  let φY := φ₀ ≪≫ dmCotangentIdentitySquareIso (SDM Y.scheme) (SDM base).isAlgebraicStack (schemeStackMap Y.structureMap) A₀ A
  let L := dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU
  let V := L.obj (complexDual K)
  let N := (R*(π,P.theory.hM,P.theory.hU)).obj V
  let H := dmStackDerivedPullback x.left P.theory.hM hQ.1
  bigJFixed_curve_recovery P.theory A φY Θ ∧
  ∃ (u : H.obj N ⟶ H.obj N)
    (i : H.obj (complexDual N) ≅ complexDual (H.obj N)),
    i.hom = dualPullback P.theory.hM hQ.1 x.left N ∧
    d ≫ (H.mapIso Θ ≪≫ i).hom =
      (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap u ∧
    (∀ (s : StackInGroupoids.Hom M(Y,k,Δ).X U)
      (c : Cell(M(Y,k,Δ).X, M(Y,k,Δ).X; Pseudofunctor.StrongTrans.id M(Y,k,Δ).X.toSchPseudofunctor, s.vcomp π))
      (r : StackInGroupoids.Hom P.B P.C)
      (b : Cell(P.B, P.B; Pseudofunctor.StrongTrans.id P.B.toSchPseudofunctor, r.vcomp P.q))
      (a : Cell(M(Y,k,Δ).X, P.C; s.vcomp ρ, P.p.vcomp r))
      (_ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c P.p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s π P.p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eComm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ P.q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a P.q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) P.p r P.q =
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) P.p ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) P.p).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) P.p b)
      {t : StackInGroupoids.Hom M(Y,k,Δ).X (schemeStack Y.scheme)} (ε : Cell(M(Y,k,Δ).X, schemeStack Y.scheme; s.vcomp P.theory.F, t))
      (dt : Cell(M(Y,k,Δ).X, schemeStack base; t.vcomp (schemeStackMap Y.structureMap), P.p.vcomp P.theory.b)),
      pullbackToDual P.theory.hM (SDM Y.scheme) t K ≫
          complexDualMap (mapValue P.theory.hM P.theory.hU (SDM Y.scheme) π P.theory.F s c ε (complexDual K)) ≫ Θ.inv ≫ P.theory.pot.morphism =
        (dmStackDerivedPullback t (SDM Y.scheme) P.theory.hM).map φY.hom ≫
          (RelativeDmCotangentDescent (SDM Y.scheme) P.theory.hM (SDM base).isAlgebraicStack P.theory.hB (schemeStackMap Y.structureMap) P.p t P.theory.b dt A P.theory.pot.presentation).val) ∧
  ∃ w : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
      Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        ((H.obj N) ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)),
    bigJFixed_realized_orbit hQ (complexDual K) pt hT act α x P μ v (H.obj N)
      u w (Iso.refl _) ∧
    ∀ j : Fin k,
    let y := value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))
    ∃ (r : StackInGroupoids.Hom P.B P.C)
      (b : Cell(P.B,P.B; Pseudofunctor.StrongTrans.id P.B.toSchPseudofunctor, r.vcomp P.q)),
    let s := pulledCurveSection P.p r b
    let c := pulledCurveSection_over P.p r b
    ∃ η : Cell(M(Y,k,Δ).X,schemeStack Y.scheme; s.vcomp P.theory.F,y),
      (∀ (S : Scheme.{0}) (w : M(Y,k,Δ).X.toSchPseudofunctor.obj ⟨op S⟩),
        μ.point P.p S (fib[s,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[P.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
        (μ.family (fib[P.p,⟨op S⟩].obj w)).marking j) ∧
      ∀ (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme))
        (ζ : Cell(W.X,schemeStack Y.scheme; x.left.vcomp y,t)),
      w j t ζ = H.map (mapValue P.theory.hM P.theory.hU (SDM Y.scheme) π P.theory.F s c η (complexDual K)) ≫
        ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) P.theory.hM hQ.1).symm ≪≫
          dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app (complexDual K)

end HodgeAtoms.Stack
