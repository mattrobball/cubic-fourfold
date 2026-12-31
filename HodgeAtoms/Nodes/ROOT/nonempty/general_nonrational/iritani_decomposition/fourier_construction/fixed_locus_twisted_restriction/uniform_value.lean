module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uniform_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_ambient_value
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_marking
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

/-- Compute all marked differentials with the prescribed global pairing,
so that comparison cells can transport the same section summand. -/
theorem bigJFixed_uniform_value
    (orb : bigJFixed_uniform_orbit P μ hQ x A₀ φ₀ pt hT act α v d Θ) :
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
  ∃ (u : H.obj N ⟶ H.obj N)
    (i : H.obj (complexDual N) ≅ complexDual (H.obj N)),
    i.hom = dualPullback P.theory.hM hQ.1 x.left N ∧
    d ≫ (H.mapIso Θ ≪≫ i).hom =
      (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap u ∧
  ∃ w : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
      Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        ((H.obj N) ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)),
    bigJFixed_model_marks hQ (complexDual K) (𝟙 Y.over) x (H.obj N) w P μ P.theory.F (Iso.refl _) ∧
    bigJFixed_marked_orbit hQ (complexDual K) pt hT act α x P μ v (H.obj N)
      u w ∧
    ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme))
      (ζ : Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t))
      (L' : RelativeDmCotangentPresentation (x.left.vcomp P.p))
      (c' : Cell(W.X, schemeStack base; t.vcomp (schemeStackMap Y.structureMap),
        (x.left.vcomp P.p).vcomp (P.theory.b.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))))),
    let e := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (x.left.vcomp P.p : St W.X ⟶ St P.B)).symm
    pullbackToDual hQ.1 (SDM Y.scheme) t K ≫ complexDualMap (w j t ζ) ≫ (H.mapIso Θ ≪≫ i).inv ≫
      H.map P.theory.pot.morphism ≫
        (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB P.theory.hB P.p (x.left.vcomp P.p)
          x.left (Pseudofunctor.StrongTrans.id (St P.B)) e P.theory.pot.presentation L').val =
      (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).map φ₀.hom ≫
        (RelativeDmCotangentDescent (SDM Y.scheme) hQ.1 (SDM base).isAlgebraicStack P.theory.hB
          (schemeStackMap Y.structureMap) (x.left.vcomp P.p) t (P.theory.b.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))) c' A₀ L').val := by
  intro U π ρ eComm A φY L V N H
  obtain ⟨u,i,hi,eq,mark,w,model,orbit,values⟩ := (bigJFixed_uniform_orbit_iff P μ hQ x A₀ φ₀ pt hT act α v d Θ).mp orb
  refine ⟨u,i,hi,eq,w,model,orbit,?_⟩
  intro j t ζ L' c' e
  obtain ⟨r,b,η,_,hw⟩ := values j
  let s := pulledCurveSection P.p r b
  let c := pulledCurveSection_over P.p r b
  obtain ⟨a,ha⟩ := pulledCurveSection_marking P.p r b
  let y := value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))
  let f := schemeStackMap Y.structureMap
  obtain ⟨hbase⟩ := P.theory.valid.2.1
  have over {M U Y S B D : SchPseudofunctor.{0}}
      {s : M ⟶ U} {F : U ⟶ Y} {π : U ⟶ M} {ρ : U ⟶ D}
      {p : M ⟶ B} {q : D ⟶ B} {h : D ⟶ S} {b : B ⟶ S} {f : Y ⟶ S} {y : M ⟶ Y}
      (η : s ≫ F ≅ y) (c : 𝟙 M ≅ s ≫ π) (eF : F ≫ f ≅ ρ ≫ h)
      (hbase : q ≫ b ≅ h) (comm : π ≫ p ≅ ρ ≫ q) : Nonempty (y ≫ f ≅ p ≫ b) :=
    ⟨whiskerRightIso η.symm f ≪≫ (α_ s F f) ≪≫ whiskerLeftIso s eF ≪≫
      whiskerLeftIso s (whiskerLeftIso ρ hbase.symm) ≪≫ whiskerLeftIso s (α_ ρ q b).symm ≪≫
      whiskerLeftIso s (whiskerRightIso comm.symm b) ≪≫ whiskerLeftIso s (α_ π p b) ≪≫
      (α_ s π (p ≫ b)).symm ≪≫ whiskerRightIso c.symm (p ≫ b) ≪≫ (λ_ (p ≫ b))⟩
  obtain ⟨dt⟩ := over η c P.theory.eF hbase eComm
  have h := mark s c r b a ha η dt
  have ready := bigJFixed_arm_ambient_value (Y := Y.scheme) (S := base) (W := M(Y,k,Δ).X)
    (M := W.X) (B := P.B) (y := schemeStackMap Y.structureMap) (p := P.p)
    (q := x.left.vcomp P.p) (t := y) (g := x.left) (d := P.theory.b)
    (K := K) (E := DerivedCategory.Q.obj P.theory.pot.resolution) (X := N) (Z := H.obj N) (t' := t)
    (SDM Y.scheme) P.theory.hM hQ.1 (SDM base).isAlgebraicStack
    P.theory.hB dt e A P.theory.pot.presentation L' φY P.theory.pot.morphism Θ _ h i (𝟙 (H.obj N))
  refine Eq.trans (ready ?_ ζ (w j t ζ) ?_ c') ?_
  · erw [complexDualMap_id,Category.comp_id]
    exact hi
  · rw [hw t ζ]
    erw [Category.id_comp]
    <;> rfl
  · unfold φY
    erw [Iso.trans_hom,Functor.map_comp,Category.assoc]
    exact congrArg (fun m => (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).map φ₀.hom ≫ m)
      (dmStackDerivedPullback_map_identitySquareIso_comp (SDM Y.scheme) hQ.1
        (SDM base).isAlgebraicStack P.theory.hB (schemeStackMap Y.structureMap)
        (x.left.vcomp P.p) t _ c' A₀ A L')

end HodgeAtoms.Stack
