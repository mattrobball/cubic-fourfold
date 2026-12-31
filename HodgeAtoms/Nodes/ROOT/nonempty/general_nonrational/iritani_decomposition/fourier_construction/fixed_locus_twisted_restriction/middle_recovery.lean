module

public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post.recovery.api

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
attribute [local irreducible] instCategoryDerivedCategory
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
local notation "Tor₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Every nonempty intermediate moduli space admits a prestable model recovering the relative obstruction morphism on the curve. -/
theorem bigJFixed_middle_recovery (Y : SmoothProjectiveComplexVariety)
    [ModObj (Tor₁).X Y.over] (k : ℕ)
    (Δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K₀' : D[schemeStack Y.scheme]} (hK₀' : IsBundleComplex K₀')
    (φ₀ : K₀' ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hx : Nonempty (GeometricPoint (stableMapDMRealization Y k Δ).X)) :
    let M := stableMapDMRealization Y k Δ
    ∃ P : PrestableTheory Y k Δ,
    (let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap)
      (SDM Y.scheme) (SDM base).isAlgebraicStack P.theory.aS
    let φY := φ₀ ≪≫ dmCotangentIdentitySquareIso (SDM Y.scheme) (SDM base).isAlgebraicStack
      (schemeStackMap Y.structureMap) A₀ A
    ∃ Θ, bigJFixed_curve_recovery P.theory A φY Θ) ∧
    ∃ (p' : St M.X ⟶ St P.B)
      (ψ : (show St M.X ⟶ St P.B from P.p) ≅ p')
      (actM : DmStackGroupAction (G := (Tor₁).X) M.X M.toBase)
      (hi : actM.smul.vcomp p' = (groupSchemeActionProjectionPseudofunctor (Tor₁).X M).vcomp p')
      (K₀ : TwoFiberProductActionPackage (M := M) (B := P.B) (C := P.C) P.p p' P.q ψ actM hi),
      Nonempty (EquivariantDmStackMorphism (twoFibreProductStack P.p P.q) (schemeStack Y.scheme)
        ((TauCeti.Stack.twoFiberProduct.fst.{1,0} P.p P.q).vcomp M.toBase)
        (schemeStackMap Y.structureMap) P.theory.F K₀.action (schemeTargetAction Tor₁ Y.over).choose) := by
  intro M
  let hT : IsSplitTorusOver Tor₁ := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  obtain ⟨actS, _, m, E, _, _, hn, _⟩ := bigJFixed_natural_theory Y k Δ hx
  obtain ⟨P,_,_,_,_,_,_,dE,_,⟨p',ψ,hi,K₀,mF,src⟩,_⟩ :=
    bigJFixed_marked_prestable Y hT k Δ E hn
  refine ⟨P,?_,p',ψ,_,hi,K₀,⟨mF⟩⟩
  intro A φY
  have hGM := groupSchemeActionProduct_isDeligneMumford Tor₁ M P.theory.hM
  refine (bigJFixed_marked_recovery Tor₁ hGM E.linearization.hTriple P.theory
    (bigJFixed_universal_nodal P) K₀.projection mF dE src hK₀' φY).elim fun Θ r => ?_
  exact ⟨Θ,r.1⟩

end HodgeAtoms.Stack
