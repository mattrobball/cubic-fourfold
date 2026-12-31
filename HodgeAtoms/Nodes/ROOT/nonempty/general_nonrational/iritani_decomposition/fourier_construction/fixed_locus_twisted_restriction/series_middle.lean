module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_cartesian_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_original
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_parameter

import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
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

local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₀" => splitTorusOver base (ULift.{0} (Fin 1))
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "IsoT" => (Iso₀).hom.hom.hom

variable {Y : SmoothProjectiveComplexVariety} [ModObj (T₀).X Y.over]
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (z : Over.mk (𝟙 base) ⟶ (G₀).X) (ρ : Tor₁ ⟶ Tor₁)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
    (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
      (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
        (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K))
    (hW : IsDeligneMumford (groupSchemeActionProduct (Tor₁).X YS(Y)).X)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct (Tor₁).X YS(Y)).X (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[(Tor₁).X,YS(Y)] (SDM Y.scheme) hW).obj (complexDual K))

seal stableMapDMRealization in
/-- Every prefix admits a compatible family over the original target action.
The marked comparison uses the coefficient in the given target presentation. -/
theorem bigJFixed_series_middle (hx : Nonempty (GeometricPoint Q.X)) (hK : IsBundleComplex K)
    (cov : bigJFixed_target_covers Y.over z ρ A φY a b) :
    let pt := (z ≫ IsoT) ≫ ρ.hom.hom
    bigJFixed_target_point (SDM Y.scheme) hW pr[(Tor₁).X,YS(Y)] act
      (actFst (G := (Tor₁).X) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left))
      (complexDual K) α a b →
    letI : ModObj (Tor₁).X Y.over := liftedTorusModObj Y.over
    let actY := (schemeTargetAction Tor₁ Y.over).choose
    let W := groupSchemeActionProduct (G₀).X Q
    ∀ (s w : St Q.X ⟶ St W.X) (us : s ≫ pr[(G₀).X,Q] ≅ 𝟙 (St Q.X)),
      s.vcomp (actFst (G := (G₀).X) Q.toBase) = Q.toBase.vcomp (schemeStackMap z.left) →
    let t := (actFst (G := (G₀).X) Q.toBase).vcomp (schemeStackMap ((IsoT).left ≫ ρ.hom.hom.left))
    ∀ {k : ℕ} {δ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ)),
      ∃ P : PrestableTheory Y k δ, (∃ Θ, bigJFixed_curve_recovery P.theory A φY Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, @bigJFixed_section_loops Y k δ Q W.X pr[(G₀).X,Q] w s us (Tor₁).X inferInstance actY t g P V ∧
      ∀ ω, V ω →
      ∃ d v, bigJFixed_cartesian_orbit hQ (complexDual K) pt hW act α g P μ ω _ d v (Iso.refl _) := by
  intro pt hp actY W s w us hs t k δ g
  let : ModObj (Tor₁).X Y.over := liftedTorusModObj Y.over
  obtain ⟨hU,β,hβ⟩ := bigJFixed_target_original Y.over z ρ A φY a b cov
  let l : StackOver.Hom W Q := Over.homMk pr[(G₀).X,Q] rfl
  let j := IsoT ≫ ρ.hom.hom
  have hfst : (actFst (G := (G₀).X) Q.toBase).vcomp (schemeStackMap (G₀).X.hom) = W.toBase :=
    hom_schemeStack_eq_of_iso (TauCeti.Stack.twoFiberProduct.iso.{1,0} (schemeOverStack (G₀).X).toBase Q.toBase)
  have ht : t.vcomp (schemeStackMap (Tor₁).X.hom) = W.toBase := by
    change ((actFst (G := (G₀).X) Q.toBase).vcomp (schemeStackMap j.left)).vcomp _ = _
    exact (Category.assoc (obj := StackInGroupoids.{0}) (actFst (G := (G₀).X) Q.toBase)
      (schemeStackMap j.left) (schemeStackMap (Tor₁).X.hom)).trans
      ((congrArg (fun k => (actFst (G := (G₀).X) Q.toBase).vcomp k)
        ((schemeStackMap_comp_eq j.left (Tor₁).X.hom).symm.trans
          (congrArg schemeStackMap (Over.w j)))).trans hfst)
  let f : StackOver.Hom W (schemeOverStack (Tor₁).X) := Over.homMk t ht
  have he : s.vcomp t = Q.toBase.vcomp (schemeStackMap pt.left) := by
    have param := bigJFixed_family_parameter Iso₀ ρ (𝟙 Tor₁) ρ (Category.comp_id _)
      (Q := Q) (P := Q) (X := Q) (𝟙 Q.toOver) (𝟙 Q.toOver)
    exact param.2 z s hs
  obtain ⟨P,recov,hP⟩ := bigJFixed_middle_cartesian_natural hQ g hx hU A hK φY a b β l s w us f pt he hβ
  refine ⟨P,recov,fun μ => ?_⟩
  obtain ⟨V,hV,ho⟩ := hP μ
  refine ⟨V,hV,fun ω hω => ?_⟩
  obtain ⟨d,v,orb⟩ := ho ω hω
  obtain ⟨hm,hsq⟩ := (bigJFixed_cartesian_orbit_iff ..).mp orb
  exact ⟨d,v,bigJFixed_cartesian_change hQ (complexDual K) pt hW act α g P μ ω _ d v
    pt hU actY.smul β a b hβ hp (Iso.refl _) hm hsq⟩

end HodgeAtoms.Stack
