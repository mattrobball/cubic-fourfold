module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api
import all HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The fixed virtual cycle is computed by a theory whose source is a retract
of the derived restriction of the ambient source. -/
theorem bigJFixed_virtual_retract {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (i : StackOver.Hom (OnBase F) X) (A : RelativeDmCotangentPresentation X.toBase)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hS)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (G(k,r)).X
      hF.1 (trivialDmStackGroupAction G(k,r) F) ((dmStackDerivedPullback i.left hX hF.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (hx : AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS i A φ desc
      (trivialEquivariantDMStack F hF r) x) :
    let S := Spec (CommRingCat.of k)
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let q : StackOver.Hom (OnBase F) base := StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl)
    let j : StackOver.Hom base base := 𝟙 base.toOver
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let G := trivialEquivariantDMStack F hF r
    ∃ (hB : SmoothAlgebraicStackOfDimension base 0)
      (E : RelativePerfectObstructionTheory q.left hF.1 hB.1)
      (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hF hB q E r₁ r₀)
      (_ : @Retract (DerivedCategory.{1} (DifferentialStackModules (OnBase F).X)) inferInstance
        (DerivedCategory.Q.obj E.resolution) ((dmStackDerivedPullback i.left hX hF.1).obj K))
          (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
            (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d)
          (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
            (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d'),
          RestrictedMovingEulerCorrection r F hF ((dmStackDerivedPullback i.left hX hF.1).obj K)
            desc G (trivialActionQuotientProjection T F d' hd').left
            (localizedHomogeneousChowClass G _ (trivialEquivariantChowLift r F hF hd _
              (behrendFantechiVirtualClass hF hB q E H))) x := by
  intro S base q j T G
  obtain ⟨hB,cell,C,W,P,h₀,h₁,r₁,r₀,H,d,hd,d',hd',hm⟩ :=
    bigJFixed_fixed_arrow r F hF hX hS i A φ desc x hx
  let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1)
    i.left j.left cell A C φ W
  let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P φ₀ h₀ h₁
  let hret : @Retract (DerivedCategory.{1} (DifferentialStackModules (OnBase F).X)) inferInstance
      (DerivedCategory.Q.obj E.resolution) (W.summand 1) :=
    ⟨P.iso.hom,P.iso.inv,P.iso.hom_inv_id⟩
  exact ⟨hB,E,r₁,r₀,H,hret.trans (W.split 1),d,hd,d',hd',hm⟩

end HodgeAtoms
