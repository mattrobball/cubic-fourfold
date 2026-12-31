module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


set_option cleanup.letToHave false
local notation "Laur" => LaurentPolynomial ℂ
variable {r : Request} {a : Tower r} {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
  {fixed : Fixed R c} {π₀ : StackOver.Hom (OnBase a.X) R} {part : Part a fixed π₀}
/-- Actual component, quotient evaluation and the geometric comparison on this open piece. -/
def Split.CapData (b : Split part) : Prop :=
  ∀ goal : Prop, (∀
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c)

    (full : ComponentEvaluation L _h hproper π hc coeff p cap inc hi fixed)
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) a.X a.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) a.X.val) (𝟙 _) dQ)
    (geo :
    letI : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected hi
    ∀ θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ →
      ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso →
      ∀ qF : StackOver.Hom (part.D.toStackOver (OnBase a.X)) (OnBase F), HEq b.q qF →
        CapGeometry a (part.D.toStackOver (OnBase a.X)) part.hB (part.D.inclusionOver (OnBase a.X)) F hF qF π hc coeff p cap
          ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
            (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
          desc hdQ), goal) → goal

theorem Split.capData_iff (b : Split part) : b.CapData ↔
  ∀ goal : Prop, (∀
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c)

    (full : ComponentEvaluation L _h hproper π hc coeff p cap inc hi fixed)
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) a.X a.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) a.X.val) (𝟙 _) dQ)
    (geo :
    letI : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected hi
    ∀ θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ →
      ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso →
      ∀ qF : StackOver.Hom (part.D.toStackOver (OnBase a.X)) (OnBase F), HEq b.q qF →
        CapGeometry a (part.D.toStackOver (OnBase a.X)) part.hB (part.D.inclusionOver (OnBase a.X)) F hF qF π hc coeff p cap
          ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
            (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
          desc hdQ), goal) → goal := Iff.rfl

theorem Split.capOfInput (b : Split part) (data : b.CapData) :
    CapInputs a _ _ part.hB (part.D.inclusionOver (OnBase a.X)) b.q _ fixed.v := by
  refine b.capData_iff.mp data _ ?_
  intro F hF X hX hS A actStrict act hTX hTTX α D K φ L x hx hp M π hc coeff poly cap inc hi
    full dQ hdQ geo
  exact capInputs_of_component L hx hp π hc coeff poly cap inc hi full a _ part.hB _
    part.hp b.q b.proper hdQ geo

end HodgeAtoms.BigJAssembly
