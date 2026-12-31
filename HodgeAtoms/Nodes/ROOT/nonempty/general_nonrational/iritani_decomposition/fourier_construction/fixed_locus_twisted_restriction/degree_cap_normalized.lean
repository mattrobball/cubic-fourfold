module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Use the stable-map realization and its degree slice in the cap test,
retaining the actual equivariant theory and its descent. -/
theorem DegreeFrame.capDataNormalized
    {Y : SmoothProjectiveComplexVariety} [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {hT : IsSplitTorusOver T'} [IsFiltered (TorusReparametrizations T')]
    {F₀ : SmoothProjectiveComplexVariety} {i₀ : F₀.over ⟶ Y.over}
    {m₀ : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s₀ : ℕ} {e₀ : effectiveNumericalCurveClasses F₀.over.hom} {σ₀ : Fin m₀ → Fin s₀}
    {d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom}
    {B : Type} {useC : B → Prop} {valC : B → Laur}
    (fr : DegreeFrame Y hT F₀ i₀ m₀ β e₀ σ₀ d₁ B useC valC)
    {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ)
    (hm : fr.IsMarked basis z idx₀ k₀) {r : Request} (t : Tower r)
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) t.X t.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) t.X.val) (𝟙 _) dQ) :
    let n := m₀ + 1
    let R := fr.R
    let I := fr.I
    let eqv := fr.num
    let L := fr.L
    let coeff := fr.coeff
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let M := stableMapDMRealization Y n β
    let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let pt := Over.mk (𝟙 S)
    let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    let g := (⟨s₀,e₀,σ₀,d₁⟩ : Σ t, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin t) ×
      (Fin t → effectiveNumericalCurveClasses Y.over.hom))
    let geom := fun a => ∃ w : (I (eqv a)).stack.val.obj ⟨op pt⟩,
      IsBigJFixedShape Y F₀ i₀ (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((((I (eqv a)).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj)) g
    ∀ (a : B) (h : geom a) (ψ : StackOver.Hom (OnBase t.X) R.stackOver)
      (part : Part t (fr.f a h) ψ) (b : Split part),
    (let c := eqv a
    (∀ V, Nonempty (R.toOriginalOver.left.app V).toFunctor.FullyFaithful) →
    let s := TorusReparametrizations.ofIsogeny (𝟙 T') hT (TauCeti.GroupScheme.isIsogeny_id T')
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T').X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β →
      ∀ (ev₀ : StackOver.Hom R.stackOver X.toStackOver) (_heq : ev₀ = R.toOriginalOver)
        (ii : FixedComponentLocalizationInclusion X ev₀ c)
        (_hi : (fr.f a h).Z = OnBase ii.stack ∧ HEq (fr.f a h).ι ii.component),
      let F := trivialEquivariantDMStack ii.stack ii.isDM 1
        let cap := fun i => localizedEquivariantChernCap F
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' F.stack X.stack
            F.action X.action ii.equivariant).left (L i)) 1
        let G := F.toStackOver
        ∀ (_proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G ii.isDM.1 ii.isDM.2.1 ii.isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            ev₀ (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
          let f := (coarseModuliFactorOver ii.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ ii.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∀ (he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u),
        let pull := fun l y => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev l) (he l) y)
        let word := (List.ofFn fun i => cap i ^ k₀ i).reverse.prod
        let poly := (List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx₀ l))).prod *
          pull (Fin.last m₀) z
    let hF := ii.isDM
    let hi := ii.isComponent
    let F := ii.stack
    let α := ii.equivariant
    let A := X.action
    let actStrict := degreeStableMapStrictSliceAction Y T' hT n β
    let hX := X.isDM.1
    let hTX := hGX
    let X := X.stack
    letI := degreeStableMapProperty_isClosed Y n β
    let X₁ : FppfSliceStack S :=
      ⟨(degreeStableMapProperty Y n β).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
    let K := E.E
    let L := E.sourceDescent
    letI : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected hi
    ∀ θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ →
      ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X₁ A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X₁
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X₁ A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso →
      ∀ qF : StackOver.Hom (part.D.toStackOver (OnBase t.X)) (OnBase F), HEq b.q qF →
        CapGeometry t (part.D.toStackOver (OnBase t.X)) part.hB (part.D.inclusionOver (OnBase t.X)) F hF qF π hc coeff poly word
          ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
            (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
          desc hdQ) → b.CapData := by
  refine fun a h ψ part b geo => ?_
  have data := (fr.isMarked_iff basis z idx₀ k₀).mp hm
  refine b.capData_iff.mpr fun goal k => ?_
  refine data.2.2.elim fun actS d => ?_
  refine d.elim fun hs d => ?_
  refine d.elim fun m d => ?_
  refine d.elim fun E d => ?_
  refine d.elim fun r₁ d => ?_
  refine d.elim fun r₀ d => ?_
  refine d.2.2.2.elim fun x ex => ?_
  refine ex.elim fun hx ex => ?_
  refine ex.elim fun summand ex => ?_
  have ev := ex.2
  refine (ev a).elim fun proper ev => ?_
  refine ev.elim fun U ev => ?_
  refine ev.elim fun π ev => ?_
  refine ev.elim fun hc ev => ?_
  refine ev.elim fun he ev => ?_
  exact k E.sourceDescent (hx (fr.num a)) proper π hc fr.coeff _ _
    (fr.I (fr.num a)).component (fr.I (fr.num a)).isComponent (ev.2 h) hdQ
    (geo data.1 data.2.1 actS hs m E r₁ r₀ d.1 d.2.1 d.2.2.1 fr.R.toOriginalOver rfl
      (fr.I (fr.num a)) (fr.inc a h) proper U π hc he)

end HodgeAtoms.BigJAssembly
