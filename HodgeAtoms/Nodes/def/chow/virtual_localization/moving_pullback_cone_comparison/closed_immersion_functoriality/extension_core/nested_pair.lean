module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.inl_pairing
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.basis_pair_index
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false in
/-- The obstruction bundle bases on two nested charts have dual sections for
which the first block is exactly the pullback along the resolution map. -/
theorem coneSpecialization_nestedPair
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
    {A : RelativeConeEmbeddingChart p.left} {A' : RelativeConeEmbeddingChart q.left}
    [IsAffine A.U] [IsAffine A'.U]
    (sq : EmbeddingChartMorphism (g := w.left) (i := 𝟙 B.X.toSchPseudofunctor) e A A') :
  let F := Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor) (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
  let _m := Sheaf.modulePullbackMonoidal (structureSheafCommRing M.X.toSchPseudofunctor) (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
  let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
  let D := SheafOfModules.restrictScalars.{1} (structureSheafComparison W.X).hom
  let R := structureSheafCommRing W.X.toSchPseudofunctor
  let Z₁ := (normalSheafChartEtaleObject A).object
  let Z₂ := (normalSheafChartEtaleObject A').object
  let u : (sectionPairPresheaf w.left Z₁ hM.1 hW.1).obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) A.toSource ≪≫ sq.c₁.symm⟩
  ∀ (f : F.obj (E.resolution.X (-1)) ⟶ (E''.resolution.X (-1)))
    (eQ : D.obj (stackFiniteLocallyFree_toEtale Q) ≅ (F.obj (E.resolution.X (-1))).dual)
    (_ : stackFiniteLocallyFree_etalePullbackComparison w.left hM.1 hW.1 hE.M₁ ≫ eQ.hom =
      F.map hE.dualIso₁.hom ≫ monoidalInternalDualComparison F (E.resolution.X (-1)))
    (pr : hE''.M₁.carrier ⟶ Q.carrier)
    (_ : D.map (stackFiniteLocallyFree_toEtaleMap pr) ≫ eQ.hom =
      hE''.dualIso₁.hom ≫ (MonoidalClosed.pre f).app (SheafOfModules.unit (ringCatSheaf R)))
    {U : StackFiniteLocallyFreeModule W.X} (j : U.carrier ⟶ hE''.M₁.carrier) (_ : j ≫ pr = 0)
    {n l : ℕ} (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
    (a : Module.Basis (Fin n ⊕ Fin l) Γ(A'.U, ⊤) (hE''.M₁.carrier.val.obj (op A'.point)))
    (c : Fin l → U.carrier.val.obj (op A'.point))
    (_ : ∀ r, (pr.val ≫ eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left hE.M₁)).app
      (op A'.point) (a (.inl r)) = hE.M₁.carrier.val.map sq.pointMap.op (b₀ r))
    (_ : ∀ r, a (.inr r) = j.val.app (op A'.point) (c r)),
    ∃ (y : Fin n → (E.resolution.X (-1)).val.obj (op Z₁))
    (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₁))
    (y' : Fin n ⊕ Fin l → (E''.resolution.X (-1)).val.obj (op Z₂))
    (ub' : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE''.M₁.carrier Z₂)),
    (∀ r, (ub r).1 (Functor.elementsMk Z₁.V.obj (op A.U) (𝟙 A.U)) = b₀ r) ∧
    (∀ r h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) (E.resolution.X (-1)) Z₁
      (y h) (hE.dualIso₁.hom.val.app (op Z₁) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₁) (ub r))) =
        if r = h then 1 else 0) ∧
    (∀ r, (ub' r).1 (Functor.elementsMk Z₂.V.obj (op A'.U) (𝟙 A'.U)) = a r) ∧
    (∀ r h, evaluateSheafDualSection R (E''.resolution.X (-1)) Z₂
      (y' h) (hE''.dualIso₁.hom.val.app (op Z₂) (stackFiniteLocallyFree_toEtaleSection hE''.M₁ (op Z₂) (ub' r))) =
        if r = h then 1 else 0) ∧
    ∀ r, y' (.inl r) = f.val.app (op Z₂) (etaleSectionPullbackPub (X := M.X) (X' := W.X) w.left hM.1 hW.1 (E.resolution.X (-1)) Z₁ Z₂ u (y r)) := by
  intro F m Q D R Z₁ Z₂ u f eQ hq pr hp U j h n l b₀ a c₀ ha hc
  obtain ⟨y,ub,hub,hpair⟩ := coneSpecialization_basisPair hM hB p E hE κ A b₀
  obtain ⟨y',ub',hub',hpair'⟩ := coneSpecialization_basisPairIndex hW hB q E'' hE'' κ'' A' a
  let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  let Pres' : GlobalTwoTermPresentation W.X hW.1 (DerivedCategory.Q.obj E''.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E''.resolution) _ _ (E''.resolution.d (-1) 0)
      E''.finiteLocallyFreeMinusOne E''.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ'')
  refine ⟨y,ub,y',ub',hub,hpair,hub',hpair',?_⟩
  exact coneSpecialization_inlPairing hM.1 hW.1 Pres Pres' hE.M₁ hE''.M₁
    hE.dualIso₁ hE''.dualIso₁ sq f eQ hq pr hp (U := U) j h b₀ a c₀ ha hc
    y ub hub hpair y' ub' hub' hpair'
end HodgeAtoms.Stack
