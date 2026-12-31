module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_adjust
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.trunc_target
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pot_quotient_epi
public section
open CategoryTheory CochainComplex DerivedCategory
universe w
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CochainComplex
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

-- The sealed sheaf functors hide the zero maps and homotopy cofibres on differential modules.
set_option backward.isDefEq.respectTransparency false in
seal structureSheafCommRing inducedEtaleRingedToposMorphism RelativeDmCotangentPresentation.cotangentObject in
/-- A single global conormal surjection works for every chart comparison
that respects the projection from the untruncated cotangent cone. -/
theorem coneSpecialization_coherentQuotientEpi
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    ∀ (f : (@Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
        (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
          (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1))
        (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
          (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
            (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose)
        (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
      (_ : IsIso (f.f 0)) (_ : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
      (_ : ((Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution ≫
          DerivedCategory.Q.map f) ≫ E''.morphism ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
        (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
          (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
            (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _),

    let Q := DerivedCategory.Q (C := DifferentialStackModules W.X)
    let C := dmConormalModule w.left hM.1 hW.1
    let S := DerivedCategory.singleFunctor (DifferentialStackModules W.X) (-1)
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)
    let d := (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
      (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val
    let cmp₀ := (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution
    ∀ {X Y : CochainComplex (DifferentialStackModules W.X) ℤ}
      (d₀ : X ⟶ Y)
      (η : Q.obj X ≅ (dmStackDerivedPullback w.left hM.1 hW.1).obj
        (E.presentation.cotangentObject hM.1 hB.1))
      (θ : Q.obj Y ≅ E''.presentation.cotangentObject hW.1 hB.1)
      (_ : Q.map d₀ ≫ θ.hom = η.hom ≫ d)
      (ρ : Q.obj (mappingCone d₀) ⟶ S.obj C)
      (_ : Epi (H.map ρ))
      (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → E''.resolution.d i (-1) ≫ g = 0),
      let u := HomologicalComplex.mkHomToSingle g hg
      let e₀ := (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules W.X) (-1)).app P
      let b' := E''.morphism ≫ θ.inv
      let K : CochainComplex (DifferentialStackModules W.X) ℤ := (@Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
        (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
          (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1))
        (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
          (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
            (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose)
        (ComplexShape.up ℤ)).obj E.resolution
      ∃ (ν : StackConormalSurjection w.left N) (m : P ⟶ C) (a' : Q.obj K ⟶ Q.obj X),
        ConormalSurjectionPresents ν («ε».hom ≫ m) ∧ Epi m ∧
        cmp₀ ≫ a' = (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫ η.inv ∧
        Q.map u ≫ e₀.inv ≫ S.map m = b' ≫ Q.map (mappingCone.inr d₀) ≫ ρ ∧
        ∀ {B' : Type*} [Category* B'] [Abelian B'] [HasDerivedCategory B']
          [IsGrothendieckAbelian.{w} B']
          (F : DifferentialStackModules W.X ⥤ B') [F.Additive]
          (G : DerivedCategory (DifferentialStackModules W.X) ⥤ DerivedCategory B')
          [G.CommShift ℤ] [G.IsTriangulated]
          (_ : ∀ (Z : DerivedCategory (DifferentialStackModules W.X)) (n : ℤ), Z.IsLE n → (G.obj Z).IsLE n)
          (ι : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
          {I J : B'} (i : I ⟶ J) (q₁ : J ⟶ F.obj C),
          let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
          let e := ι.app (mappingCone d₀) ≪≫ DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso d₀ F)
          let S := CochainComplex.singleFunctor B' (-1)
          let j := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)
          let z := G.mapIso ((DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules W.X) (-1)).app C) ≪≫
            ι.app ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj C) ≪≫ DerivedCategory.Q.mapIso (j.app C)
          ∀ {A B₁ D}, CoherentConeMap (R.map d₀) (S.map i) A B₁ D →
            ∀ (w' : S.map i ≫ S.map q₁ = 0),
            D ≫ DerivedCategory.Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q₁) w')) =
              e.inv ≫ G.map ρ ≫ z.hom →
            ∀ (u : R.obj K ⟶ S.obj I) (v : R.obj E''.resolution ⟶ S.obj J),
              DerivedCategory.Q.map u = (ι.app K).inv ≫ G.map a' ≫ (ι.app X).hom ≫ A →
              DerivedCategory.Q.map v = (ι.app E''.resolution).inv ≫ G.map b' ≫ (ι.app Y).hom ≫ B₁ →
              ∃ (hg' : ∀ n, (ComplexShape.up ℤ).Rel n (-1) → (R.obj E''.resolution).d n (-1) ≫ F.map g = 0)
                (v' : R.obj E''.resolution ⟶ S.obj J), Nonempty (Homotopy v' v) ∧ R.map f ≫ v' = u ≫ S.map i ∧
                v' ≫ S.map q₁ = HomologicalComplex.mkHomToSingle (F.map g) hg' ≫ S.map (F.map m) := by
  intro f g zero hf hs hw Q C S H d cmp₀ X Y d₀ η θ hd ρ hρ hg u e₀ b' K
  obtain ⟨Y',d',θ',c,ρ',hc,he,hρ',hp,hi⟩ := coneSpecialization_truncTarget d₀ θ ρ hρ
  let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app (E''.presentation.cotangentObject hW.1 hB.1)
  let t := θ.hom ≫ π ≫ θ'.inv
  have hd' : Q.map d' ≫ θ'.hom = η.hom ≫ d ≫ π := by
    have h : Q.map d₀ ≫ t = 𝟙 _ ≫ Q.map d' := hc.comm
    rw [Category.id_comp] at h
    rw [← h]
    unfold t
    rw [Category.assoc,Category.assoc,Category.assoc π,Iso.inv_hom_id,Category.comp_id,← Category.assoc,hd,Category.assoc]
  obtain ⟨ν,m,a',c',ww,sur,epi,ha,hm,eq,eq'⟩ :=
    coneSpecialization_potQuotientEpi hW hM hB w p q closed e E hE E'' hE'' N hN P «ε»
      f g zero hf hs hw d' η θ' hd' ρ' hρ' hg
  have hb : (E''.morphism ≫ π) ≫ θ'.inv = b' ≫ t := by
    unfold b' t
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  rw [hb] at hm eq'
  refine ⟨ν,m,a',sur,epi,ha,?_,?_⟩
  · have hv : Q.map (mappingCone.inr d₀) ≫ c = t ≫ Q.map (mappingCone.inr d') := hc.inr
    rw [eq',Category.assoc,← Category.assoc t,← hv,Category.assoc (Q.map _),he]
  · have := E.boundedAbove
    have : K.IsStrictlyLE 0 := by
      unfold K
      infer_instance
    intro B' _ _ _ _ F _ G _ _ hG ι I J i q₁
    exact coneSpecialization_chartAdjust F G hG ι hc he f g hg ww m hm eq i q₁
end HodgeAtoms
