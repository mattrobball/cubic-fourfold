module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_geometry
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_quotient_epi
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.global_model
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open scoped AlgebraicGeometry


open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor.CoGrothendieck
universe w
seal RelativeDmCotangentPresentation.cotangentObject in
/-- A cotangent cone model and one signed conormal quotient with coherent lifts on all charts. -/
theorem coneSpecialization_globalFrameData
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
    let cmp₀ := (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution
    let w₀ : W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := w.left
    let p₀ : M.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := p.left
    let q₀ : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := q.left
    let ecell : w₀ ≫ p₀ ≅ q₀ := (e ≪≫ ρ_ q₀)
    ∀ {goal : Prop}, (∀ (Bc : RelativeDmCotangentPresentation q₀)
    (mc : RelativeDmCotangentPresentationMap E.presentation Bc w₀ (𝟙 B.X.toSchPseudofunctor) (ecell ≪≫ (ρ_ q₀).symm))
    (cartc : IsTwoCartesian (A := schemeStack Bc.source.U) (B := W.X) (C := schemeStack E.presentation.source.U)
      (D := M.X) Bc.source.map (schemeStackMap mc.sourceMap) w₀ E.presentation.source.map)
      (hBase : Bc.base = E.presentation.base)
    (_hmc : mc.baseMap = eqToHom (congrArg SmoothAtlas.U hBase))
    (_hec :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 E.presentation.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id E.presentation.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj E.presentation.base.U)
    let ep := Bicategory.whiskerRightIso u₀ E.presentation.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack E.presentation.base.U).toSchPseudofunctor) (b := B.X.toSchPseudofunctor) E.presentation.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack E.presentation.base.U).toSchPseudofunctor) (b := B.X.toSchPseudofunctor) E.presentation.base.map).symm
    HEq mc.baseComm ep)
    (X₀ Y₀ : CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))) ℤ)
    (d₀ : X₀ ⟶ Y₀) (ηW : Q.obj X₀ ≅ (dmStackDerivedPullback w₀ hM.1 hW.1).obj (E.presentation.cotangentObject hM.1 hB.1))
    (yc : Q.obj Y₀ ≅ Bc.cotangentObject hW.1 hB.1),
    let Ic : RelativeDmCotangentPresentation w₀ := ⟨E.presentation.source,Bc.source,mc.sourceMap,mc.sourceComm,
      etaleCover_of_closedCartesian w₀ closed E.presentation.source.map Bc.source.map (schemeStackMap mc.sourceMap) mc.sourceComm cartc⟩
    ∀ (πc : Q.obj (mappingCone d₀) ⟶ Ic.cotangentObject hW.1 hM.1.isAlgebraicStack),
    RelativeDmCotangentPresentationMap.ConeModel (U := W.X) (M := M.X) (S := B.X) (p := p₀) (q := q₀) hW.1 hM.1 hB.1 w₀ closed ecell E.presentation Bc mc cartc d₀ ηW yc πc →
    let α := (inducedEtaleRingedToposMorphism w₀ hM.1 hW.1).structureMap
    let SS := DerivedCategory.singleFunctor (DifferentialStackModules W.X) (-1)
    ∀ (bc : Ic.cotangentObject hW.1 hM.1.isAlgebraicStack ⟶ SS.obj (dmConormalModule w₀ hM.1 hW.1))
      (ec : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} α)) ≅
        ((DerivedCategory.singleFunctor (DifferentialStackModules W.X) 0).obj
          (cotangentKernelInQuotientRing.{1} α))⟦(1 : ℤ)⟧),
      IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)).map bc) →
      isCotangentConormalTruncation.{1} α ec →
      bc ≫ SS.map (eqToHom (dmConormalModule_def w₀ hM.1 hW.1)) =
        (dmCotangentPresentationIso hW.1 hM.1 w₀ Ic).inv ≫
          eqToHom (dmEtaleCotangentComplex_eq w₀ hW.1 hM.1) ≫ conormalTruncationMap ec →
    let θ := yc ≪≫ dmCotangentIdentitySquareIso hW.1 hB.1 q₀ Bc E''.presentation
    let ρ := πc ≫ bc
    let eps := «ε» ≪≫ (⟨-𝟙 P, -𝟙 P, by simp, by simp⟩ : P ≅ P)
    let b' := E''.morphism ≫ θ.inv
    let K : CochainComplex (DifferentialStackModules W.X) ℤ := (@Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
        (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
          (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1))
        (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
          (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
            (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose)
        (ComplexShape.up ℤ)).obj E.resolution
    ∀ (ν : StackConormalSurjection w.left N) (m : P ⟶ C) (a' : Q.obj K ⟶ Q.obj X₀),
        ConormalSurjectionPresents ν (eps.hom ≫ m) → Epi m →
        cmp₀ ≫ a' = (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫ ηW.inv →
        (∀ {B' : Type*} [Category* B'] [Abelian B'] [HasDerivedCategory B']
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
              DerivedCategory.Q.map u = (ι.app K).inv ≫ G.map a' ≫ (ι.app X₀).hom ≫ A →
              DerivedCategory.Q.map v = (ι.app E''.resolution).inv ≫ G.map b' ≫ (ι.app Y₀).hom ≫ B₁ →
              ∃ (hg' : ∀ n, (ComplexShape.up ℤ).Rel n (-1) → (R.obj E''.resolution).d n (-1) ≫ F.map g = 0)
                (v' : R.obj E''.resolution ⟶ S.obj J), Nonempty (Homotopy v' v) ∧ R.map f ≫ v' = u ≫ S.map i ∧
                v' ≫ S.map q₁ = HomologicalComplex.mkHomToSingle (F.map g) hg' ≫ S.map (F.map m)) → goal) → goal := by
  intro f g zero iso ses compat Q C cmp₀ w₀ p₀ q₀ ecell goal useData
  refine (coneSpecialization_globalModel hW.1 hM.1 hB.1 w.left closed e E.presentation E''.presentation).elim fun Bc zz =>
    zz.elim fun mc zz => zz.elim fun cartc zz => zz.elim fun hBc zz =>
    zz.elim fun hmc zz => zz.elim fun hec zz => zz.elim fun X₀ zz =>
    zz.elim fun Y₀ zz => zz.elim fun d₀ zz => zz.elim fun ηW zz =>
    zz.elim fun yc zz => zz.elim fun hdc zz => zz.elim fun hd₀ zz =>
    zz.elim fun πc zz => zz.elim fun model zz => zz.elim fun hπc hrc => ?_
  let θW := yc ≪≫ dmCotangentIdentitySquareIso hW.1 hB.1 q.left Bc E''.presentation
  let cov := etaleCover_of_closedCartesian w.left closed E.presentation.source.map Bc.source.map
    (schemeStackMap mc.sourceMap) mc.sourceComm cartc
  let Ic : RelativeDmCotangentPresentation w.left :=
    ⟨E.presentation.source,Bc.source,mc.sourceMap,mc.sourceComm,cov⟩
  refine (coneSpecialization_conormalMap hW.1 hM.1 w.left closed Ic).elim fun bc zz =>
    zz.elim fun ec zz => zz.elim fun ibc zz => zz.elim fun hec₀ hbc₀ => ?_
  let ρ := πc ≫ bc
  have hρ : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)).map ρ) := by
    have compose {C D : Type 2} [Category.{1} C] [Category.{1} D] (H : C ⥤ D) {X Y Z : C}
        (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Epi (H.map f)) (hg : IsIso (H.map g)) :
        Epi (H.map (f ≫ g)) := by rw [H.map_comp]; infer_instance
    exact compose (DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)) πc bc hπc ibc
  -- Unfold the module category to obtain the zero morphism into P.
  set_option backward.isDefEq.respectTransparency false in
  have hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → E''.resolution.d i (-1) ≫ g = 0 := by
    intro i hi
    have h := E''.boundedBelow
    exact (E''.resolution.isZero_of_isStrictlyGE (-1) i (by change i + 1 = (-1 : ℤ) at hi; omega)).eq_of_src _ _
  let eps := «ε» ≪≫ (⟨-𝟙 P, -𝟙 P, by simp, by simp⟩ : P ≅ P)
  refine (coneSpecialization_coherentQuotientEpi hW hM hB w p q closed e E hE E'' hE'' N hN P eps
      f g zero iso ses compat d₀ ηW θW hd₀ ρ hρ hg).elim fun ν zz =>
    zz.elim fun l zz => zz.elim fun aQ zz => zz.elim fun sur zz =>
    zz.elim fun hel zz => zz.elim fun aCmp zz => zz.elim fun hl adj => ?_
  exact useData Bc mc cartc hBc hmc hec X₀ Y₀ d₀ ηW yc πc model bc ec ibc hec₀ hbc₀ ν l aQ sur hel aCmp adj
end HodgeAtoms
