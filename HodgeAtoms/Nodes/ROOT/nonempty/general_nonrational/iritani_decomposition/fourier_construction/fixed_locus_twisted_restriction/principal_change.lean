module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_frame
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- For normalized closed ends with the identity comparison on each
conormal kernel, the derived base change map carries the first frame
to the restricted multiple of the second frame. -/
theorem bigJFixed_principal_change {R R' : Type} [CommRing R] [CommRing R']
    (t : R) (t' u : R') (φ : R →+* R') (hφ : φ t = u * t')
    {U U' : Scheme.{0}} (i : U ⟶ Spec (.of R)) (i' : U' ⟶ Spec (.of R')) (h : U' ⟶ U) :
    let P := Spec (.of R)
    let P' := Spec (.of R')
    let r := Spec.map (CommRingCat.ofHom φ)
    let V := IdAt U
    let V' := IdAt U'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP' hU'
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hU hU'
    let B := (gi.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V)
    let B' := (gi'.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P').toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P' ⊤)))).obj.obj (op V')
    let z := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom
      (ULift.up ((Scheme.ΓSpecIso (.of R)).inv t))
    let z' := fun a : R' =>
      show (structureSheafCommRing (schemeStack P').toSchPseudofunctor).obj.obj
        (op (OpenAt P' ⊤)) from
      ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P')).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P'.Opens)))).hom
        (ULift.up ((Scheme.ΓSpecIso (.of R')).inv a))
    let D := DifferentialStackModules (schemeStack U)
    let D' := DifferentialStackModules (schemeStack U')
    let Q := comparisonIdeal i
    let Q' := comparisonIdeal i'
    let τ := DerivedCategory.TStructure.t (C := D)
    let τ' := DerivedCategory.TStructure.t (C := D')
    let S := DerivedCategory.singleFunctor D 0
    let S' := DerivedCategory.singleFunctor D' 0
    let F := Sheaf.modulePullback.{1} _ _ gh
    letI := Sheaf.modulePullbackMonoidal _ _ gh
    ∀ (I : RelativeDmCotangentPresentation (schemeStackMap i))
      (I' : RelativeDmCotangentPresentation (schemeStackMap i'))
    (γ : (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from schemeStackMap h) ≫
        (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap i) ≅
      (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor from schemeStackMap i') ≫
        (show (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap r))
      (closed : (τ.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅ (S.obj Q)⟦(1 : ℤ)⟧)
      (closed' : (τ'.truncGE (-1)).obj (I'.cotangentObject hU' hP'.isAlgebraicStack) ≅ (S'.obj Q')⟦(1 : ℤ)⟧)
      (e : (τ.truncGE (-1)).obj (DerivedCategory.Q.obj
        (cotangentCochainComplexOfSheafMap.{1} gi.structureMap)) ≅ (S.obj Q)⟦(1 : ℤ)⟧)
      (e' : (τ'.truncGE (-1)).obj (DerivedCategory.Q.obj
        (cotangentCochainComplexOfSheafMap.{1} gi'.structureMap)) ≅ (S'.obj Q')⟦(1 : ℤ)⟧),
      isCotangentConormalTruncation.{1} gi.structureMap e →
      isCotangentConormalTruncation.{1} gi'.structureMap e' →
      closed.hom = (τ.truncGE (-1)).map (schemeCotangentPresentationIso i I).inv ≫
        e.hom ≫ (S.map (𝟙 Q))⟦(1 : ℤ)⟧' →
      closed'.hom = (τ'.truncGE (-1)).map (schemeCotangentPresentationIso i' I').inv ≫
        e'.hom ≫ (S'.map (𝟙 Q'))⟦(1 : ℤ)⟧' →
      ∀ (b : B) (b' : B') (f : 𝟙_ D ≅ Q) (f' : 𝟙_ D' ≅ Q')
      (s : (cotangentKernelInSourceRing.{1} gi.structureMap).val.obj (op V))
      (s' : (cotangentKernelInSourceRing.{1} gi'.structureMap).val.obj (op V')),
      cotangentKernelSectionValue gi.structureMap s =
        cotangentPulledBackRingSections gi.geometric (𝟙 _) b z →
      cotangentKernelSectionValue gi'.structureMap s' =
        cotangentPulledBackRingSections gi'.geometric (𝟙 _) b' (z' t') →
      f.hom.val.app (op V) (1 : (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj (op V)) =
        cotangentKernelSectionClass gi.structureMap s →
      f'.hom.val.app (op V') (1 : (structureSheafCommRing (schemeStack U').toSchPseudofunctor).obj.obj (op V')) =
        cotangentKernelSectionClass gi'.structureMap s' →
      ∃ (c : F.obj Q ⟶ Q') (d : 𝟙_ D' ⟶ 𝟙_ D'),
        (RelativeDmCotangentDescent hU hU' hP.isAlgebraicStack hP'.isAlgebraicStack
          (schemeStackMap i) (schemeStackMap i') (schemeStackMap h) (schemeStackMap r) γ I I').val ≫
          conormalTruncationMap closed' =
          (dmStackDerivedPullback (schemeStackMap h) hU hU').map (conormalTruncationMap closed) ≫
            ringedToposSinglePullbackComparison gh (-1) Q ≫ (DerivedCategory.singleFunctor D' (-1)).map c ∧
        (Functor.Monoidal.εIso F).hom ≫ F.map f.hom ≫ c = d ≫ f'.hom ∧
        d.val.app (op V') (1 : (structureSheafCommRing (schemeStack U').toSchPseudofunctor).obj.obj (op V')) =
          gi'.structureMap.hom.app (op V')
            (cotangentPulledBackRingSections gi'.geometric (𝟙 _) b' (z' u)) := by
  intro P P' r V V' hP hU hP' hU' gi gi' gh B B' z z' D D' Q Q' τ τ' S S' F
    I I' γ closed closed' e e' he he' hcl hcl' b b' f f' s s' hs hs' hf hf'
  let er := (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
    (schemeStackMap h) hP hU hU')).trans ((etaleRingedToposTwoCellIso hP hU' γ).trans
    (etaleRingedToposCompositionIso (schemeStackMap r) (schemeStackMap i') hP hP' hU'))
  obtain ⟨p, s₁, hv, _, hc⟩ := bigJFixed_principal_transport t t' u φ hφ i i' h er b b' s s' hs hs'
  obtain ⟨c, hsec, hd⟩ := exists_conormalEnd_baseChange_kernel
    (i := i) (i' := i') (h := h) (r := r) hU hU' hP.isAlgebraicStack hP'.isAlgebraicStack
    I I' γ closed closed' (Iso.refl Q) (Iso.refl Q') e e' he he' hcl hcl'
  have hm := (hsec V V' p s s₁ hv).trans hc
  let a := gi'.structureMap.hom.app (op V')
    (cotangentPulledBackRingSections gi'.geometric (𝟙 _) b' (z' u))
  obtain ⟨d, hcomp, hd1⟩ := bigJFixed_point_frame gh p f f' c a (by
    rw [hf, hf']
    exact hm)
  refine ⟨c, d, ?_, hcomp, hd1⟩
  have heq : F.map (𝟙 Q) ≫ c ≫ 𝟙 Q' = c := by
    exact (congrArg (fun l => l ≫ c ≫ 𝟙 Q') (F.map_id Q)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  exact hd.trans (congrArg (fun l =>
    (dmStackDerivedPullback (schemeStackMap h) hU hU').map (conormalTruncationMap closed) ≫
      ringedToposSinglePullbackComparison gh (-1) Q ≫ (DerivedCategory.singleFunctor D' (-1)).map l) heq)

end HodgeAtoms
