module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_identity_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_chart_square_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option cleanup.letToHave false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- Restrict a representative to a smaller chart of the same morphism. -/
theorem coneSpecialization_frameShrinkRepresentative (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p}
    (sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W W') :
  let g := 𝟙 X.toSchPseudofunctor
  let u := Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫
    Sheaf.modulePullbackIdIso (structureSheafCommRing X.toSchPseudofunctor)
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let R₂ := structureSheafCommRing X.toSchPseudofunctor
  let Z₂ := (normalSheafChartEtaleObject W').object
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP₂ : IsDeligneMumford (schemeStack W'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let RU₂ := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η₂ : Sheaf.RingedToposMorphism R₂ RU₂ := inducedEtaleRingedToposMorphism W'.toSource hX hU₂
  let pull₂ : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R₂ RU₂ η₂
  let D₂ := dmStackDerivedPullback W'.toSource hX hU₂
  letI : pull₂.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₂ RU₂ η₂).choose
  let G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  let T := inducedEtaleRingedToposMorphism g hX hX
  let cmp := (Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso g W'.toSource hX hX hU₂) ≪≫
      Sheaf.modulePullbackCompIso.{1} T η₂).symm ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hU₂ sq.c₁) ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso W.toSource (schemeStackMap sq.h) hX hU hU₂) ≪≫
    Sheaf.modulePullbackCompIso.{1} η G
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (M₂ : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M₂)
    (I₂ : RelativeDmCotangentPresentation (schemeStackMap W'.i))
    (closed₂ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I₂.cotangentObject hU₂ hP₂.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M₂)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M)
    (c : H.obj M ⟶ M₂)
    (a : (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor from schemeStackMap sq.h) ≫
        (show (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap W.i) ≅
      (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W'.P).toSchPseudofunctor from schemeStackMap W'.i) ≫
        (show (schemeStack W'.P).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap sq.r)),
    (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack (schemeStackMap W.i)
      (schemeStackMap W'.i) (schemeStackMap sq.h) (schemeStackMap sq.r) a I I₂).val ≫ conormalTruncationMap closed₂ =
    (dmStackDerivedPullback (schemeStackMap sq.h) hU hU₂).map (conormalTruncationMap closed) ≫
      ringedToposSinglePullbackComparison G (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map c →
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ m) ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) →
    RepresentsInDegree pull₂ D₂ (Sheaf.ringedToposPullbackCochainComparison R₂ RU₂ η₂) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M₂
      (D₂.map (P.iso.hom ≫ m) ≫ (RelativeDmCotangentDescent hX hU₂ hS hP₂.isAlgebraicStack p (schemeStackMap W'.i)
        W'.toSource W'.toTarget W'.overTarget.symm A I₂).val ≫ conormalTruncationMap closed₂)
      (pull₂.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ pull₂.map (u.inv.app P.neg) ≫ cmp.hom.app P.neg ≫ H.map γ ≫ c) := by
  refine fun M _ I closed M₂ _ I₂ closed₂ γ c a ht hr => ?_
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let hU₂ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP₂ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let δ := (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap W.i)
    W.toSource W.toTarget W.overTarget.symm A I).val
  let g := 𝟙 X.toSchPseudofunctor
  let i := 𝟙 S.toSchPseudofunctor
  let e := Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm
  let e₀ := (RelativeDmCotangentDescent hX hX hS hS p p g i e A A).val
  let δ₂ := (RelativeDmCotangentDescent hX hU₂ hS hP₂.isAlgebraicStack p (schemeStackMap W'.i)
      W'.toSource W'.toTarget W'.overTarget.symm A I₂).val
  let d := (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack
    (schemeStackMap W.i) (schemeStackMap W'.i) (schemeStackMap sq.h) (schemeStackMap sq.r) a I I₂).val
  have hδ := sq.cotangentDescent_comp hX hX hS hS hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack A A I I₂ a
  have hid : e₀ = (dmDerivedPullbackIdentityIso X hX).hom.app (A.cotangentObject hX hS) :=
    (relativeDmCotangent_pasting hX hX hX hS hS hS g i g i e e A A A).1
  dsimp only [e₀, g, i, e] at hid
  rw [hid] at hδ
  exact coneSpecialization_frameIdentityTransport
    (X := X) (Y := schemeStack W.U) (Z := schemeStack W'.U)
    W.toSource (schemeStackMap sq.h) W'.toSource hX hU hU₂ sq.c₁ (-1)
    (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide))
    (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom
    (P := A.cotangentObject hX hS)
    (M := M) (M' := M₂) (E := I.cotangentObject hU hP.isAlgebraicStack)
    (E' := I₂.cotangentObject hU₂ hP₂.isAlgebraicStack)
    (P.iso.hom ≫ m) δ δ₂ d (conormalTruncationMap closed) (conormalTruncationMap closed₂) c hδ ht γ hr

end HodgeAtoms.Stack
