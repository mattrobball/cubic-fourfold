module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_presentation.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe u v w z

open Stacks.Deformation

open Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.Deformation.AlgebraExtension
open Stacks.SheafOfModules (presentation presentationConormalSequence)

open Stacks.Sheaves.ToposPushforward (commRingImageAdjunction)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A projection of algebra extensions realizes the signed boundary
and the local algebra sections on the same short exact sequence. -/
theorem traceKernel_projected_realization
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasWeakSheafify J CommRingCat.{u+1}] [J.WEqualsLocallyBijective CommRingCat.{u+1}]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [J.HasSheafCompose (forget AddCommGrpCat.{u+1})] [J.HasSheafCompose (forget RingCat.{u+1})]
    [J.HasSheafCompose (forget CommRingCat.{u+1})]
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasWeakSheafify K CommRingCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget AddCommGrpCat.{u+1})] [K.HasSheafCompose (forget RingCat.{u+1})]
    (f : Stacks.MorphismOfTopoi (Sheaf J (Type (u+1))) (Sheaf K (Type (u+1))))
    {R O₀ : Sheaf K CommRingCat.{u+1}} (ψ : R ⟶ O₀)
    (hflat : _root_.Flat.{u+1} O₀ (sheafDifferentialPair ψ).1)
    (hz : IsZero ((Stacks.SheafOfModules.naiveCotangentComplex.{u+1,u+1,u+1,u+1} K R O₀ ψ).homology (-1))) :
    let A := f.inverseImageRing.obj R
    let B := f.inverseImageRing.obj O₀
    let a := f.inverseImageRing.map ψ
    ∀ {S : Sheaf J CommRingCat.{u+1}} (u₀ : B ⟶ S)
      [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
      [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
      {M : SheafOfModules.{u+1} (ringCatSheaf S)} (Q : AlgebraExtension (a ≫ u₀) M),
    let G := (SheafOfModules.restrictScalars ((sheafCompose J (forget₂ CommRingCat RingCat)).map u₀)).obj M
    ∀ (E : AlgebraExtension a G) (h : E.extension ⟶ Q.extension)
      (_ : ∀ (U : Cᵒᵖ) (m : M.val.obj U), h.hom.app U (E.incl (U := U) m) = Q.incl m)
      (_ : E.algebraMap ≫ h = Q.algebraMap) (_ : h ≫ Q.reduction = E.reduction ≫ u₀)
      {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap Q.reduction)) ≅
        ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing Q.reduction))⟦(1 : ℤ)⟧}
      (_ : isCotangentConormalTruncation Q.reduction e')
      (θ' : cotangentKernelInQuotientRing Q.reduction ⟶ M)
      (_ : ∀ (V : C) (s : (cotangentKernelInSourceRing Q.reduction).val.obj (op V)),
        Q.incl (U := op V) (θ'.val.app (op V) (cotangentKernelSectionClass Q.reduction s)) =
          cotangentKernelSectionValue Q.reduction s),
    let F := ringedToposMorphismOfRingMap u₀
    let W := modulePullback B S F
    let P := ringedToposTotalLeftPullback B S F
    let r := E.reduction
    let φ := E.algebraMap ≫ r
    let a' := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ Q.algebraMap
    ∀ {V : SheafOfModules.{u+1} (ringCatSheaf S)} (eV : W.obj (sheafDifferentialPair a).1 ≅ V),
    ∃ hc : (ringedInverseImage F.geometric).map φ ≫ F.structureMap = a' ≫ Q.reduction,
    let y := ringedToposCotangentMap φ Q.reduction F a' hc ≫ conormalTruncationMap e'
      ∃ (U : SheafOfModules.{u+1} (ringCatSheaf S))
        (i' : M ⟶ U) (q : U ⟶ V) (h₁ : i' ≫ q = 0)
        (hD : (ShortComplex.mk i' q h₁).ShortExact),
      let d := DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap
        E.algebraMap_reduction)) ≫
        DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose
      y ≫ (DerivedCategory.singleFunctor _ (-1)).map θ' =
          -((P.map d ≫ ringedToposSinglePullbackComparison F 0 (sheafDifferentialPair a).1 ≫
              (DerivedCategory.singleFunctor _ 0).map eV.hom) ≫ hD.singleδ ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) ∧
    ∃ (e₀ : ∀ L : Cᵒᵖ, (sheafDifferentialPair a).1.val.obj L →+ V.val.obj L)
      (w₀ : ∀ L : Cᵒᵖ, G.val.obj L →+ M.val.obj L),
      (∀ L x, (((modulePullbackDirectImageAdjunction B S F).homEquiv _ _ eV.hom).val.app L).hom x = e₀ L x) ∧
      (∀ (L : Cᵒᵖ) (m : M.val.obj L), w₀ L m = m) ∧
    ∃ D : ∀ L : Cᵒᵖ, E.extension.obj.obj L → U.val.obj L,
      ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{u+1}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})],
    let F := J.overPullback CommRingCat.{u+1} V₀
    ∀ (s : F.obj B ⟶ F.obj E.extension),
    s ≫ F.map E.reduction = 𝟙 _ → F.map a ≫ s = F.map E.algebraMap →
    ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
      ∀ (T : (Over V₀)ᵒᵖ) (x : B.obj.obj ((Over.forget V₀).op.obj T)),
        let L := (Over.forget V₀).op.obj T
        (t.val.app T).hom (e₀ L
          ((sheafDifferentialPair a).2.d x)) = D L (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj L) (m : G.val.obj L),
          @Sub.sub (E.extension.obj.obj L) _ y (s.hom.app T x) = E.incl m →
          D L y - D L (s.hom.app T x) =
            (i'.val.app L).hom (w₀ L m) := by
  refine fun {S} u₀ hB hS {M} Q E h hinc ha hr {e'} he' θ' ht' {V} eV => ?_
  let := hB
  let := hS
  have hpres := traceKernel_projected_presentation f ψ hflat hz u₀ Q E h hinc ha hr he' θ' ht' eV
  refine hpres.elim fun hc h => h.elim fun w hw => hw.2.elim fun X h =>
    h.elim fun i h => h.elim fun π h => h.elim fun D h =>
    h.2.elim fun U hu => hu.elim fun b' hu => hu.elim fun i' hu => hu.elim fun q hu =>
    hu.elim fun h₁ hu => hu.elim fun hD hu => ⟨hc,U,i',q,h₁,hD,hu.2.2,?_⟩
  have hs := traceKernel_projected_sections E i π D h.1 u₀ b' i' q eV w hu.1.w hu.2.1
  exact hs.elim fun e₀ h => h.elim fun w₀ h =>
    ⟨e₀,w₀,h.1,fun L m => (h.2.1 L m).symm.trans (hw.1 L m),h.2.2⟩

end HodgeAtoms.Stack
