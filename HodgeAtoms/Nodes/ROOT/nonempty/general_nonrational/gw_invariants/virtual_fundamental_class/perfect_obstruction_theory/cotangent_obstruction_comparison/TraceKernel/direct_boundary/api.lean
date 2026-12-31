module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pasted_boundary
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
/-- After factoring through inverse image, the direct cotangent class
is the negative boundary of the same extension split by the local lifts. -/
theorem traceKernel_direct_boundary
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
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf O₀))]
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
    let a' := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ Q.algebraMap
    ∀ (p : RingedToposMorphism O₀ S) (g : RingedToposMorphism O₀ B)
      (σ : RingedToposMorphism.Iso p (g.comp F))
      (l : (ringedInverseImage p.geometric).obj R ⟶ Q.extension)
      (c : (ringedInverseImage g.geometric).obj R ⟶ A)
      (_ : l = (RingedToposMorphism.inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app R ≫
        (RingedToposMorphism.inverseImageCompositionComparison g.geometric F.geometric).hom.app R ≫
        (ringedInverseImage F.geometric).map c ≫ a')
      (hg : (ringedInverseImage g.geometric).map ψ ≫ g.structureMap = c ≫ a)
      (hp : (ringedInverseImage p.geometric).map ψ ≫ p.structureMap = l ≫ Q.reduction),
    let Ω := (sheafDifferentialPair ψ).1
    let V := (modulePullback O₀ S p).obj Ω
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ).choose
    let e := (modulePullbackTwoIso σ).app Ω ≪≫ (modulePullbackCompIso g F).app Ω
    ∀ (η : (modulePullback O₀ B g).obj Ω ≅ (sheafDifferentialPair a).1),
      (ringedToposTotalLeftPullback O₀ B g).map α ≫ ringedToposSinglePullbackComparison g 0 Ω ≫
        (DerivedCategory.singleFunctor _ 0).map η.hom =
        ringedToposCotangentMap ψ a g c hg ≫
          DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose →
    let eV := (W.mapIso η).symm ≪≫ e.symm
      ∃ (U : SheafOfModules.{u+1} (ringCatSheaf S))
        (i' : M ⟶ U) (q : U ⟶ V) (h₁ : i' ≫ q = 0)
        (hD : (ShortComplex.mk i' q h₁).ShortExact),
      ringedToposCotangentMap ψ Q.reduction p l hp ≫ conormalTruncationMap e' ≫
        (DerivedCategory.singleFunctor _ (-1)).map θ' =
        -(((ringedToposTotalLeftPullback O₀ S p).map α ≫ ringedToposSinglePullbackComparison p 0 Ω) ≫
          hD.singleδ ≫ ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) ∧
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
  refine fun {S} u₀ hB hS {M} Q E h hinc ha hr {e'} he' θ' ht' p g σ l c hl hg hp η hη => ?_
  let := hB
  let := hS
  let F := ringedToposMorphismOfRingMap u₀
  let Ω := (sheafDifferentialPair ψ).1
  let e := (modulePullbackTwoIso σ).app Ω ≪≫ (modulePullbackCompIso g F).app Ω
  let eV := ((modulePullback _ _ F).mapIso η).symm ≪≫ e.symm
  have hpres := traceKernel_projected_realization f ψ hflat hz u₀ Q E h hinc ha hr he' θ' ht' eV
  refine hpres.elim fun hc h => h.elim fun U h => h.elim fun i' h =>
    h.elim fun q h => h.elim fun h₁ h => h.elim fun hD h =>
    ⟨U,i',q,h₁,hD,?_,h.2⟩
  refine traceKernel_pasted_boundary g F p σ ψ _ _ Q.reduction E.algebraMap_reduction
    c _ l hl hg hc hp η hη (Iso.refl _) _ _ ?_
  simp only [Iso.refl_inv, Iso.trans_hom, Iso.refl_hom, Functor.mapIso_hom,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
    F]
  erw [Category.comp_id]
  have hx := h.1
  simp only [Category.assoc, F, eV, e, Ω, Iso.trans_hom] at hx
  exact hx

end HodgeAtoms.Stack
