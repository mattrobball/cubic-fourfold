module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_projected_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_splittings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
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
/-- Changing the quotient presentation on either side of a pullback
comparison by mutually inverse maps leaves the augmentation unchanged. -/
theorem traceKernel_cancel_quotient
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {B S : Sheaf J CommRingCat.{u}} (F : RingedToposMorphism B S)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    {X Y : DerivedCategory (SheafOfModules.{u} (ringCatSheaf B))}
    {N T : SheafOfModules.{u} (ringCatSheaf B)} {V : SheafOfModules.{u} (ringCatSheaf S)}
    (a : X ⟶ Y) (b : Y ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (v : T ≅ N) (eV : (modulePullback B S F).obj N ≅ V) :
    let P := ringedToposTotalLeftPullback B S F
    let W := modulePullback B S F
    P.map (a ≫ b ≫ (DerivedCategory.singleFunctor _ 0).map v.inv) ≫
      ringedToposSinglePullbackComparison F 0 T ≫
      (DerivedCategory.singleFunctor _ 0).map (W.mapIso v ≪≫ eV).hom =
    P.map (a ≫ b) ≫ ringedToposSinglePullbackComparison F 0 N ≫
      (DerivedCategory.singleFunctor _ 0).map eV.hom := by
  intro P W
  dsimp only [P, W, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _ (ringedToposSinglePullbackComparison F 0 _) _,
    ringedToposSinglePullbackComparison_naturality, Category.assoc,
    ← Category.assoc _ ((DerivedCategory.singleFunctor _ 0).map ((modulePullback B S F).map v.hom)) _,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The projected boundary has a presentation-independent quotient and
admits local splittings on the inverse-image site with prescribed differences. -/
theorem traceKernel_square_presentation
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
    ∀ {G : SheafOfModules.{u+1} (ringCatSheaf B)}
      (E : AlgebraExtension a G)
      [hD : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))],
    let sq := traceKernel_extension_squareZero E.reduction E.squareZero
    let _ : HasDerivedCategory.{u+1} (targetModules.{u+1,u+1,u+1} J B) := hD
    let g := E.algebraMap
    let r := E.reduction
    let φ := g ≫ r
    ∀ (H : RingedToposMorphism B B) (η : RingedToposMorphism.Iso H (RingedToposMorphism.id B)),
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose_spec.2
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose_spec.2
    let l := RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageIdentityComparison J
    let k := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)
    let t := (totalPullbackTwoMorphismComparison η).app k ≪≫
      (totalPullbackIdentityComparison B).app k
    ∀ (p : (ringedInverseImage H.geometric).obj A ⟶ E.extension)
      (hp : (ringedInverseImage H.geometric).map φ ≫ H.structureMap = p ≫ r)
      (_hg : l.inv.app A ≫ p = g),
    let e := cotangentSquareZeroQuotientTruncation r E.locallySurjective sq
      ∀ {S : Sheaf J CommRingCat.{u+1}}
        [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
        (F : RingedToposMorphism B S),
      let W := modulePullback B S F
      let P := ringedToposTotalLeftPullback B S F
      ∀ {M L V : SheafOfModules.{u+1} (ringCatSheaf S)}
        (θ' : L ⟶ M) (c : W.obj (cotangentKernelInQuotientRing r) ⟶ L)
        (w : G ⟶ (moduleDirectImage F).obj M)
        (eV : W.obj (sheafDifferentialPair a).1 ≅ V),
        (∀ (θ : cotangentKernelInQuotientRing r ⟶ G),
        (∀ (V : C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
          E.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass r s)) =
            cotangentKernelSectionValue r s) →
        (modulePullbackDirectImageAdjunction B S F).homEquiv _ _ (c ≫ θ') = θ ≫ w) →
      let j := ((modulePullbackDirectImageAdjunction B S F).homEquiv _ M).symm w
      let x := t.inv ≫ ringedToposCotangentMap φ r H p hp ≫ conormalTruncationMap e
      ∀ (y : P.obj k ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L),
        y = P.map x ≫ ringedToposSinglePullbackComparison F (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c →
      ∃ (X : SheafOfModules.{u+1} (ringCatSheaf B))
        (i : G ⟶ X) (π : X ⟶ (sheafDifferentialPair a).1)
        (D : ∀ L : Cᵒᵖ, E.extension.obj.obj L → X.val.obj L),
      (∀ (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u+1}]
        [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
        [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})],
    let F := J.overPullback CommRingCat.{u+1} V
    ∀ (s : F.obj B ⟶ F.obj E.extension),
    s ≫ F.map E.reduction = 𝟙 _ → F.map a ≫ s = F.map E.algebraMap →
    ∃ l : (sheafDifferentialPair a).1.over V ⟶ X.over V,
      l ≫ π.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : B.obj.obj ((Over.forget V).op.obj T)),
        let L := (Over.forget V).op.obj T
        l.val.app T ((sheafDifferentialPair a).2.d x) = D L (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj L) (m : G.val.obj L),
          @Sub.sub (E.extension.obj.obj L) _ y (s.hom.app T x) = E.incl m →
          D L y - D L (s.hom.app T x) = i.val.app L m) ∧
      ∃ (U : SheafOfModules.{u+1} (ringCatSheaf S)) (b' : W.obj X ⟶ U)
        (i' : M ⟶ U) (q : U ⟶ V) (h₁ : i' ≫ q = 0)
        (hD : (ShortComplex.mk i' q h₁).ShortExact),
        IsPushout (W.map i) j b' i' ∧ b' ≫ q = W.map π ≫ eV.hom ∧
      let d := DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap
        E.algebraMap_reduction)) ≫
        DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose
      y ≫ (DerivedCategory.singleFunctor _ (-1)).map θ' =
          -((P.map d ≫ ringedToposSinglePullbackComparison F 0 (sheafDifferentialPair a).1 ≫
              (DerivedCategory.singleFunctor _ 0).map eV.hom) ≫ hD.singleδ ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) := by
  refine fun {G} E instB H η p hp hg {S} instS F {M L V} θ' c w eV hadj y hsq => ?_
  let := instB
  let := instS
  have h := traceKernel_inverse_projected_sequence f ψ hflat hz E H η p hp hg
  refine h.elim fun X h => h.elim fun i h => h.elim fun b h =>
    h.elim fun m h => h.elim fun h₀ h => h.elim fun hs h =>
    h.2.2.elim fun v hv => hv.2.elim fun θ ht => ?_
  have hd := traceKernel_presentation_splitting E i b m v h.1.w h.2.1 hv.1
  have hu := ht.2 F θ' c w eV (hadj θ ht.1)
  refine hd.elim fun Δ hΔ => hu.elim fun U hu => hu.elim fun b' hu =>
    hu.elim fun i' hu => hu.elim fun q hu => hu.elim fun h₁ hu => hu.elim fun hU hu =>
    ⟨X,i,m ≫ v.hom,fun L y => Δ.d (X := L) y,hΔ,U,b',i',q,h₁,hU,hu.1,?_,?_⟩
  · rw [hu.2.1, Functor.map_comp, Category.assoc]
    rfl
  have heq := traceKernel_cancel_quotient F
    (DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap E.algebraMap_reduction)))
    (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique _).choose) v eV
  exact (hu.2.2 y hsq).trans (congrArg (fun u => -(u ≫ hU.singleδ ≫
    ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M)) heq)

end HodgeAtoms.Stack
