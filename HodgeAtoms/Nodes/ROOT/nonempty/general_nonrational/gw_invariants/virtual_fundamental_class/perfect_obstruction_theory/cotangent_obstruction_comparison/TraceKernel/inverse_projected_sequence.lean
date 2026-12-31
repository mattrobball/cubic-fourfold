module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pushout_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.differentials_flat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteUpSheafificationPullback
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
/-- The inverse image of the target differential presentation yields a
pushed-out extension with a prescribed quotient and signed boundary. -/
theorem traceKernel_inverse_projected_sequence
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
    let Z := underlyingPresheaf J E.extension
    let α := Functor.whiskerRight r.hom (forget CommRingCat.{u+1})
    let _ : Presheaf.IsLocallySurjective J α :=
      (Presheaf.isLocallySurjective_iff_whisker_forget J _).mp E.locallySurjective
    let _ := Stacks.SheafOfModules.isLocallySurjective_presentation_of_isLocallySurjective J A B a Z α
    let T := presentationConormalSequence.{u+1,u+1,u+1,u+1} J A B a Z α
    let β : GeneratorLift α E := ⟨𝟙 _, Category.id_comp _⟩
    ∃ (X : SheafOfModules.{u+1} (Stacks.SheafOfModules.Tensor.ringSheaf B))
      (i : tensorModule G ⟶ X) (b : T.X₂ ⟶ X) (m : X ⟶ T.X₃) (h₀ : i ≫ m = 0)
      (_hs : (ShortComplex.mk i m h₀).ShortExact),
      IsPushout T.f β.conormalHom b i ∧ b ≫ m = T.g ∧
      ∃ v : T.X₃ ≅ (sheafDifferentialPair a).1,
      (∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J A Z).obj.obj U),
        v.hom.val.app U (T.g.val.app U
          (tensorDifferential.{u+1,u+1,u+1,u+1} J A _ B (freeAlgebraSheafCoefficientMap J A Z)
            (presentation J A B a Z α) U x)) =
          (sheafDifferentialPair a).2.d ((presentation J A B a Z α).hom.app U x)) ∧
    ∃ θ : cotangentKernelInQuotientRing r ⟶ G,
      (∀ (V : C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
        E.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass r s)) =
          cotangentKernelSectionValue r s) ∧
      ∀ {S : Sheaf J CommRingCat.{u+1}}
        [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
        (F : RingedToposMorphism B S),
      let W := modulePullback B S F
      let P := ringedToposTotalLeftPullback B S F
      ∀ {M L V : SheafOfModules.{u+1} (ringCatSheaf S)}
        (θ' : L ⟶ M) (c : W.obj (cotangentKernelInQuotientRing r) ⟶ L)
        (w : G ⟶ (moduleDirectImage F).obj M)
        (eV : W.obj (sheafDifferentialPair a).1 ≅ V),
        (modulePullbackDirectImageAdjunction B S F).homEquiv _ _ (c ≫ θ') = θ ≫ w →
      let j := ((modulePullbackDirectImageAdjunction B S F).homEquiv _ M).symm w
      let x := t.inv ≫ ringedToposCotangentMap φ r H p hp ≫ conormalTruncationMap e
      let d := DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap
        E.algebraMap_reduction)) ≫
        DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose ≫
        (DerivedCategory.singleFunctor _ 0).map v.inv
      ∃ (U : SheafOfModules.{u+1} (ringCatSheaf S)) (b' : W.obj X ⟶ U)
        (i' : M ⟶ U) (q : U ⟶ V) (h₁ : i' ≫ q = 0)
        (hD : (ShortComplex.mk i' q h₁).ShortExact),
        IsPushout (W.map i) j b' i' ∧ b' ≫ q = W.map m ≫ (W.mapIso v ≪≫ eV).hom ∧
        ∀ (y : P.obj k ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L),
        y = P.map x ≫ ringedToposSinglePullbackComparison F (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c →
        y ≫ (DerivedCategory.singleFunctor _ (-1)).map θ' =
          -((P.map d ≫ ringedToposSinglePullbackComparison F 0 T.X₃ ≫
              (DerivedCategory.singleFunctor _ 0).map (W.mapIso v ≪≫ eV).hom) ≫ hD.singleδ ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) := by
  intro A B a G E hD sq inst g r φ H η addH addI derH derI l k t p hp hg e Z α hα hZ T β
  obtain ⟨X, i, b, m, h₀, hs, hpo, hb, v, hv, θ, ht, hx⟩ :=
    traceKernel_inverse_boundary f ψ hz E H η p hp hg
  refine ⟨X, i, b, m, h₀, hs, hpo, hb, v, hv, θ, ht, ?_⟩
  intro S hS F W P M L V θ' c w eV ha j x d
  have hQ : _root_.Flat.{u+1} B T.X₃ :=
    (traceKernel_stacks_flat_iff B _).mpr (Stacks.ModuleUp.isFlat_of_iso_anySite (O := B)
      v.symm ((traceKernel_stacks_flat_iff B _).mp (traceKernel_inverse_differentials_flat f ψ hflat)))
  refine traceKernel_pushout_boundary F hs hQ θ θ' c w ha x d ?_ (W.mapIso v ≪≫ eV)
  dsimp only [x, d]
  simp only [Category.assoc]
  exact hx

end HodgeAtoms.Stack
