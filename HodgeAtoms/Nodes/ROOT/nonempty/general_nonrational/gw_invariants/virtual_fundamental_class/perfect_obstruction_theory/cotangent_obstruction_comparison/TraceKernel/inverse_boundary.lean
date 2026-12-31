module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.conormal_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.mono_presentation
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
/-- A map with vanishing negative first naive cotangent homology
has the boundary formula on any inverse-image site. -/
theorem traceKernel_inverse_boundary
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
      (hs : (ShortComplex.mk i m h₀).ShortExact),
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
      t.inv ≫ ringedToposCotangentMap φ r H p hp ≫ conormalTruncationMap e ≫
          (DerivedCategory.singleFunctor _ (-1)).map θ ≫
          ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app G =
        -(DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap E.algebraMap_reduction)) ≫
          DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose ≫
          (DerivedCategory.singleFunctor _ 0).map v.inv ≫ hs.singleδ) := by
  intro A O a
  have hm := mono_inverseImagePresentation_of_vanish f ψ hz
  let S : RingedSite.{u+1,u+1,u+1} :=
    ⟨D, K, R⟩
  let W : RingedSite.{u+1,u+1,u+1} := ⟨C, J, O⟩
  let F : RingedToposHom W S := ⟨f, (commRingImageAdjunction f).homEquiv _ _ a⟩
  have hf : F.fSharpInverseImage = a := ((commRingImageAdjunction f).homEquiv _ _).symm_apply_apply a
  have hmono : ∀ (Z : Cᵒᵖ ⥤ Type (u+1)) (α : Z ⟶ underlyingPresheaf J O)
      [Presheaf.IsLocallySurjective J (presentation J A O a Z α).hom],
      Mono (presentationConormalSequence.{u+1,u+1,u+1,u+1} J A O a Z α).f := hm
  revert hmono
  rw [← hf]
  intro mono G E hD sq inst g r φ H η addH addI derH derI l k t p hp hg e Z α hα hZ T β
  exact traceKernel_conormal_boundary (f := F) E H η p hp hg (mono Z α)

end HodgeAtoms.Stack
