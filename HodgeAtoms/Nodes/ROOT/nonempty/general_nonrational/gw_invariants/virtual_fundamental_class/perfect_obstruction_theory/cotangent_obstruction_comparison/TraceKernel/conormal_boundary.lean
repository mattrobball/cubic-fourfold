module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.algebra_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.algebra_boundary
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

set_option backward.isDefEq.respectTransparency false in
/-- The conormal composite for a square-zero algebra extension with
injective presentation differential is minus the boundary in the
pushout sequence, with both outer maps computed on generators. -/
theorem traceKernel_conormal_boundary
    {Y : RingedSite.{u+1,u+1,u+1}} {S : RingedSite.{v,w,z}}
    [S.J.HasSheafCompose (forget RingCat.{z})]
    [S.J.HasSheafCompose (forget₂ CommRingCat.{z} RingCat.{z})]
    [Y.J.HasSheafCompose (forget RingCat.{u+1})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]
    [HasSheafify Y.J AddCommGrpCat.{u+1}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasWeakSheafify Y.J CommRingCat.{u+1}]
    {f : RingedToposHom Y S} {G : SheafOfModules.{u+1} (ringCatSheaf Y.O)}
    [Y.J.WEqualsLocallyBijective CommRingCat.{u+1}]
    [Y.J.HasSheafCompose (forget CommRingCat.{u+1})]
    (E : AlgebraExtension f.fSharpInverseImage G)
    [hD : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf Y.O))] :
    let sq := traceKernel_extension_squareZero E.reduction E.squareZero
    let _ : HasDerivedCategory.{u+1} (targetModules.{u+1,u+1,u+1} Y.J Y.O) := hD
    let J := Y.J
    let A := (inverseImageCommRingFunctor f.toToposHom).obj S.O
    let B := Y.O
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
    let a := f.fSharpInverseImage
    let Z := underlyingPresheaf J E.extension
    let α := Functor.whiskerRight r.hom (forget CommRingCat.{u+1})
    let _ : Presheaf.IsLocallySurjective J α :=
      (Presheaf.isLocallySurjective_iff_whisker_forget J _).mp E.locallySurjective
    let _ := Stacks.SheafOfModules.isLocallySurjective_presentation_of_isLocallySurjective J A B a Z α
    let T := presentationConormalSequence.{u+1,u+1,u+1,u+1} J A B a Z α
    let β : GeneratorLift α E := ⟨𝟙 _, Category.id_comp _⟩
    Mono T.f →
    ∃ (X : SheafOfModules.{u+1} (Stacks.SheafOfModules.Tensor.ringSheaf B))
      (i : tensorModule G ⟶ X) (b : T.X₂ ⟶ X) (m : X ⟶ T.X₃) (h₀ : i ≫ m = 0)
      (hs : (ShortComplex.mk i m h₀).ShortExact),
      IsPushout T.f β.conormalHom b i ∧ b ≫ m = T.g ∧
      ∃ v : T.X₃ ≅ (sheafDifferentialPair a).1,
      (∀ (U : Y.Cᵒᵖ) (x : (freeAlgebraSheaf J A Z).obj.obj U),
        v.hom.val.app U (T.g.val.app U
          (tensorDifferential.{u+1,u+1,u+1,u+1} J A _ B (freeAlgebraSheafCoefficientMap J A Z)
            (presentation J A B a Z α) U x)) =
          (sheafDifferentialPair a).2.d ((presentation J A B a Z α).hom.app U x)) ∧
    ∃ θ : cotangentKernelInQuotientRing r ⟶ G,
      (∀ (V : Y.C) (s : (cotangentKernelInSourceRing r).val.obj (op V)),
        E.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass r s)) =
          cotangentKernelSectionValue r s) ∧
      t.inv ≫ ringedToposCotangentMap φ r H p hp ≫ conormalTruncationMap e ≫
          (DerivedCategory.singleFunctor _ (-1)).map θ ≫
          ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app G =
        -(DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap E.algebraMap_reduction)) ≫
          DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose ≫
          (DerivedCategory.singleFunctor _ 0).map v.inv ≫ hs.singleδ) := by
  intro sq inst J A B g r φ H η addH addI derH derI l k t p hp hg e a Z α hα hZ T β hm
  have hz : kernel.ι T.f ≫ β.conormalHom = 0 := by rw [kernel.ι_of_mono, zero_comp]
  have h₁ := traceKernel_algebra_boundary (hd := hD) (a := a) (P := E) (E := Z) (α := α) β hz
  have h₂ := traceKernel_algebra_extension E H η p hp hg
  refine h₁.elim fun X hX => hX.elim fun i hi => hi.elim fun b hb =>
    hb.elim fun m hm' => hm'.elim fun h₀ hh => hh.elim fun hs h =>
    h.2.2.elim fun v hv => h₂.elim fun θ ht =>
    ⟨X,i,b,m,h₀,hs,h.1,h.2.1,v,hv.1,θ,ht.1,?_⟩
  exact ht.2.trans (hv.2 φ E.algebraMap_reduction)

end HodgeAtoms.Stack
