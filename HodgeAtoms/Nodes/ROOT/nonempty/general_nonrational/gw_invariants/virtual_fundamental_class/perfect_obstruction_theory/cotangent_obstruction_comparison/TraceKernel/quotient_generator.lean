module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.presentation_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.resolution_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.conormal_cycle
public section

open CategoryTheory Limits HomologicalComplex Opposite
open Stacks.SheafOfModules Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.AlgebraicGeometry.SheafOfModules (moduleOfDifferentialsOfSite universalDerivationOfSite)
open Stacks.CategoryTheory.Sheaf (canonicalTensorDifferentialSections)

open Simplicial Stacks.CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The quotient of the two-term complex of any presentation is induced
from the canonical naive complex, and takes a pure differential to the
universal differential of its reduction. -/
theorem traceKernel_quotient_generator
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (a : A ⟶ B)
    {E : CategoryTheory.Functor Cᵒᵖ (Type u)} (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J A B a E α).hom] :
    let T := presentationConormalSequence.{u,u,u,u} J A B a E α
    let L := Stacks.SheafOfModules.naiveCotangentComplex.{u,u,u,u} J A B a
    let F := single (SheafOfModules.{u} (Tensor.ringSheaf B)) (ComplexShape.up ℤ) 0
    let π := mkHomFromDouble (f := T.f) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
      (by decide : (-1 : ℤ) ≠ 0)
      (0 : T.X₁ ⟶ (F.obj T.X₃).X (-1))
      (T.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv)
      (by rw [zero_comp, ← Category.assoc, T.zero, zero_comp])
      (fun k _ => by rw [single_obj_d, comp_zero])
    let c := (cotangentComplexComparison_with_faces a).choose_spec.choose_spec.choose
    let s := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap a)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
    ∃ (e : T.X₃ ≅ moduleOfDifferentialsOfSite.{u,u,u,u} A B a) (q : L ⟶ F.obj T.X₃),
      naiveCotangentComplexComparison.{u,u,u,u} J A B a E α ≫ q = π ∧
      (∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J A E).obj.obj U),
        e.hom.val.app U (T.g.val.app U
          (tensorDifferential.{u,u,u,u} J A _ B (freeAlgebraSheafCoefficientMap J A E)
            (presentation J A B a E α) U x)) =
          (universalDerivationOfSite.{u,u,u,u} A B a).d ((presentation J A B a E α).hom.app U x)) ∧
      ∀ (V : C) (x : B.obj.obj (op V)),
        (s.inv ≫ c.hom.f 0 ≫ (canonicalNaiveComparison.{u,u,u} J a).f 0 ≫ q.f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).hom ≫ e.hom).val.app (op V)
          (cotangentSheafGenerator a 0 V (MvPolynomial.X x)) =
          (universalDerivationOfSite.{u,u,u,u} A B a).d x := by
  intro T L F π c s
  obtain ⟨e, q, hπ, ht, hq⟩ := traceKernel_presentation_quotient a α
  refine ⟨e, q, hπ, ht, ?_⟩
  intro V x
  let U := op V
  let h := (cotangentComplexComparison_with_faces a).choose
  let r := (cotangentComplexComparison_with_faces a).choose_spec.choose
  obtain ⟨hr, _, _, hc⟩ := (cotangentComplexComparison_with_faces a).choose_spec.choose_spec.choose_spec
  let y := (r 0).app U (MvPolynomial.X x)
  let z := (resolutionZeroIsoFreeAlgebra.{u,u,u} J a).hom.hom.app U y
  have hz : z = (freeAlgebraSheafVariable J A (underlyingPresheaf J B)).app U x :=
    (congrArg (fun t => (resolutionZeroIsoFreeAlgebra.{u,u,u} J a).hom.hom.app U t)
      (hr 0 U (MvPolynomial.X x))).trans (traceKernel_resolution_zero a U x (h U 1))
  have hx : (canonicalPresentation J A B a).hom.app U z = x := by
    rw [hz]
    exact congrArg (fun t => t.app U x)
      (Stacks.Sites.FreeAlgebra.freeAlgebraSheafVariable_comp_desc J A B (underlyingPresheaf J B) a (𝟙 _))
  let i := cotangentComplex_degreeIso.{u,u,u} J a 0
  let m := (canonicalNaiveComparison.{u,u,u} J a).f 0
  let v := q.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).hom ≫ e.hom
  have h₀ : s.inv ≫ c.hom.f 0 ≫ m ≫ v =
      (s.inv ≫ c.hom.f 0 ≫ i.hom) ≫ i.inv ≫ m ≫ v := by simp
  rw [h₀]
  refine (congrArg (fun t => (i.inv ≫ m ≫ v).val.app U t) (hc 0 V (MvPolynomial.X x))).trans ?_
  refine (congrArg (fun t => v.val.app U t) (canonicalNaiveComparison_zero_apply J a U y)).trans ?_
  exact (hq U z).trans (congrArg (fun t => (universalDerivationOfSite.{u,u,u,u} A B a).d t) hx)

end HodgeAtoms.Stack
