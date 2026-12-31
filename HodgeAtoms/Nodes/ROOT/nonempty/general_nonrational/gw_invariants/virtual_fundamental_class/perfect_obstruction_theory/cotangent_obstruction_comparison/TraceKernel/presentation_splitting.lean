module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.extension_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.extension_splitting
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

set_option backward.isDefEq.respectTransparency false
open PresheafOfModulesOfCommRing
/-- A section of the algebra extension splits the conormal pushout locally.
Differences of splittings evaluate on differentials by the ideal inclusion. -/
theorem traceKernel_presentation_splitting
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} {a : A ⟶ B}
    {G : SheafOfModules.{u} (ringCatSheaf B)} (E : AlgebraExtension a G) :
    let Z := underlyingPresheaf J E.extension
    let α := Functor.whiskerRight E.reduction.hom (forget CommRingCat.{u})
    let _ : Presheaf.IsLocallySurjective J α :=
      (Presheaf.isLocallySurjective_iff_whisker_forget J _).mp E.locallySurjective
    let _ := Stacks.SheafOfModules.isLocallySurjective_presentation_of_isLocallySurjective J A B a Z α
    let T := presentationConormalSequence.{u,u,u,u} J A B a Z α
    let β : GeneratorLift α E := ⟨𝟙 _, Category.id_comp _⟩
    ∀ {X : SheafOfModules.{u} (ringCatSheaf B)}
      (i : G ⟶ X) (b : T.X₂ ⟶ X) (m : X ⟶ T.X₃) (v : T.X₃ ≅ (sheafDifferentialPair a).1),
    T.f ≫ b = β.conormalHom ≫ i → b ≫ m = T.g →
    (∀ (U : Cᵒᵖ) (y : (freeAlgebraSheaf J A Z).obj.obj U),
      v.hom.val.app U (T.g.val.app U
        (GeneratorLift.dTensor (a := a) (α := α) U y)) =
        (sheafDifferentialPair a).2.d ((presentation J A B a Z α).hom.app U y)) →
    let q := m ≫ v.hom
    let N := (SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map E.reduction)).obj X
    ∃ D : Derivation' N.val E.algebraMap.hom,
      ∀ (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
        [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
        [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})],
    let F := J.overPullback CommRingCat.{u} V
    ∀ (s : F.obj B ⟶ F.obj E.extension),
    s ≫ F.map E.reduction = 𝟙 _ → F.map a ≫ s = F.map E.algebraMap →
    ∃ l : (sheafDifferentialPair a).1.over V ⟶ X.over V,
      l ≫ q.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : B.obj.obj ((Over.forget V).op.obj T)),
        l.val.app T ((sheafDifferentialPair a).2.d x) = D.d (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj ((Over.forget V).op.obj T)) m,
          @Sub.sub (E.extension.obj.obj ((Over.forget V).op.obj T)) _ y (s.hom.app T x) = E.incl m →
          D.d y - D.d (s.hom.app T x) =
            i.val.app ((Over.forget V).op.obj T) m := by
  intro Z α hα hZ T β X i b m v hb hm hv q N
  obtain ⟨D, hD, hI⟩ := traceKernel_extension_derivation E i b hb
  have hq (U : Cᵒᵖ) (t : E.extension.obj.obj U) :
      q.val.app U (D.d t) = (sheafDifferentialPair a).2.d (E.reduction.hom.app U t) := by
    let y := (freeAlgebraSheafVariable J A Z).app U t
    have hy : β.hom.hom.app U y = t := congrArg (fun k => k.app U t) β.variable_hom
    have h₁ := (congrArg (fun z => D.d z) hy.symm).trans (hD U y)
    have h₂ := congrArg (fun k => k.val.app U (GeneratorLift.dTensor (a := a) (α := α) U y)) hm
    have h₃ : (presentation J A B a Z α).hom.app U y = E.reduction.hom.app U t :=
      (congrArg (fun k => k.hom.app U y) β.hom_reduction.symm).trans
        (congrArg (E.reduction.hom.app U) hy)
    exact (congrArg (q.val.app U) h₁).trans ((congrArg (v.hom.val.app U) h₂).trans
      ((hv U y).trans (congrArg (fun z => (sheafDifferentialPair a).2.d z) h₃)))
  refine ⟨D, ?_⟩
  intro V h₁ h₂ h₃
  exact traceKernel_extension_splitting E i q D hI hq V

end HodgeAtoms.Stack
