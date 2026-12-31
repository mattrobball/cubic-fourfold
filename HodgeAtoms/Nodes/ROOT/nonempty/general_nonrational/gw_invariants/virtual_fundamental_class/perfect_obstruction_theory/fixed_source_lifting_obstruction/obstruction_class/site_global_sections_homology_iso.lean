module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.«instAdditiveSheafAddCommGrpCatΓ_hodgeAtoms_1»
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Category.ModuleCat.Abelian

public noncomputable section

open CategoryTheory Opposite HomologicalComplex

namespace HodgeAtoms

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasWeakSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]

/-- The homology of the global-sections complex is identified with the underlying
abelian group of the homology of the linear coyoneda complex at the constant integer sheaf. -/
@[blueprint "site_global_sections_homology_iso"]
def siteGlobalSectionsHomologyIso
    (K : CochainComplex (Sheaf J AddCommGrpCat.{max u v w}) ℕ) (n : ℕ) :
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let L := (((linearCoyoneda ℤ _).obj (op Z)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K
    (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).homology n ≅
        (forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}).obj (L.homology n) := by
  let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
    (AddCommGrpCat.of (ULift.{max u v w} ℤ))
  let forgetModules := forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat.{max u v w}
  letI : (presheafToSheaf J AddCommGrpCat.{max u v w}).Additive :=
    (sheafificationAdjunction J AddCommGrpCat.{max u v w}).left_adjoint_additive
  letI : (constantSheaf J AddCommGrpCat.{max u v w}).Additive := by
    change ((Functor.const Cᵒᵖ) ⋙ presheafToSheaf J AddCommGrpCat.{max u v w}).Additive
    infer_instance
  let globalSectionsIso :
      preadditiveCoyoneda.obj (op Z) ≅ Sheaf.Γ J AddCommGrpCat.{max u v w} :=
    NatIso.ofComponents
      (fun F => ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homAddEquiv
        (AddCommGrpCat.of (ULift.{max u v w} ℤ)) F |>.trans
          (AddCommGrpCat.uliftZMultiplesAddEquiv
            ((Sheaf.Γ J AddCommGrpCat.{max u v w}).obj F))).toAddCommGrpIso)
      (by
        intro F G f
        ext x
        let ZInt := AddCommGrpCat.of (ULift.{max u v w} ℤ)
        change (constantSheaf J AddCommGrpCat.{max u v w}).obj ZInt ⟶ F at x
        change (AddCommGrpCat.uliftZMultiplesAddEquiv _)
            ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv _ _ (x ≫ f)) =
          ((Sheaf.Γ J AddCommGrpCat.{max u v w}).map f)
            ((AddCommGrpCat.uliftZMultiplesAddEquiv _)
              ((constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv _ _ x))
        have h := (constantSheafΓAdj J AddCommGrpCat.{max u v w}).homEquiv_naturality_right
          (X := ZInt) x f
        rw [h]
        rfl)
  let c := ComplexShape.up ℕ
  let T := (linearCoyoneda ℤ _).obj (op Z)
  let e := NatIso.mapHomologicalComplex globalSectionsIso c
  let sections := Functor.isoWhiskerRight e.symm (homologyFunctor _ c n)
  let forgetHomology := Functor.isoWhiskerLeft (T.mapHomologicalComplex c)
    (Functor.isoWhiskerLeft (shortComplexFunctor (ModuleCat.{max u v w} ℤ) c n)
      (ShortComplex.homologyFunctorIso forgetModules))
  let ident : (Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex c ⋙
      homologyFunctor _ c n ≅
      T.mapHomologicalComplex c ⋙ homologyFunctor _ c n ⋙ forgetModules :=
    sections ≪≫ forgetHomology
  exact ident.app K

end HodgeAtoms
