module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_global_sections_homology_iso
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations_public.siteCechTotalAugmentations

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]

variable [HasFiniteProducts (WithTerminal C)] {ι : Type (max u v w)}

attribute [local instance] siteCechTotalComplexShape

/-- For a family of objects covering the terminal sheaf (`hU : J.CoversTop U`),
the two augmentations into the total Čech complex of an injective resolution
induce the comparison from the family's Čech cohomology to global sheaf cohomology. -/
@[blueprint "site_cech_to_sheaf_cohomology"]
def siteCechToSheafCohomology (U : ι → C) (hU : J.CoversTop U)
    (F : Sheaf J AddCommGrpCat.{max u v w}) [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})] (n : ℕ) :
    (((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
      (siteCechPresheaf.obj F)).homology n : Type (max u v w)) →+ Sheaf.H F n := by
  let I : InjectiveResolution F := injectiveResolution F
  let aug := siteCechTotalAugmentations U hU F I
  let a := aug.choose
  let b := aug.choose_spec.choose
  haveI : QuasiIso a := aug.choose_spec.choose_spec.2.2
  let h :
      ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (siteCechPresheaf.obj F)).homology n ⟶
      (((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology n :=
    homologyMap b n ≫ (asIso (homologyMap a n)).inv
  let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
    (AddCommGrpCat.of (ULift.{max u v w} ℤ))
  let L := I.linearCoyonedaComplex ℤ Z
  let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
  let eExtAdd : L.homology n ≃+ Sheaf.H F n :=
    { toEquiv := eExt.toEquiv
      map_add' := eExt.map_add }
  let hSections := (siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom
  let toHomComplex : _ ⟶ (forget₂ (ModuleCat.{max u v w} ℤ) AddCommGrpCat).obj
      (L.homology n) := h ≫ hSections
  exact eExtAdd.toAddMonoidHom.comp toHomComplex.hom

end HodgeAtoms
