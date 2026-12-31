module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]

attribute [local instance] siteCechTotalComplexShape

set_option quotPrecheck false

/-- The canonical-resolution case of the site Čech comparison formula at an arbitrary
Ext universe: for `I := injectiveResolution F`, `siteCechToSheafCohomology` is by
definition the augmentation composite through the total complex, as an additive
homomorphism. -/
theorem siteCechToSheafCohomology_canonicalExt {ι : Type (max u v w)}
    [HasFiniteProducts (WithTerminal C)]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
    (U : ι → C) (hU : J.CoversTop U)
    (F : Sheaf J AddCommGrpCat.{max u v w})
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})] (n : ℕ) :
    let aug := siteCechTotalAugmentations U hU F (injectiveResolution F)
    let a := aug.choose
    let b := aug.choose_spec.choose
    letI : QuasiIso a := aug.choose_spec.choose_spec.2.2
    let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
      (AddCommGrpCat.of (ULift.{max u v w} ℤ))
    let L := (injectiveResolution F).linearCoyonedaComplex ℤ Z
    let eExt := (injectiveResolution F).homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
    let eExtAdd : L.homology n ≃+
        Sheaf.H F n :=
      { toEquiv := eExt.toEquiv
        map_add' := eExt.map_add }
    siteCechToSheafCohomology.{w', w} U hU F n =
      eExtAdd.toAddMonoidHom.comp
        (homologyMap b n ≫ (asIso (homologyMap a n)).inv ≫
          (siteGlobalSectionsHomologyIso.{w} (J := J)
            (injectiveResolution F).cocomplex n).hom).hom := by
  rfl

end HodgeAtoms
