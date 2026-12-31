module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
/-- Forgetting the module adjunction unit agrees heterogeneously with its underlying unit. -/
theorem CategoryTheory.Sheaf.modulePullbackUnitOnTypes_heq_forgetUnit (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    HEq (modulePullbackUnitOnTypes φ M)
      ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((modulePullbackDirectImageAdjunction R S φ).unit.app M)) := by
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let P := (modulePullback R S φ).obj M
  let η := (modulePullbackDirectImageAdjunction R S φ).unit.app M
  let a := U.map η
  let he := Functor.congr_obj (moduleDirectImage_comp_underlying φ) P
  have hunit : modulePullbackUnitOnTypes φ M = a ≫ eqToHom he := by
    have hu := modulePullbackUnitOnTypes_apply φ M
    rw [eqToIso.hom, eqToHom_app] at hu
    exact hu
  rw [hunit]
  exact comp_eqToHom_heq a he
