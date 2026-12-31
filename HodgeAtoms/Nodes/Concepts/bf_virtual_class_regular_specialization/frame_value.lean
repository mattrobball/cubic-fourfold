module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency false in
/-- Read a value through the underlying-sheaf comparison as a value
of the module direct image. -/
theorem regularSpecialization_directValue (U : Scheme.{0})
    {A M : DifferentialStackModules (schemeStack U)}
    (γ : A ⟶ M) :
    let ε := etaleZariskiRingedToposMorphism U
    let G := Sheaf.moduleDirectImage.{1} ε
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying ε)
    ∀ (x : (G.obj A).val.obj V) (s : A.val.obj (op (TopChart U))) (z : (G.obj M).val.obj V),
      cast (etaleZariskiDirectImage_obj_eq_top U A ⊤) x = s →
      γ.val.app (op (TopChart U)) s = (uD.hom.app M).hom.app V z →
      (G.map γ).val.app V x = z := by
  intro ε G V uD x s z hx hz
  exact regularSpecialization_modelAction U γ x z s _ hx rfl hz.symm

set_option backward.isDefEq.respectTransparency false in
/-- The map of a frame into a marked conormal end has the prescribed
value also after transport to the native étale conormal module. -/
theorem regularSpecialization_frameValue {U : Scheme.{0}} {C J : U.Modules} (a : C ≅ J)
    {A M : DifferentialStackModules (schemeStack U)}
    (γ : A ⟶ M) :
    let ε := etaleZariskiRingedToposMorphism U
    let G := Sheaf.moduleDirectImage.{1} ε
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    let F := normalChartEtaleModule U
    let N := F.obj C
    ∀ (b : M ≅ N)
      (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
      (t : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U N)
      (c : uliftModulePresheaf.{1} U.ringCatSheaf.obj C.val ≅ schemeEtaleZariskiModulePresheaf U N),
      isChartEtaleModuleComparison U J N t (F.map a.inv) →
      isChartEtaleModuleComparison U C N c (𝟙 N) →
      (∀ z : Γ(J, ⊤), (G.map b.hom).val.app V (r.hom.app (op ⊤) (ULift.up z)) =
        t.hom.app (op ⊤) (ULift.up z)) →
      ∀ (x : (G.obj A).val.obj V) (w : Γ(C, ⊤)),
        (G.map γ).val.app V x = r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) w)) →
        (G.map (γ ≫ b.hom)).val.app V x = c.hom.app (op ⊤) (ULift.up w) := by
  intro ε G V F N b r t c ht hc hb x w he
  let z := a.hom.val.app (op ⊤) w
  have hh := chartEtaleModel_map_section U a.hom c t (𝟙 N)
    (F.map a.inv) hc ht (𝟙 N)
    (by rw [← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]) ⊤ w
  have hz : (G.map (𝟙 N)).val.app V (c.hom.app (op ⊤) (ULift.up w)) =
      t.hom.app (op ⊤) (ULift.up z) := regularSpecialization_pointArrow U _ _ _ hh
  rw [G.map_id] at hz
  rw [G.map_comp]
  exact (congrArg ((G.map b.hom).val.app V) he).trans ((hb z).trans hz.symm)

end HodgeAtoms.Stack
