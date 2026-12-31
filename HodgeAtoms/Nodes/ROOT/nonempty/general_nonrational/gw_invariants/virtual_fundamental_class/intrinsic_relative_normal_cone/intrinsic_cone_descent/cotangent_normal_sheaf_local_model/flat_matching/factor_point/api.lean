module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedToposFactorizationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedToposFactorizationIso
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The geometry of the canonical factorization acts identically on points. -/
theorem chartFactor_alpha {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (p : RingedToposMorphism R S)
    : let B := (ringedInverseImage p.geometric).obj R
      let f : RingedToposMorphism R B := ⟨p.geometric, 𝟙 B⟩
      let g := ringedToposMorphismOfRingMap p.structureMap
      let e : RingedToposMorphism.Iso (f.comp g) p := ringedToposFactorizationIso p
      ∀ {V : C} {U : D}
        (q : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U)),
        (e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type (u+1))).obj
          (yoneda.obj V))).hom.app (op U) ((g.geometric.L.map
            (((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm
              (yonedaEquiv.symm q))).hom.app (op U)
                (((sheafificationAdjunction K (Type (u+1))).unit.app (yoneda.obj U)).app
                  (op U) (𝟙 U))) = q := by
  intro B f g e V U q
  exact sheafifiedYoneda_symm_tautological
    (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))) q

end HodgeAtoms.Stack
