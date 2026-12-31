module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)


namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a native section to the test over the inverse image open,
then applying the coefficient transition, gives its native pullback. -/
theorem chartNativeFlatOpenSection_change {U U' : Scheme.{0}} (h : U' ⟶ U)
    {W : Over U} {W' : Over U'} (f : (Over.map h).obj W' ⟶ W)
    {M : QuasicoherentSheaf U} {N : QuasicoherentSheaf U'}
    (d : (Scheme.Modules.pullback h).obj M.obj ⟶ N.obj)
    (V : U.Opens) (o : IsOpenImmersion W.hom) (o' : IsOpenImmersion W'.hom)
    (r : HEq W.hom.opensRange V) (r' : HEq W'.hom.opensRange (h ⁻¹ᵁ V))
    (s : M.obj.val.obj (op V)) :
    ((Scheme.Modules.pullback W'.hom).map d).app ⊤
      (((Scheme.Modules.pullbackComp W'.hom h).inv.app M.obj).app ⊤
        ((Scheme.Modules.bigPresheaf M.obj).map f.op
          (chartNativeFlatOpenSection rfl W M V o r s))) =
      chartNativeFlatOpenSection rfl W' N (h ⁻¹ᵁ V) o' r'
        (d.app _ (h.pullbackSections M.obj V s)) := by
  have a : (⊤ : W.left.Opens) ≤ W.hom ⁻¹ᵁ V := by
    rw [← eq_of_heq r]
    exact fun x _ => ⟨x, rfl⟩
  have b : (⊤ : W'.left.Opens) ≤ W'.hom ⁻¹ᵁ (h ⁻¹ᵁ V) := by
    rw [← eq_of_heq r']
    exact fun x _ => ⟨x, rfl⟩
  refine Eq.trans ?_ (chartNativeFlatOpenSection_rfl W' N _ o' r'
    (d.app _ (h.pullbackSections M.obj V s)) b).symm
  have e := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
    h M.obj V W'.hom (h ⁻¹ᵁ V) le_rfl d b s
  rw [Scheme.Hom.pullbackSectionsLE_self] at e
  refine Eq.trans ?_ e
  have t := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE M.obj f V a b s
  rw [chartNativeFlatOpenSection_rfl W M V o r s a, Scheme.Modules.bigPresheaf_map_apply]
  exact congrArg (fun x => ((Scheme.Modules.pullback W'.hom).map d).app ⊤
    (((Scheme.Modules.pullbackComp W'.hom h).inv.app M.obj).app ⊤ x)) t

end HodgeAtoms.Stack.CotangentLocal
