module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem chartNativeFlatOpenSection_restrict {U : Scheme.{0}} {W W' : Over U} (f : W' ⟶ W)
    (N : QuasicoherentSheaf U) {V V' : U.Opens} (h : V' ≤ V)
    (o : IsOpenImmersion W.hom) (o' : IsOpenImmersion W'.hom)
    (r : HEq W.hom.opensRange V) (r' : HEq W'.hom.opensRange V')
    (s : N.obj.val.obj (op V)) :
    (Scheme.Modules.bigPresheaf N.obj).map f.op (chartNativeFlatOpenSection rfl W N V o r s) =
      chartNativeFlatOpenSection rfl W' N V' o' r' ((Scheme.Modules.presheaf N.obj).map (homOfLE h).op s) := by
  have a : (⊤ : W.left.Opens) ≤ W.hom ⁻¹ᵁ V := by
    rw [← eq_of_heq r]
    exact fun x _ => ⟨x, rfl⟩
  have b : (⊤ : W'.left.Opens) ≤ W'.hom ⁻¹ᵁ V' := by
    rw [← eq_of_heq r']
    exact fun x _ => ⟨x, rfl⟩
  rw [chartNativeFlatOpenSection_rfl W N V o r s a,
    chartNativeFlatOpenSection_rfl W' N V' o' r' _ b, Scheme.Modules.bigPresheaf_map_apply,
    Scheme.Hom.pullbackSectionsLE_map]
  · exact Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE N.obj f V _ _ s
  · exact fun x hx => h (b hx)

end HodgeAtoms.Stack
