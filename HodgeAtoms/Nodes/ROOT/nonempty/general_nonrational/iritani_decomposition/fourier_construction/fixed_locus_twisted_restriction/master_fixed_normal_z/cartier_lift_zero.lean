module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_square_zero_and_linE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem conormalSquareMap_pullback_zero_of_cartier_lift
    {Z D X W V : Scheme.{0}} {i : Z ⟶ X} {j : D ⟶ W} {a : Z ⟶ V}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a]
    {q : W ⟶ X} {p : D ⟶ Z} {s : Z ⟶ D} {l : V ⟶ W} {b : V ⟶ Z}
    (c : j ≫ q = p ≫ i) (c' : a ≫ l = s ≫ j)
    (hs : s ≫ p = 𝟙 Z) (hb : a ≫ b = 𝟙 Z) (hl : l ≫ q = b ≫ i)
    (hj : j.ker.IsEffectiveCartier) (ha : a.ker.IsEffectiveCartier)
    (h : j.ker.comap l = a.ker) :
    (Scheme.Modules.pullback s).map (Stack.conormalSquareMap c) = 0 := by
  have hiso : IsIso (Stack.conormalSquareMap c') := by
    obtain ⟨φ, hφ, hsq⟩ := Stack.conormalSquareMap_spec c'
    have hi : IsIso (j.ker.pullbackSheafHom l) :=
      j.ker.isIso_pullbackSheafHom l hj (h.symm ▸ ha)
    have hc : ∀ {I J : V.IdealSheafData} (e : I = J),
        eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ J.sheafι = I.sheafι := by
      rintro I _ rfl
      simp only [eqToHom_refl]; exact Category.id_comp _
    have he : φ = j.ker.pullbackSheafHom l ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h) := by
      apply (cancel_mono a.ker.sheafι).mp
      erw [hφ, Category.assoc, hc h, j.ker.pullbackSheafHom_sheafι]
    have : IsIso φ := by rw [he]; infer_instance
    rw [hsq]
    infer_instance
  have co : a ≫ (l ≫ q) = (s ≫ p) ≫ i := by
    rw [hl, ← Category.assoc, hb, hs]
  have cf : a ≫ (b ≫ i) = 𝟙 Z ≫ i := by rw [← Category.assoc, hb]
  have : Mono (Stack.conormalSquareMap c') := IsIso.mono_of_iso _
  apply (cancel_mono (Stack.conormalSquareMap c')).mp
  rw [zero_comp, conormalSquareMap_pasting c c' co, conormalSquareMap_congr co cf hl hs,
    conormalSquareMap_eq_zero_of_factor_right i a b cf, comp_zero, comp_zero]

end HodgeAtoms
