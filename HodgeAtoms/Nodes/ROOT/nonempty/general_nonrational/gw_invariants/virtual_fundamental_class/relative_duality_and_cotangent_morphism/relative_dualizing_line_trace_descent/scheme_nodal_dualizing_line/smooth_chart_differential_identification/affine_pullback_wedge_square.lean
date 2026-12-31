module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_pullback_wedge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.tensor_comparison_transport
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_pullback_wedge_square"]
theorem affine_pullback_wedge_square {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (N E Q : Y.Modules) (m : ℕ)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (N' E' Q' : ModuleCat.{u} R)
    (eN : (Scheme.Modules.pullback f).obj N ≅ tilde N')
    (eE : (Scheme.Modules.pullback f).obj E ≅ tilde E')
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde Q')
    (s : (N'.exteriorPower m) ⊗ (Q'.exteriorPower 1) ⟶ E'.exteriorPower (m+1)) :
    let G := Scheme.Modules.pullback f
    let T := tilde.functor R
    let cN := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f m).app N) ≪≫
      (SheafOfModules.exteriorPower (Spec R).sheaf m).mapIso eN
    let cE := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (m+1)).app E) ≪≫
      (SheafOfModules.exteriorPower (Spec R).sheaf (m+1)).mapIso eE
    let μ := Functor.Monoidal.μIso G ((SheafOfModules.exteriorPower Y.sheaf m).obj N) Q
    let iN := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N'
    let iE := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m+1) E'
    let iQ := T.mapIso (ModuleCat.exteriorPower.iso₁ Q')
    T.map s = (Functor.Monoidal.μIso T (N'.exteriorPower m) (Q'.exteriorPower 1)).inv ≫
      (iN.hom ⊗ₘ iQ.hom) ≫ (cN.inv ⊗ₘ eQ.inv) ≫ μ.hom ≫ G.map w ≫ cE.hom ≫ iE.inv →
    μ.hom ≫ G.map w ≫ (cE ≪≫ iE.symm).hom =
      ((cN ≪≫ iN.symm).hom ⊗ₘ (eQ ≪≫ iQ.symm).hom) ≫
        (Functor.Monoidal.μIso T (N'.exteriorPower m) (Q'.exteriorPower 1)).hom ≫ T.map s := by
  intro G T cN cE μ iN iE iQ h
  have hc : T.map s = (Functor.Monoidal.μIso T (N'.exteriorPower m) (Q'.exteriorPower 1)).inv ≫
      ((cN ≪≫ iN.symm).inv ⊗ₘ (eQ ≪≫ iQ.symm).inv) ≫
        (μ.hom ≫ G.map w) ≫ (cE ≪≫ iE.symm).hom := by
    have ht := MonoidalCategory.tensorHom_comp_tensorHom iN.hom iQ.hom cN.inv eQ.inv
    have ht' := congrArg (fun k =>
      (Functor.Monoidal.μIso T (N'.exteriorPower m) (Q'.exteriorPower 1)).inv ≫ k ≫
        μ.hom ≫ G.map w ≫ cE.hom ≫ iE.inv) ht
    have hh := h.trans ht'
    simpa only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Category.assoc] using hh
  exact tensor_unconjugate (cN ≪≫ iN.symm) (eQ ≪≫ iQ.symm) (cE ≪≫ iE.symm)
    (Functor.Monoidal.μIso T (N'.exteriorPower m) (Q'.exteriorPower 1))
    (μ.hom ≫ G.map w) (T.map s) hc
end HodgeAtoms
