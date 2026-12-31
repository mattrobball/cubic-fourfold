module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_pullback_wedge_square
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_pullback_ses_wedge_square"]
theorem affine_pullback_ses_wedge_square {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f]
    (N E Q : Y.Modules) (m : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1)
    (N' E' Q' : ModuleCat.{u} R)
    [Module.Finite R N'] [Module.Projective R N'] [Module.Finite R Q'] [Module.Projective R Q']
    (hN : ∀ p, Module.rankAtStalk (R := R) N' p = m)
    (hQ : ∀ p, Module.rankAtStalk (R := R) Q' p = 1)
    (a' : N' ⟶ E') (b' : E' ⟶ Q')
    (ha' : Function.Injective a'.hom) (hab' : Function.Exact a'.hom b'.hom)
    (hb' : Function.Surjective b'.hom)
    (eN : (Scheme.Modules.pullback f).obj N ≅ tilde N')
    (eE : (Scheme.Modules.pullback f).obj E ≅ tilde E')
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde Q')
    (ha : (Scheme.Modules.pullback f).map a ≫ eE.hom = eN.hom ≫ tilde.map a')
    (hb : (Scheme.Modules.pullback f).map b ≫ eQ.hom = eE.hom ≫ tilde.map b') :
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
    let s := ModuleCat.ofHom (sesDetIso hN hQ a'.hom b'.hom ha' hab' hb').toLinearMap
    μ.hom ≫ G.map w ≫ (cE ≪≫ iE.symm).hom =
      ((cN ≪≫ iN.symm).hom ⊗ₘ (eQ ≪≫ iQ.symm).hom) ≫
        (Functor.Monoidal.μIso T (N'.exteriorPower m) (Q'.exteriorPower 1)).hom ≫ T.map s := by
  intro G T cN cE μ iN iE iQ s
  have hdet := affine_pullback_wedge_determinant f N E Q m a b w hw N' E' Q' hN hQ
    a' b' ha' hab' hb' eN eE eQ ha hb
  exact affine_pullback_wedge_square f N E Q m w N' E' Q' eN eE eQ s hdet
end HodgeAtoms
