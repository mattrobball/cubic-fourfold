module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Abstract pullback-pushforward adjunction computation: if `c` corresponds to `p` under the
adjunction and the pullback of `b` followed by `c` is the unit isomorphism followed by `w`,
then `b` followed by `p` is the canonical map to the pushforward followed by the pushforward
of `w`. -/
theorem pullbackPushforwardAdjunction_unit_comp_eq
    {X Y : Scheme.{u}} {k : X ⟶ Y} {M : Y.Modules} {N : X.Modules}
    {b : 𝟙_ Y.Modules ⟶ M} {w : 𝟙_ X.Modules ⟶ N}
    {p : M ⟶ (Scheme.Modules.pushforward k).obj N}
    {c : (Scheme.Modules.pullback k).obj M ⟶ N}
    (hc : (Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv M N c = p)
    (hEc : (Scheme.Modules.pullback k).map b ≫ c =
      (Scheme.Modules.pullbackObjUnitIso k).hom ≫ w) :
    b ≫ p = SheafOfModules.unitToPushforwardObjUnit k.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward k).map w :=
  (((Adjunction.homEquiv_naturality_left
      (Scheme.Modules.pullbackPushforwardAdjunction k) b c).trans
    (congrArg (fun φ => b ≫ φ) hc)).symm.trans
  (congrArg (fun φ => (Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv
    (𝟙_ Y.Modules) N φ) hEc)).trans
  ((Adjunction.homEquiv_naturality_right
      (Scheme.Modules.pullbackPushforwardAdjunction k)
      (Scheme.Modules.pullbackObjUnitIso k).hom w).trans
    (congrArg (fun φ => φ ≫ (Scheme.Modules.pushforward k).map w)
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom k)))

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
