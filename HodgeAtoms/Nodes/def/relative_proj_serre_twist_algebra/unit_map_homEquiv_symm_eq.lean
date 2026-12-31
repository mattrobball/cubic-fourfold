module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public section
open CategoryTheory AlgebraicGeometry
universe u
noncomputable section

/-- unit ≫ pushforward.map of an adjunct recovers the original morphism. -/
theorem unit_map_homEquiv_symm_eq {X Y : Scheme.{u}} (g : X ⟶ Y) {P : Y.Modules}
    {Q : X.Modules} (φ : P ⟶ (Scheme.Modules.pushforward g).obj Q) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P ≫
      (Scheme.Modules.pushforward g).map
        (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm φ) = φ := by
  have h := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv P Q).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit] at h
  exact h

end
