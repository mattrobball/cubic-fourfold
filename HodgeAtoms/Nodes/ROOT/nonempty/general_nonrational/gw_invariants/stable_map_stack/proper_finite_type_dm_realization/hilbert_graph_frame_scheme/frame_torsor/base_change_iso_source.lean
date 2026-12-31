module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- If the base change map of a square is an isomorphism at `M`, it stays one after the source
corner of the square is replaced by an isomorphic scheme. -/
@[blueprint "pushforward_base_change_iso_of_iso_source"]
theorem isIso_pushforwardBaseChange_app_of_isIso_source
    {X X' X'' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
    (w : CommSq g' f' f g) (κ : X'' ⟶ X') [IsIso κ] {f'' : X'' ⟶ S'} {g'' : X'' ⟶ X}
    (hf : κ ≫ f' = f'') (hg : κ ≫ g' = g'') (w'' : CommSq g'' f'' f g)
    [QuasiCompact f'] [QuasiSeparated f']
    (M : X.Modules) [((Scheme.Modules.pullback g').obj M).IsQuasicoherent]
    (h : IsIso ((Scheme.Modules.pushforwardBaseChange w).app M)) :
    IsIso ((Scheme.Modules.pushforwardBaseChange w'').app M) := by
  subst hf hg
  have w₂ : CommSq κ (κ ≫ f') f' (𝟙 S') := ⟨(Category.comp_id _).symm⟩
  have hP : IsPullback κ (κ ≫ f') f' (𝟙 S') := IsPullback.of_horiz_isIso w₂
  have h2 : IsIso ((Scheme.Modules.pushforwardBaseChange w₂).app
      ((Scheme.Modules.pullback g').obj M)) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app hP _
  have h3 : IsIso ((Scheme.Modules.pushforwardBaseChange (w₂.horiz_comp w)).app M) := by
    rw [Scheme.Modules.pushforwardBaseChange_horiz_comp w w₂ M]
    infer_instance
  have h4 := Scheme.Modules.pushforwardBaseChange_congr (w₂.horiz_comp w) w''
    (Category.id_comp g) rfl M
  have h5 : IsIso ((Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app
      ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pushforwardBaseChange w'').app M) := by
    rw [h4]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app
      ((Scheme.Modules.pushforward f).obj M)) _

end HodgeAtoms
