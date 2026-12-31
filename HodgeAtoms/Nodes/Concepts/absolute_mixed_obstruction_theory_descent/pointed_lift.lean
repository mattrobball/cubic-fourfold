module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.split_torus_comm

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A section of the source torsor determines a unique arrow of the total
category above a given base map once its image in the target torsor is given. -/
theorem torsorTotalPointedLift {S : Scheme.{u}} (G : Grp (Over S))
    {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (s : x.base ⟶ ((torsorTotalSpace G).obj x).X) (hs : s ≫ x.fiber.π = 𝟙 _)
    (h : x.base ⟶ y.base) (t : x.base ⟶ ((torsorTotalSpace G).obj y).X)
    (ht : t ≫ y.fiber.π = h) :
    ∃! φ : x ⟶ y, φ.base = h ∧ s ≫ ((torsorTotalSpace G).map φ).hom = t := by
  let R : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := QuotientStack.pullbackObj h y.fiber
  let t' : x.base ⟶ y.fiber.E := t
  have ht' : t' ≫ y.fiber.π = 𝟙 x.base ≫ h := ht.trans (Category.id_comp h).symm
  let r : x.base ⟶ R.E := pullback.lift t' (𝟙 _) ht'
  have hr : r ≫ R.π = 𝟙 _ := pullback.lift_snd _ _ _
  let m := pointedTorsorHomOfSections G x.fiber R s hs r hr
  have hm : s ≫ m.u = r := pointedTorsorHomOfSections_section G x.fiber R s hs r hr
  refine ⟨⟨h, m⟩, ⟨rfl, ?_⟩, ?_⟩
  · change s ≫ m.u ≫ pullback.fst y.fiber.π h = t'
    rw [← Category.assoc, hm]
    exact pullback.lift_fst _ _ _
  · rintro ⟨b, f⟩ ⟨hb, hf⟩
    change b = h at hb
    subst b
    congr 1
    apply pointedTorsorHom_ext_of_section G s hs
    rw [hm]
    apply pullback.hom_ext
    · rw [Category.assoc]
      exact hf.trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc]
      exact (congrArg (s ≫ ·) f.overT).trans (hs.trans hr.symm)

end HodgeAtoms.Stack
