module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.quotient_torsor
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

/-!
# Smooth maps to the quotient by a split torus lift to the atlas after a smooth cover
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Pt" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option backward.isDefEq.respectTransparency false in
/-- A smooth map from a scheme to the quotient of `W` by a split torus lifts to a smooth map to `W`
after a smooth surjective base change. -/
theorem exists_smooth_lift_quotientAtlas (W : FppfSliceStack Pt)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) W.val) (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) (stackActionQuotient Tgrp W A).X)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) :
    ∃ (T₁ : Scheme.{u}) (t₁ : StackInGroupoids.Hom (schemeStack T₁) (OnBase W).X)
      (b : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap Tgrp W A).left).obj
        (schemePointObject t₁) ⟶ schemePointObject t),
      IsRepresentableWith (HoldsViaSome @Smooth) t₁ ∧ Smooth (show T₁ ⟶ T from b.base) ∧
        Surjective (show T₁ ⟶ T from b.base) := by
  obtain ⟨E, π, t₁, hs, hd, sq⟩ := exists_quotientAtlas_torsor W A t
  obtain ⟨c, -⟩ := exists_twoCartesianCell sq
  have hsm : Smooth π := SmoothOfRelativeDimension.smooth r π
  let Q := (stackActionQuotient Tgrp W A).X
  let z : (schemeStack E).toSchPseudofunctor.obj ⟨op E⟩ := ⟨⟨𝟙 E⟩⟩
  obtain ⟨l, hl⟩ := exists_schemeStack_arrow (𝟙 E ≫ π) (𝟙 T) π
    ((Category.comp_id π).trans (Category.id_comp π).symm)
  let m := (Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor E).map (cellAt c.hom ⟨op E⟩ z)
  let b : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap Tgrp W A).left).obj
      (schemePointObject t₁) ⟶ schemePointObject t :=
    m ≫ (Pseudofunctor.CoGrothendieck.map t).map l
  have hb : b.base = π := by
    have h : b.base = 𝟙 E ≫ l.base := rfl
    exact h.trans ((Category.id_comp _).trans hl)
  refine ⟨E, t₁, b, isRepresentableWith_fst_of_isTwoCartesian sq ht, ?_, ?_⟩
  · exact (congrArg (fun p : E ⟶ T => Smooth p) hb).mpr hsm
  · exact (congrArg (fun p : E ⟶ T => Surjective p) hb).mpr hs

end HodgeAtoms.Stack
