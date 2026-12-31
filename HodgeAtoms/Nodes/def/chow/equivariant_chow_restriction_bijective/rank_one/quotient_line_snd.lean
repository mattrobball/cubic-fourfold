module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.descent
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.point.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map of stacks whose target objects lift after flat surjective base changes locally of finite
presentation is locally essentially surjective in the fppf topology. -/
theorem isLocallyEssSurj_of_flat_lifts {X Y : StackInGroupoids.{u}} (t : StackInGroupoids.Hom X Y)
    (h : ∀ (V : Scheme.{u}) (b : Y.toSchPseudofunctor.obj ⟨op V⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ V), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : X.toSchPseudofunctor.obj ⟨op W⟩, Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
          (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj b)) :
    t.IsLocallyEssSurj Scheme.fppfTopology := by
  constructor
  intro V b
  obtain ⟨W, g, hf, hl, hs, y, ⟨i⟩⟩ := h V b
  refine ⟨_, generate_singleton_mem_fppf g, ?_⟩
  rintro Z _ ⟨_, z, _, hz, rfl⟩
  cases hz
  exact ⟨_, ⟨t.restrictImageIso (z := b) (f := g) (x := y) z
    ((Y.toSchPseudofunctor.map z.op.toLoc).toFunctor.mapIso i)⟩⟩

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Pt" => equivariantChowPoint (k := k) r

/-- The structure map of the equivariant point to itself is an equivalence. -/
theorem isFiberwiseEquiv_toPoint_point :
    (coherentActionUnderlyingMap Tgrp (Pt).stack (Pt).action (Pt).stack (Pt).action
      (equivariantChowToPoint Pt)).left.IsFiberwiseEquiv := by
  obtain ⟨e⟩ := equivariantChowToPoint_iso Pt (𝟙 (Pt).action.action)
  have h1 : equivariantChowToPoint Pt ≫ 𝟙 (Pt).action.action ≅ 𝟙 (Pt).action.action :=
    ρ_ _ ≪≫ e.symm
  have h2 : 𝟙 (Pt).action.action ≫ equivariantChowToPoint Pt ≅ 𝟙 (Pt).action.action :=
    λ_ _ ≪≫ e.symm
  exact isFiberwiseEquiv_of_inverse _ _
    (coherentActionUnderlyingMap_comp_id_iso Tgrp (Pt).stack.property.1 (Pt).stack.property.1
      (Pt).stack.property.2 (Pt).stack.property.2 (Pt).action (Pt).action _ _ h1)
    (coherentActionUnderlyingMap_comp_id_iso Tgrp (Pt).stack.property.1 (Pt).stack.property.1
      (Pt).stack.property.2 (Pt).stack.property.2 (Pt).action (Pt).action _ _ h2)

/-- An equivariant map which is an equivalence of stacks gives an equivalence of quotients. -/
theorem isFiberwiseEquiv_equivariantQuotientMap {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action
      i).left.IsFiberwiseEquiv) :
    (equivariantQuotientMap F X i).IsFiberwiseEquiv := by
  have := splitTorus_isAffineHom (K := k) r
  have := splitTorus_flat (K := k) r
  have := splitTorus_locallyOfFinitePresentation (K := k) r
  obtain ⟨_, t, hsq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian Tgrp
    F.stack X.stack F.action X.action i
  exact isFiberwiseEquiv_of_locallyLiftable_square hsq (isLocallyEssSurj_of_flat_lifts t hlift) hi

/-- The quotient of the character line over the equivariant point is the quotient of the affine
line on which the torus acts by the character. -/
theorem isFiberwiseEquiv_characterTotSpaceSnd_point
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantQuotientMap (equivariantChowCharacterTotSpace Pt χ)
      (equivariantChowCharacterAffineLine (k := k) χ)
      (equivariantChowCharacterTotSpaceSnd Pt χ)).IsFiberwiseEquiv :=
  isFiberwiseEquiv_equivariantQuotientMap _ (isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom
    (isTwoCartesian_swap (equivariantChowCharacterTotSpace_underlying_isTwoCartesian Pt χ))
    isFiberwiseEquiv_toPoint_point)

end HodgeAtoms.Stack
