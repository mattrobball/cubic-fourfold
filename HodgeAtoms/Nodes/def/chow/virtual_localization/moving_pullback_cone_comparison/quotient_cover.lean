module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.quotient_torsor
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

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
/-- The tests of the quotient by a split torus which come from the atlas cover every test. -/
theorem stackActionQuotientAtlasMap_fppf_cover (W : FppfSliceStack Pt)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) W.val)
    (x : (stackActionQuotient Tgrp W A).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ (y : (OnBase W).X.toSchPseudofunctor.CoGrothendieck)
      (f : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap Tgrp W A).left).obj y ⟶ x),
      Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base := by
  let Q := (stackActionQuotient Tgrp W A).X
  let t : StackInGroupoids.Hom (OnBase W).X Q := (stackActionQuotientAtlasMap Tgrp W A).left
  let a : StackInGroupoids.Hom (schemeStack x.base) Q :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} Q.toSchPseudofunctor x.base x.fiber
  obtain ⟨E, π, b, hs, hd, sq⟩ := exists_quotientAtlas_torsor W A a
  obtain ⟨c, -⟩ := exists_twoCartesianCell sq
  have hsm : Smooth π := SmoothOfRelativeDimension.smooth r π
  have he : 𝟙 E ≫ π = π := Category.id_comp π
  let z : (schemeStack E).toSchPseudofunctor.obj ⟨op E⟩ := ⟨⟨𝟙 E⟩⟩
  let m : (t.app ⟨op E⟩).toFunctor.obj ((b.app ⟨op E⟩).toFunctor.obj z) ⟶
      (Q.toSchPseudofunctor.map (𝟙 E ≫ π).op.toLoc).toFunctor.obj x.fiber :=
    cellAt c.hom ⟨op E⟩ z
  exact ⟨⟨E, (b.app ⟨op E⟩).toFunctor.obj z⟩, ⟨π, m ≫ eqToHom (congrArg
    (fun h : E ⟶ x.base => (Q.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x.fiber) he)⟩,
    inferInstance, inferInstance, hs⟩

end HodgeAtoms.Stack
