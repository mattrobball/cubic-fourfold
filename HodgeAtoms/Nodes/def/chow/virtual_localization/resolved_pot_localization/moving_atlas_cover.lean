module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover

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
set_option backward.isDefEq.respectTransparency false

/-- The atlas covering property is independent of the proof of finite presentation. -/
theorem quotientAtlas_fppf_cover_with_instance (W : FppfSliceStack Pt)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) W.val) :
    ∀ [h : LocallyOfFinitePresentation (Tgrp).X.hom]
      (x : (stackActionQuotient Tgrp W A).X.toSchPseudofunctor.CoGrothendieck),
    ∃ (y : (OnBase W).X.toSchPseudofunctor.CoGrothendieck)
      (f : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap Tgrp W A).left).obj y ⟶ x),
      Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base := by
  let std : LocallyOfFinitePresentation (Tgrp).X.hom := inferInstance
  intro h
  cases Subsingleton.elim std h
  exact stackActionQuotientAtlasMap_fppf_cover W A

end HodgeAtoms.Stack
