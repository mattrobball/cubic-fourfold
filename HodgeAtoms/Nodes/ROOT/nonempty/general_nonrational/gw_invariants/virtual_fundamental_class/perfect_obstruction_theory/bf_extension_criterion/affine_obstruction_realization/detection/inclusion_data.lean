module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.kernel_comparison
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- The ideal on the pushout identifies with the prescribed submodule and
its coefficient map realizes the given inclusion. -/
theorem affineObstruction_inclusion_data {U V W Q : Scheme.{u}} [IsAffine U]
    {i : U ⟶ V} (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U))))
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (hei : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
        (op (I(U))) (ei x) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct V) (𝟙 _) pi
        (schemeEtaleRingEquiv V (𝟙 V) x.1))
    {l : U ⟶ W} {b : V ⟶ W} (hl : IsSquareZeroThickening l) (h : i ≫ b = l)
    {N : SheafOfModules.{u + 1} (O(U))} (hN : N.IsQuasicoherent)
    (f : N ⟶ comparisonIdeal i) (hf : Function.Injective (f.val.app (op (I(U)))))
    (k : Q ⟶ V)
    (he : ∀ x : RingHom.ker i.appTop.hom, k.appTop x.val = 0 ↔ ∃ y, f.val.app (op (I(U))) y = ei x)
    (hp : ∀ x, k.appTop x = 0 ↔ ∃! y : RingHom.ker l.appTop.hom, b.appTop y.val = x)
    (hb : ∀ y : RingHom.ker l.appTop.hom, k.appTop (b.appTop y.val) = 0) :
    ∃ (a : comparisonIdeal l ⟶ comparisonIdeal i) (e : comparisonIdeal l ≅ N),
      (modulePullback _ _ (Morph (𝟙 U))).map a ≫
        squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm =
        squareZeroEtaleCoefficientMap hl hi ((Category.id_comp l).trans h.symm) ∧
      e.hom ≫ f = a := by
  obtain ⟨a, ha⟩ := (pushout_coefficient_iso hi hi (IsPushout.id_vert i) (comparisonIdeal l)).2
    (squareZeroEtaleCoefficientMap hl hi ((Category.id_comp l).trans h.symm))
  obtain ⟨pl⟩ := exists_terminalEtalePoint_of_schemeMap l
  obtain ⟨el, hel⟩ := terminal_kernel_equiv hl pl
  have hv := affineObstruction_terminal_map hi hl b ((Category.id_comp l).trans h.symm)
    (IsPushout.id_vert i).w.symm a ha pi pl ei el hei hel
  obtain ⟨e, hcomp⟩ := affineObstruction_inclusion_comparison hl h ei el a hv hN f hf k he hp hb
  exact ⟨a, e, ha, hcomp⟩

end HodgeAtoms.Stack
