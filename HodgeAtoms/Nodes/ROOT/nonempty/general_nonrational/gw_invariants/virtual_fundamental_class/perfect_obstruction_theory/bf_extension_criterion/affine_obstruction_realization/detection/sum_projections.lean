module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.sum_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_map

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

/-- The comparison ideal of a square-zero thickening maps compatibly to the comparison ideal
of the identity square of a pushout thickening along the identity of the source. -/
theorem affineObstruction_sumProjections_map_left
    {U V P : Scheme.{u}} [IsAffine U]
    (i : U ⟶ V) (l : U ⟶ P) (b : V ⟶ P) (hb : 𝟙 U ≫ l = i ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (hi : IsSquareZeroThickening i) (hl : IsSquareZeroThickening l) :
    ∃ g : comparisonIdeal l ⟶ comparisonIdeal i,
      ((modulePullback _ _ (Morph (𝟙 U))).map g ≫
          squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm =
        squareZeroEtaleCoefficientMap hl hi hb) :=
  (pushout_coefficient_iso hi hi (IsPushout.id_vert i) (comparisonIdeal l)).2
    (squareZeroEtaleCoefficientMap hl hi hb)

/-- The comparison ideal of a square-zero thickening maps compatibly to the comparison ideal
of the identity square of a pushout thickening along the identity of the source. -/
theorem affineObstruction_sumProjections_map_right
    {U W P : Scheme.{u}} [IsAffine U]
    (j : U ⟶ W) (l : U ⟶ P) (c : W ⟶ P) (hc : 𝟙 U ≫ l = j ≫ c)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (hj : IsSquareZeroThickening j) (hl : IsSquareZeroThickening l) :
    ∃ k : comparisonIdeal l ⟶ comparisonIdeal j,
      ((modulePullback _ _ (Morph (𝟙 U))).map k ≫
          squareZeroEtaleCoefficientMap hj hj (IsPushout.id_vert j).w.symm =
        squareZeroEtaleCoefficientMap hl hj hc) :=
  (pushout_coefficient_iso hj hj (IsPushout.id_vert j) (comparisonIdeal l)).2
    (squareZeroEtaleCoefficientMap hl hj hc)

/-- Two compatible comparison-ideal maps, together with the kernel equivalences for the two
summand thickenings and the sum thickening, intertwine the maps on the global kernels. -/
theorem affineObstruction_sumProjections_kernel_data
    {U V W P : Scheme.{u}} [IsAffine U]
    (i : U ⟶ V) (j : U ⟶ W) (l : U ⟶ P)
    (b : V ⟶ P) (c : W ⟶ P)
    (hb : 𝟙 U ≫ l = i ≫ b) (hc : 𝟙 U ≫ l = j ≫ c)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (hl : IsSquareZeroThickening l)
    (g : comparisonIdeal l ⟶ comparisonIdeal i)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫
        squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm =
      squareZeroEtaleCoefficientMap hl hi hb)
    (k : comparisonIdeal l ⟶ comparisonIdeal j)
    (hk : (modulePullback _ _ (Morph (𝟙 U))).map k ≫
        squareZeroEtaleCoefficientMap hj hj (IsPushout.id_vert j).w.symm =
      squareZeroEtaleCoefficientMap hl hj hc) :
    ∃ (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
      (ej : RingHom.ker j.appTop.hom ≃ (comparisonIdeal j).val.obj (op (I(U))))
      (el : RingHom.ker l.appTop.hom ≃ (comparisonIdeal l).val.obj (op (I(U)))),
      (∀ z : RingHom.ker l.appTop.hom,
        g.val.app (op (I(U))) (el z) =
          ei ⟨b.appTop.hom z.val, appTop_ker_map hb z⟩) ∧
      (∀ z : RingHom.ker l.appTop.hom,
        k.val.app (op (I(U))) (el z) =
          ej ⟨c.appTop.hom z.val, appTop_ker_map hc z⟩) := by
  obtain ⟨pi⟩ := exists_terminalEtalePoint_of_schemeMap i
  obtain ⟨pj⟩ := exists_terminalEtalePoint_of_schemeMap j
  obtain ⟨pl⟩ := exists_terminalEtalePoint_of_schemeMap l
  obtain ⟨ei, hei⟩ := terminal_kernel_equiv hi pi
  obtain ⟨ej, hej⟩ := terminal_kernel_equiv hj pj
  obtain ⟨el, hel⟩ := terminal_kernel_equiv hl pl
  have hg_ker := affineObstruction_terminal_map hi hl b hb
    (IsPushout.id_vert i).w.symm g hg pi pl ei el hei hel
  have hk_ker := affineObstruction_terminal_map hj hl c hc
    (IsPushout.id_vert j).w.symm k hk pj pl ej el hej hel
  exact ⟨ei, ej, el, hg_ker, hk_ker⟩

/-- Given a Baer addition pair property on the global kernels of two square-zero
thickenings of an affine scheme, the comparison ideal of the sum thickening maps
to both summand comparison ideals compatibly with the coefficient maps, and the
sum of the two resulting maps into any module is surjective on terminal sections. -/
theorem affineObstruction_sum_projections
    {U V W P : Scheme.{u}} [IsAffine U] [IsAffine V] [IsAffine W] [IsAffine P]
    (i : U ⟶ V) (j : U ⟶ W) (l : U ⟶ P)
    (b : V ⟶ P) (c : W ⟶ P)
    (hb : 𝟙 U ≫ l = i ≫ b) (hc : 𝟙 U ≫ l = j ≫ c)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (hpair : ∀ x : RingHom.ker i.appTop.hom, ∀ y : RingHom.ker j.appTop.hom,
      ∃! z : RingHom.ker l.appTop.hom,
        b.appTop.hom z.val = x.val ∧ c.appTop.hom z.val = y.val)
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (hl : IsSquareZeroThickening l)
    (N : SheafOfModules.{u + 1} (O(U)))
    (e : comparisonIdeal i ≅ N) (d : comparisonIdeal j ≅ N) :
    ∃ (g : comparisonIdeal l ⟶ comparisonIdeal i)
      (k : comparisonIdeal l ⟶ comparisonIdeal j),
      ((modulePullback _ _ (Morph (𝟙 U))).map g ≫
          squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm =
        squareZeroEtaleCoefficientMap hl hi hb) ∧
      ((modulePullback _ _ (Morph (𝟙 U))).map k ≫
          squareZeroEtaleCoefficientMap hj hj (IsPushout.id_vert j).w.symm =
        squareZeroEtaleCoefficientMap hl hj hc) ∧
      Function.Surjective ((g ≫ e.hom + k ≫ d.hom).val.app (op (I(U)))) :=
  Exists.elim (affineObstruction_sumProjections_map_left i l b hb hi hl) fun g hg =>
    Exists.elim (affineObstruction_sumProjections_map_right j l c hc hj hl) fun k hk =>
      Exists.elim (affineObstruction_sumProjections_kernel_data i j l b c hb hc hi hj hl
          g hg k hk) fun ei h1 =>
        Exists.elim h1 fun ej h2 =>
          Exists.elim h2 fun el h3 =>
            ⟨g, k, hg, hk, affineObstruction_sum_surjective i j l b c hb hc hpair
              ei ej el g k h3.1 h3.2 N e d⟩

end HodgeAtoms.Stack
