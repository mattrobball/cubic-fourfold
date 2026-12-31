module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.quotient_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.kernel_comparison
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

/-- Given a factorization of a square-zero thickening through an intermediate
square-zero thickening and a prescribed quotient of the first comparison ideal,
the coefficient map and the quotient comparison produce the required
factorization of the ideal map. -/
theorem affineObstruction_quotient_map
    {U V Q : Scheme.{u}} [IsAffine U] [IsAffine V]
    {i : U ⟶ V} {j : U ⟶ Q} {k : Q ⟶ V}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (hk : IsSquareZeroThickening k) (h : j ≫ k = i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U))))
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (hei : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
        (op (I(U))) (ei x) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct V) (𝟙 _) pi
        (schemeEtaleRingEquiv V (𝟙 V) x.1))
    {N : SheafOfModules.{u + 1} (O(U))} (hN : N.IsQuasicoherent)
    (g : comparisonIdeal i ⟶ N) (hg : Function.Surjective (g.val.app (op (I(U)))))
    (he : ∀ x : RingHom.ker i.appTop.hom,
      k.appTop x.val = 0 ↔ g.val.app (op (I(U))) (ei x) = 0) :
    ∃ (a : comparisonIdeal i ⟶ comparisonIdeal j) (e : comparisonIdeal j ≅ N),
      (modulePullback _ _ (Morph (𝟙 U))).map a ≫
        squareZeroEtaleCoefficientMap hj hj (IsPushout.id_vert j).w.symm =
        squareZeroEtaleCoefficientMap hi hj ((Category.id_comp i).trans h.symm) ∧
      a ≫ e.hom = g := by
  obtain ⟨a, ha⟩ := (pushout_coefficient_iso hj hj (IsPushout.id_vert j) (comparisonIdeal i)).2
    (squareZeroEtaleCoefficientMap hi hj ((Category.id_comp i).trans h.symm))
  obtain ⟨pj⟩ := exists_terminalEtalePoint_of_schemeMap j
  obtain ⟨ej, hej⟩ := terminal_kernel_equiv hj pj
  have hz := (affineObstruction_terminal_ideal hj pj ej hej (𝟙 (comparisonIdeal j))).1
  have hv := affineObstruction_terminal_map hj hi k ((Category.id_comp i).trans h.symm)
    (IsPushout.id_vert j).w.symm a ha pj pi ej ei hej hei
  obtain ⟨e, hcomp⟩ := affineObstruction_quotient_comparison hi hj hk h ei ej hz a hv hN g hg he
  exact ⟨a, e, ha, hcomp⟩

/-- Given a square-zero thickening of affine schemes and a surjective
quasicoherent quotient of its comparison ideal, there is an intermediate affine
square-zero thickening realizing that quotient, together with the prescribed
coefficient comparison and kernel identification. -/
theorem affineObstruction_quotient_data {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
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
    {N : SheafOfModules.{u + 1} (O(U))} (hN : N.IsQuasicoherent)
    (g : comparisonIdeal i ⟶ N) (hg : Function.Surjective (g.val.app (op (I(U))))) :
    ∃ (Q : Scheme.{u}) (_ : IsAffine Q) (j : U ⟶ Q) (k : Q ⟶ V) (h : j ≫ k = i)
      (hj : IsSquareZeroThickening j) (_ : IsSquareZeroThickening k)
      (a : comparisonIdeal i ⟶ comparisonIdeal j) (e : comparisonIdeal j ≅ N),
      (modulePullback _ _ (Morph (𝟙 U))).map a ≫
        squareZeroEtaleCoefficientMap hj hj (IsPushout.id_vert j).w.symm =
        squareZeroEtaleCoefficientMap hi hj ((Category.id_comp i).trans h.symm) ∧
      a ≫ e.hom = g ∧
      ∀ x : RingHom.ker i.appTop.hom, k.appTop x.val = 0 ↔ g.val.app (op (I(U))) (ei x) = 0 := by
  obtain ⟨_, J, hJ, hval⟩ := affineObstruction_terminal_ideal hi pi ei hei g
  obtain ⟨Q, hQ, j, k, h, hj, hk, hker⟩ := affineObstruction_quotientThickening i hi J hJ
  have he : ∀ x : RingHom.ker i.appTop.hom,
      k.appTop x.val = 0 ↔ g.val.app (op (I(U))) (ei x) = 0 := by
    intro x
    change x.val ∈ RingHom.ker k.appTop.hom ↔ _
    rw [hker]
    exact hval x
  obtain ⟨a, e, ha, hcomp⟩ := affineObstruction_quotient_map hi hj hk h pi ei hei hN g hg he
  exact ⟨Q, hQ, j, k, h, hj, hk, a, e, ha, hcomp, he⟩

end HodgeAtoms.Stack
