module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.terminal_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back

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

/-- Injectivity of the chosen kernel inclusion on sections of the comparison ideal. -/
theorem terminal_kernel_section_injective {T T' : Scheme.{u}} {i : T ⟶ T'}
    (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    (x y : (comparisonIdeal i).val.obj (op (I(T)))) :
    let m := (cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    m.val.app (op (I(T))) x = m.val.app (op (I(T))) y → x = y := by
  intro m h
  exact (cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose_spec.2.1
      (I(T)) h

/-- A map of kernel sections inducing the pushout map on global functions is bijective. -/
theorem terminal_kernel_bijective_of_appTop
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    [IsAffineHom a] (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (h : IsPushout i a b j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    (c : (comparisonIdeal j).val.obj (op (I(U))) → (comparisonIdeal i).val.obj (op (I(T))))
    (hc : ∀ (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(T'))))).obj.obj (op (I(T))))
    (pj : ((Morph j).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U'))))).obj.obj (op (I(U))))
    (z : Γ(U', ⊤)) (x : (comparisonIdeal j).val.obj (op (I(U)))),
    let mi := (cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    let mj := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose
    mj.val.app (op (I(U))) x =
      cotangentPulledBackRingSections (Morph j).geometric (A := Struct U') (𝟙 _) pj
        (schemeEtaleRingEquiv U' (𝟙 U') z) →
      mi.val.app (op (I(T))) (c x) =
        cotangentPulledBackRingSections (Morph i).geometric (A := Struct T') (𝟙 _) pi
          (schemeEtaleRingEquiv T' (𝟙 T') (b.appTop z))) :
    Function.Bijective c := by
  obtain ⟨pi⟩ := exists_terminalEtalePoint_of_schemeMap i
  obtain ⟨pj⟩ := exists_terminalEtalePoint_of_schemeMap j
  obtain ⟨ei, hei⟩ := terminal_kernel_equiv hi pi
  obtain ⟨ej, hej⟩ := terminal_kernel_equiv hj pj
  let f := fun x : RingHom.ker j.appTop.hom =>
    (⟨b.appTop x.1, appTop_ker_map h.w.symm x⟩ : RingHom.ker i.appTop.hom)
  have hsq : ∀ x, c (ej x) = ei (f x) := by
    intro x
    have hx := hc pi pj x.1 (ej x) (hej x)
    have hy := hei (f x)
    exact terminal_kernel_section_injective hi (c (ej x)) (ei (f x)) (hx.trans hy.symm)
  have he : c ∘ ej = ei ∘ f := funext hsq
  apply (ej.bijective.of_comp_iff c).mp
  rw [he]
  exact ei.bijective.comp (pushout_appTop_ker_bijective hi h)

end HodgeAtoms.Stack
