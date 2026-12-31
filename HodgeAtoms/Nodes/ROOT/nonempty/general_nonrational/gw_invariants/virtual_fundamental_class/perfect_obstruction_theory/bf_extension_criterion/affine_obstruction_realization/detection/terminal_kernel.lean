module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.terminal_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening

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

/-- Identify the ideal sections by their actual values in the inverse image ring. -/
theorem terminal_kernel_equiv {U V : Scheme.{u}} {j : U ⟶ V} (hj : IsSquareZeroThickening j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (p : ((Morph j).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U)))) :
    let m := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose
    ∃ e : RingHom.ker j.appTop.hom ≃ (comparisonIdeal j).val.obj (op (I(U))),
      ∀ x, m.val.app (op (I(U))) (e x) =
        cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p
          (schemeEtaleRingEquiv V (𝟙 V) x.1) := by
  intro m
  have : IsClosedImmersion j := hj.1
  obtain ⟨hp, hc⟩ := (thickening_pullbackSections_identity j
    (HodgeAtoms.surjective_of_isNilpotent_ker j ⟨2, hj.2⟩).surj).2 p
  let r := cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p
  have hm := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
    (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose_spec
  have inj := hm.2.1 (I(U))
  have ran := hm.2.2.1 (I(U))
  have exists_pre : ∀ x : RingHom.ker j.appTop.hom, ∃ y : (comparisonIdeal j).val.obj (op (I(U))),
      m.val.app (op (I(U))) y = r (schemeEtaleRingEquiv V (𝟙 V) x.1) := by
    intro x
    apply (ran (r (schemeEtaleRingEquiv V (𝟙 V) x.1))).mp
    exact (hc _).trans ((congrArg (schemeEtaleRingEquiv U (𝟙 U))
      (RingHom.mem_ker.mp x.2)).trans (map_zero (schemeEtaleRingEquiv U (𝟙 U))))
  choose f hf using exists_pre
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro x y e
    apply Subtype.ext
    apply (schemeEtaleRingEquiv V (𝟙 V)).injective
    apply hp.1
    exact (hf x).symm.trans ((congrArg (m.val.app (op (I(U)))) e).trans (hf y))
  · intro y
    obtain ⟨z, hz⟩ := hp.2 (m.val.app (op (I(U))) y)
    obtain ⟨x, rfl⟩ := (schemeEtaleRingEquiv V (𝟙 V)).surjective z
    have hx : x ∈ RingHom.ker j.appTop.hom := by
      rw [RingHom.mem_ker]
      apply (schemeEtaleRingEquiv U (𝟙 U)).injective
      exact (hc x).symm.trans (((ran _).mpr ⟨y, hz.symm⟩).trans (map_zero (schemeEtaleRingEquiv U (𝟙 U))).symm)
    exact ⟨⟨x, hx⟩, inj ((hf _).trans hz)⟩

end HodgeAtoms.Stack
