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

/-- The kernel of a map out of the conormal sheaf on the terminal chart
corresponds to an ideal of the thickening's global ring. -/
theorem affineObstruction_terminal_ideal {U V : Scheme.{u}} {j : U ⟶ V}
    (hj : IsSquareZeroThickening j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (p : ((Morph j).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U))))
    (e : RingHom.ker j.appTop.hom ≃ (comparisonIdeal j).val.obj (op (I(U))))
    (he : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose).val.app
        (op (I(U))) (e x) = cotangentPulledBackRingSections (Morph j).geometric
          (A := Struct V) (𝟙 _) p (schemeEtaleRingEquiv V (𝟙 V) x.1))
    {N : SheafOfModules.{u + 1} (O(U))} (g : comparisonIdeal j ⟶ N) :
    e 0 = 0 ∧ ∃ J : Ideal Γ(V, ⊤), J ≤ RingHom.ker j.appTop.hom ∧
      ∀ x : RingHom.ker j.appTop.hom, x.val ∈ J ↔ g.val.app (op (I(U))) (e x) = 0 := by
  let r := (cotangentPulledBackRingSections (Morph j).geometric (A := Struct V) (𝟙 _) p).comp
    (schemeEtaleRingEquiv V (𝟙 V)).toRingHom
  let m := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
    (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose
  let a := (m.val.app (op (I(U)))).hom
  let b := (g.val.app (op (I(U)))).hom
  have inj := (cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
    (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose_spec.2.1 (I(U))
  have hx : ∀ x, a (e x) = r x.val := he
  have ez : e 0 = 0 := inj ((hx 0).trans ((map_zero r).trans (map_zero a).symm))
  have ea : ∀ x y, e (x + y) = e x + e y := by
    intro x y
    apply inj
    change a (e (x + y)) = a (e x + e y)
    exact (hx (x + y)).trans ((map_add r x.val y.val).trans
      ((congrArg₂ (· + ·) (hx x).symm (hx y).symm).trans (a.map_add (e x) (e y)).symm))
  let J : Ideal Γ(V, ⊤) :=
    { carrier := {z | ∃ x : RingHom.ker j.appTop.hom, x.val = z ∧ b (e x) = 0}
      zero_mem' := ⟨0, rfl, by rw [ez, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl, h⟩ ⟨y, rfl, k⟩
        exact ⟨x + y, rfl, by rw [ea, map_add, h, k, zero_add]⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl, h⟩
        let s : (O(U)).obj.obj (op (I(U))) := (Morph j).structureMap.hom.app (op (I(U))) (r c)
        have es : e (c • x) = s • e x := by
          apply inj
          change a (e (c • x)) = a (s • e x)
          rw [hx]
          exact (map_mul r c x.val).trans
            ((congrArg (fun t => r c * t) (hx x).symm).trans (a.map_smul (r c) (e x)).symm)
        exact ⟨c • x, rfl, by rw [es, map_smul, h, smul_zero]⟩ }
  refine ⟨ez, J, ?_, fun x => ⟨?_, fun h => ⟨x, rfl, h⟩⟩⟩
  · rintro _ ⟨x, rfl, _⟩
    exact x.property
  · rintro ⟨y, hy, h⟩
    rwa [← Subtype.ext hy]

end HodgeAtoms.Stack
