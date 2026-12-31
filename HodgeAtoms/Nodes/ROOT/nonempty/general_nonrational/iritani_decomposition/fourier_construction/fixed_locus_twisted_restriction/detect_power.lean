module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_power
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import Mathlib.Analysis.Complex.Basic
public section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- A power acting trivially on a line over a complex point detects the
corresponding power of the scalar on an isomorphic bundle. -/
theorem bigJFixed_detect_power {A : StackInGroupoids.{0}} (L B : StackFiniteLocallyFreeModule A)
    (e : L.carrier ≅ B.carrier) (x : A.toSchPseudofunctor.obj ⟨op S⟩) :
    let z : A.toSchPseudofunctor.CoGrothendieck := ⟨S,x⟩
    ∀ (_ : ∀ t, (L.pullback z).rank t = 1) (a : z ⟶ z) (ha : a.base = 𝟙 S) (r : Γ(S, ⊤)) (m : ℕ),
    bigJFixed_scalar_action B a ha r →
    (∀ s, (fun t => L.carrier.val.map a.op t)^[m] s = s) → r ^ m = 1 := by
  intro z hL a ha r m h hp
  have act : ∀ s, L.carrier.val.map a.op s = gammaSmul' L r s := by
    intro s
    have cancel (w : L.carrier.val.obj (op z)) :
        e.inv.val.app (op z) (e.hom.val.app (op z) w) = w :=
      congrArg (fun f => f.val.app (op z) w) e.hom_inv_id
    apply_fun e.hom.val.app (op z) using Function.LeftInverse.injective cancel
    rw [carrierMap_gammaSmul' e.hom, ← bigJFixed_carrier_scalar B a ha r h]
    exact congrArg (fun f => f s) (e.hom.val.naturality a.op)
  have fixed (s : L.carrier.val.obj (op z)) : gammaSmul' L (r ^ m) s = s :=
    (bigJFixed_scalar_power L a r act m s).symm.trans (hp s)
  obtain ⟨t⟩ := nonempty_trivial_iso_of_rank_one_spec_field (L.pullback z) hL
  let j : 𝟙_ z.base.Modules ≅ (L.pullback z).obj :=
    (InvertibleSheaf.trivialObjIsoUnit z.base).symm ≪≫ (Scheme.Modules.isFiniteLocallyFree z.base).ι.mapIso t
  let k := j ≪≫ (Scheme.Modules.pullbackId z.base).symm.app (L.pullback z).obj
  let u := op (Over.mk (𝟙 z))
  let v := (k.hom.val.app (op ⊤)) (1 : Γ(S, ⊤))
  let s := (L.pullbackIso z).inv.app u v
  have hv : (L.pullbackIso z).hom.app u s = v :=
    congrArg (fun f => f.app u v) (L.pullbackIso z).inv_hom_id
  have hs := fixed s
  rw [gammaSmul'_def] at hs
  have he := congrArg (fun w => (L.pullbackIso z).hom.app u w) hs
  dsimp only at he
  rw [map_smul, hv] at he
  have hk := congrArg (fun w => k.inv.val.app (op ⊤) w) he
  have hi : k.inv.val.app (op ⊤) v = (1 : Γ(S, ⊤)) :=
    congrArg (fun f => f.val.app (op ⊤) (1 : Γ(S, ⊤))) k.hom_inv_id
  dsimp only at hk
  rw [map_smul, hi] at hk
  exact (mul_one (r ^ m)).symm.trans hk
end HodgeAtoms
