module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.power_field_weight
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.field_ratio
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MonoidalCategory

theorem contact_power_scalar {Q : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule Q)
    (hL : ∀ y t, (L.pullback y).rank t = 1)
    {K : Type} [Field K] (x : Q.toSchPseudofunctor.obj ⟨op (pt K)⟩) :
    let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨pt K,x⟩
    ∀ (t : y ⟶ y), t.base = 𝟙 _ → ∀ r : K, r ≠ 0 →
      (∀ v, L.carrier.val.map t.op v = specSectionScalar (Q := Q) x r • v) →
      ∀ (m : ℕ) (b : (stackLineNatPow L m).carrier.val.obj (op y)),
        (stackLineNatPow L m).carrier.val.map t.op b =
          specSectionScalar (Q := Q) x (r ^ m) • b := by
  intro y t ht r hr h m b
  obtain ⟨e'⟩ := nonempty_trivial_iso_of_rank_one_spec_field (L.pullback y) (hL y)
  let e : 𝟙_ y.base.Modules ≅ (L.pullback y).obj :=
    (InvertibleSheaf.trivialObjIsoUnit y.base).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso e'
  let a := e.hom.val.app (op ⊤)
  let d := ((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
  let p := (L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
  let v : L.carrier.val.obj (op y) := p (d (a (1 : Γ(y.base, ⊤))))
  have hv : v ≠ 0 := by
    intro hz
    have hp : (L.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) v = d (a (1 : Γ(y.base, ⊤))) :=
      congrArg (fun α => α.app (op (Over.mk (𝟙 y))) (d (a (1 : Γ(y.base, ⊤))))) (L.pullbackIso y).inv_hom_id
    have hd : ((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app
        (op ⊤) (d (a (1 : Γ(y.base, ⊤)))) = a (1 : Γ(y.base, ⊤)) :=
      congrArg (fun α => α.val.app (op ⊤) (a (1 : Γ(y.base, ⊤))))
        ((Scheme.Modules.pullbackId y.base).inv_hom_id_app (L.pullback y).obj)
    have ha : e.inv.val.app (op ⊤) (a (1 : Γ(y.base, ⊤))) = (1 : Γ(y.base, ⊤)) :=
      congrArg (fun α => α.val.app (op ⊤) (1 : Γ(y.base, ⊤))) e.hom_inv_id
    rw [hz, map_zero] at hp
    rw [← hp, map_zero] at hd
    rw [← hd, map_zero] at ha
    apply (zero_ne_one : (0 : K) ≠ 1)
    apply (specSectionScalar (Q := Q) x).injective
    rw [map_zero, map_one]
    exact ha
  obtain ⟨s,hs,hs'⟩ := stackLineNatPow_field_vector Q L hL K x m v hv
  let j := specSectionScalar (Q := Q) x
  let u := Units.map j.toMonoidHom (Units.mk0 r hr)
  have eq := hs' K x (𝟙 y) t u (by rw [op_id, L.carrier.val.map_id]; exact h v)
  let P := stackLineNatPow L m
  have he : P.carrier.val.map t.op s = j (r ^ m) • s := by
    rw [op_id, P.carrier.val.map_id, Units.val_pow_eq_pow_val] at eq
    rw [map_pow]
    exact eq
  obtain ⟨c,hc⟩ := stackLine_field_smul_surjective P x (stackLineNatPow_rank_one L hL m y) s hs b
  obtain ⟨l,hl⟩ := j.surjective c
  subst c
  subst b
  have ht' : t.base = Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
    rw [ht]
    exact (Spec.map_id _).symm
  refine (specSectionScalar_map P t (RingHom.id K) ht' l s).trans ?_
  exact (congrArg (fun a : P.carrier.val.obj (op y) => j l • a) he).trans
    (by rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul])

end HodgeAtoms.Stack
