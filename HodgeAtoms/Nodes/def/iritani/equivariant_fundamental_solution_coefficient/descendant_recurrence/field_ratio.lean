module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "fib" K:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op (pt K)))
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

set_option backward.isDefEq.respectTransparency false in
/-- At a field object every nonzero section of a stack line generates the fibre. -/
theorem stackLine_field_smul_surjective (P : StackFiniteLocallyFreeModule Q)
    {K : Type u} [Field K] (x : fib K)
    (hP : ∀ t, (P.pullback ⟨pt K,x⟩).rank t = 1)
    (s : P.carrier.val.obj (op (⟨pt K,x⟩ : tot))) (hs : s ≠ 0) :
    Function.Surjective fun c : (ringQ).obj.obj (op (⟨pt K,x⟩ : tot)) => c • s := by
  let y : tot := ⟨pt K,x⟩
  obtain ⟨e'⟩ := nonempty_trivial_iso_of_rank_one_spec_field (P.pullback y) hP
  let e : 𝟙_ y.base.Modules ≅ (P.pullback y).obj := (InvertibleSheaf.trivialObjIsoUnit y.base).symm ≪≫ (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso e'

  let a := (P.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
  let b := ((Scheme.Modules.pullbackId y.base).hom.app (P.pullback y).obj).val.app (op ⊤)
  let d := e.inv.val.app (op ⊤)
  let m : P.carrier.val.obj (op y) → Γ(y.base, ⊤) := fun u => d (b (a u))
  have inj : Function.Injective m := by
    apply Function.LeftInverse.injective (g := fun r =>
      (P.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
        (((Scheme.Modules.pullbackId y.base).inv.app (P.pullback y).obj).val.app (op ⊤)
          (e.hom.val.app (op ⊤) r)))
    intro u
    have h₁ : e.hom.val.app (op ⊤) (d (b (a u))) = b (a u) :=
      congrArg (fun α => α.val.app (op ⊤) (b (a u))) e.inv_hom_id
    have h₂ : ((Scheme.Modules.pullbackId y.base).inv.app (P.pullback y).obj).val.app
        (op ⊤) (b (a u)) = a u :=
      congrArg (fun α => α.val.app (op ⊤) (a u))
        ((Scheme.Modules.pullbackId y.base).hom_inv_id_app (P.pullback y).obj)
    dsimp only [m]
    rw [h₁,h₂]
    exact congrArg (fun α => α.app (op (Over.mk (𝟙 y))) u) (P.pullbackIso y).hom_inv_id
  have hzero : m 0 = 0 := by
    dsimp only [m]
    rw [map_zero, map_zero, map_zero]
  let j : Γ(y.base, ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  have hn : j (m s) ≠ 0 := fun h => hs (inj (j.injective (by rw [hzero, map_zero, h])))
  intro v
  let c := j.symm (j (m v) / j (m s))
  refine ⟨c, inj ?_⟩
  have sm : m (c • s) = c * m s := by
    dsimp only [m]
    rw [a.hom.map_smul, b.hom.map_smul, d.hom.map_smul]
    rfl
  apply j.injective
  rw [sm, map_mul, RingEquiv.apply_symm_apply, div_mul_cancel₀ _ hn]

end HodgeAtoms.Stack
