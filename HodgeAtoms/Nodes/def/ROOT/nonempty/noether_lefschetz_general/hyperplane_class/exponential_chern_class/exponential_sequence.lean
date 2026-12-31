module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.CategoryTheory.Sites.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

include manifold in
set_option backward.isDefEq.respectTransparency false in
/-- The exponential sequence `0 → Z_Y → O_Y → O_Y^* → 0` of sheaves of abelian groups on a complex
manifold `Y`, as a short complex `Z_Y ⟶ O_Y ⟶ O_Y^*`. Here `Z_Y` is Mathlib's constant sheaf with
value `ℤ` (the sheaf of locally constant integer functions); the first map is the inclusion of
the constants `ℤ → O_Y(Y)`, extended over the constant sheaf by its universal property (adjunction
with global sections); the second map is `f ↦ exp (2πi f)`, whose values are holomorphic units
with inverse `exp (-2πi f)`. The composite is zero because `exp (2πi n) = 1` for `n ∈ ℤ`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence"]
noncomputable def exponentialSequence :
    ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}) :=
  let F := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y
  let O := (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj
    F
  let Z : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0} :=
    (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ))
  let expUnit : ∀ U : (Opens Y)ᵒᵖ, F.obj.obj U → (F.obj.obj U)ˣ := by
    intro U f
    let t : U.unop → ℂ := fun x => 2 * Real.pi * Complex.I * f x
    have ht : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω t :=
      contMDiff_const.mul (TauCeti.holomorphicStructureSheaf.contMDiff f)
    let val : F.obj.obj U :=
      TauCeti.holomorphicStructureSheaf.ofContMDiff (fun x => Complex.exp (t x))
        (Complex.contDiff_exp.contMDiff.comp ht)
    let inv : F.obj.obj U :=
      TauCeti.holomorphicStructureSheaf.ofContMDiff (fun x => Complex.exp (-t x))
        (Complex.contDiff_exp.contMDiff.comp ht.neg)
    have h : val * inv = 1 := by
      apply TauCeti.holomorphicStructureSheaf.ext
      intro x
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        TauCeti.holomorphicStructureSheaf.one_apply]
      dsimp only [val, inv]
      erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
        TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    exact ⟨val, inv, h, (mul_comm inv val).trans h⟩
  have expUnit_apply (U : (Opens Y)ᵒᵖ) (f : F.obj.obj U) (x : U.unop) :
      (expUnit U f).val x = Complex.exp (2 * Real.pi * Complex.I * f x) :=
    TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ x
  let expHom (U : (Opens Y)ᵒᵖ) : F.obj.obj U →+ Additive (F.obj.obj U)ˣ :=
    { toFun := fun f => Additive.ofMul (expUnit U f)
      map_zero' := Units.ext (TauCeti.holomorphicStructureSheaf.ext fun x => by
        change (expUnit U 0).val x = (1 : F.obj.obj U) x
        rw [expUnit_apply, TauCeti.holomorphicStructureSheaf.zero_apply,
          TauCeti.holomorphicStructureSheaf.one_apply, mul_zero, Complex.exp_zero])
      map_add' := fun f g => Units.ext (TauCeti.holomorphicStructureSheaf.ext fun x => by
        change (expUnit U (f + g)).val x = ((expUnit U f).val * (expUnit U g).val) x
        rw [TauCeti.holomorphicStructureSheaf.mul_apply, expUnit_apply, expUnit_apply,
          expUnit_apply, TauCeti.holomorphicStructureSheaf.add_apply, mul_add, Complex.exp_add]) }
  let e : O ⟶ (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj F :=
    ⟨{ app := fun U => AddCommGrpCat.ofHom (expHom U)
       naturality := fun U V h => by
         apply AddCommGrpCat.hom_ext
         apply AddMonoidHom.ext
         intro f
         apply Units.ext
         apply TauCeti.holomorphicStructureSheaf.ext
         intro x
         change (expUnit V (F.obj.map h f)).val x = F.obj.map h (expUnit U f).val x
         rw [expUnit_apply, TauCeti.holomorphicStructureSheaf.map_apply,
           TauCeti.holomorphicStructureSheaf.map_apply, expUnit_apply] }⟩
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of Y))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat hT
  let constants : ULift.{0} ℤ →+ F.obj.obj (op (⊤_ (Opens (TopCat.of Y)))) :=
    AddMonoidHom.mk'
      (fun n => algebraMap ℂ _ (n.down : ℂ))
      (fun a b => by
        change algebraMap ℂ _ (((a.down + b.down : ℤ) : ℂ)) = _
        rw [Int.cast_add, map_add])
  let φ : AddCommGrpCat.of (ULift.{0} ℤ) ⟶ O.obj.obj (op (⊤_ (Opens (TopCat.of Y)))) :=
    AddCommGrpCat.ofHom constants
  let ι : Z ⟶ O := (adj.homEquiv _ _).symm φ
  ShortComplex.mk ι e (by
    have h1 := adj.homEquiv_naturality_right_symm (X := AddCommGrpCat.of (ULift.{0} ℤ))
      (Y := O) (Y' := (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)) φ e
    have h2 : φ ≫ ((sheafSections (Opens.grothendieckTopology (TopCat.of Y))
        AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of Y))))).map e = 0 := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      apply Units.ext
      apply TauCeti.holomorphicStructureSheaf.ext
      intro x
      change (expUnit _ (φ.hom n)).val x = (1 : F.obj.obj _) x
      rw [expUnit_apply]
      change Complex.exp (2 * Real.pi * Complex.I *
        (algebraMap ℂ (F.obj.obj _) (n.down : ℂ)) x) = (1 : F.obj.obj _) x
      rw [TauCeti.holomorphicStructureSheaf.algebraMap_apply,
        TauCeti.holomorphicStructureSheaf.one_apply]
      rw [mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    refine Eq.trans h1.symm ?_
    rw [h2]
    exact map_zero (adj.homAddEquiv (AddCommGrpCat.of (ULift.{0} ℤ))
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj F)).symm)

end HodgeAtoms
