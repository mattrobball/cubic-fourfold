module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator
public import HodgeAtoms.Nodes.«def».scheme_grr.node_recursion
import HodgeAtoms.Nodes.«def».scheme_grr.node_sheaf
import HodgeAtoms.Nodes.«def».scheme_grr.node_character
import HodgeAtoms.Nodes.«def».scheme_grr.character_iso
import HodgeAtoms.Nodes.«def».scheme_grr.line_classes
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.defined
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Kernel
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.RegularImmersion
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex
import Mathlib.Tactic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The structure sheaf of the nodes has Chern character given by the dualizing, hyperplane and
normal bundles. -/
@[blueprint "scheme_grr.nodal_log_character"]
theorem nodal_logCharacter {r m : ℕ} (D : NodalResolution X r m) [CompactSpace X] (g : Y ⟶ X)
    [LocallyOfFiniteType g] [CompactSpace Y] [IsClosedImmersion D.inc]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.dualizing)]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.normal)]
    [IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj D.hyper)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)] (p : ℕ)
    (hp : p ≠ 0) :
    (p.factorial : ℚ) • ((m : ℚ) • rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj D.hyper) p) -
        rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj D.normal) p)) =
      (-lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing)) ^ p -
        ((-1) ^ p * p.factorial : ℚ) •
          (rationalProperChowPushforward C (pullback.fst D.inc g ≫ D.inc ≫ sX) (g ≫ sX)
              (f := pullback.snd D.inc g)
              (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) ∘ₗ
            nodeChern
              (lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁))
              (lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
                ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)) p ∘ₗ
            regularGysinAlong C sX D.inc D.regular g) := by
  have arith : ∀ {M : Type u} [AddCommGroup M] [Module ℚ M] (w l n : M) (m f s : ℚ), f ≠ 0 →
      (s = 1 ∨ s = -1) →
      f • (m • l - n) = s • w - (s * f) • (f⁻¹ • w - m • s • l + s • n) := by
    intro M _ _ w l n m f s hf hs
    have hff := mul_inv_cancel₀ hf
    rcases hs with rfl | rfl <;> match_scalars <;>
      first | ring1 | linear_combination hff | linear_combination -hff
  have flf : ∀ {T : Scheme.{u}} {E : T.Modules} (n : ℕ),
      IsFiniteLocallyFreeOfRank.{u, u, u} E n → IsFiniteLocallyFree.{u, u, u} E := fun n h =>
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ n
  have ofI : ∀ {T : Scheme.{u}} {E F : T.Modules}, (E ≅ F) → IsFiniteLocallyFree.{u, u, u} E →
      IsFiniteLocallyFree.{u, u, u} F := fun e h =>
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e
  have pb : ∀ {T U : Scheme.{u}} (h : T ⟶ U) (E : U.Modules), IsFiniteLocallyFree.{u, u, u} E →
      IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback h).obj E) := fun h E hE =>
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme h E hE
  have hN := flf r D.normal_rank
  have hL := flf 1 D.hyper_rank
  have hW := flf 1 D.dualizing_rank
  have hdN := isFiniteLocallyFree_dualSheaf D.normal hN
  have hdL := isFiniteLocallyFree_dualSheaf D.hyper hL
  have hdN' := isFiniteLocallyFree_dualSheaf ((Scheme.Modules.pullback g).obj D.normal) inferInstance
  have hdL' := isFiniteLocallyFree_dualSheaf ((Scheme.Modules.pullback g).obj D.hyper) inferInstance
  have hU : IsFiniteLocallyFree.{u, u, u} (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    flf 1 (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit X)
  have hOZ : IsFiniteLocallyFree.{u, u, u}
      (SheafOfModules.unit D.nodes.ringCatSheaf : D.nodes.Modules) :=
    flf 1 (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit D.nodes)
  have r1 := D.left_rank
  have r3 := D.right_rank
  have b1 := flf 1 D.left_rank
  have b3 := flf 1 D.right_rank
  have rW : IsFiniteLocallyFreeOfRank.{u, u, u} ((Scheme.Modules.pullback g).obj D.dualizing) 1 :=
    have := D.dualizing_rank
    isFiniteLocallyFreeOfRank_pullback_obj g D.dualizing 1
  have hc1 : IsFiniteLocallyFree.{u, u, u} D.conormalSeq.X₁ := ofI D.conormalIso.symm hdN
  have hE : IsFiniteLocallyFree.{u, u, u}
      (⨁ fun _ : Fin m => dualSheaf D.hyper : X.Modules) :=
    isFiniteLocallyFree_biproduct m (Fintype.card_fin m) _ fun _ => hdL
  have he2 : IsFiniteLocallyFree.{u, u, u} D.eulerSeq.X₂ := ofI D.eulerIso.symm hE
  have he3 : IsFiniteLocallyFree.{u, u, u} D.eulerSeq.X₃ := ofI D.eulerUnit.symm hU
  have hc2 : IsFiniteLocallyFree.{u, u, u} D.conormalSeq.X₂ := ofI D.ambientIso
    (Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact D.eulerSeq D.euler_exact he2 he3)
  let S : ShortComplex X.Modules := ShortComplex.mk D.nodeSeq.f (D.nodeSeq.g ≫ D.nodeIso.hom)
    (by rw [← Category.assoc, D.nodeSeq.zero, zero_comp])
  have hS : S.ShortExact := ShortComplex.shortExact_of_iso (S₁ := D.nodeSeq) (S₂ := S)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) D.nodeIso (by simp [S]) (by simp [S]))
    D.node_exact
  have hs2 : IsFiniteLocallyFree.{u, u, u} S.X₂ := ofI D.dualizingIso.symm hW
  have hperf : Stacks.AlgebraicGeometry.Perfect D.inc :=
    Stacks.AlgebraicGeometry.perfect_of_isRegularImmersion D.inc D.regular.isRegularImmersion
  have hQ := pushforwardBundleDefined C sX D.inc
    (SheafOfModules.unit D.nodes.ringCatSheaf : D.nodes.Modules)
  have p1 := pb g _ hc1
  have p2 := pb g _ he2
  have p3 := pb g _ hs2
  have pdL := pb g _ hdL
  have key := nodeSheaf_chernCharacter C sX g D.conormalSeq D.eulerSeq S D.conormal_exact
    D.euler_exact hS D.ambientIso D.differentialIso D.eulerUnit hQ p
  have key2 := nodeCharacter C sX D.inc D.regular g D.branchSeq D.branch_exact D.branchIso hQ p
  have c1 := chernCharacter_iso C (g ≫ sX) _ _ ((Scheme.Modules.pullback g).mapIso D.conormalIso ≪≫
    Stacks.FundamentalGroup.pullbackDualSheafIso g D.normal hN) p
  have cd1 := chernCharacter_dual C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.normal) p
  have cd2 := chernCharacter_dual C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.hyper) p
  have hEg : IsFiniteLocallyFree.{u, u, u} (⨁ fun _ : Fin m =>
      dualSheaf ((Scheme.Modules.pullback g).obj D.hyper) : Y.Modules) :=
    isFiniteLocallyFree_biproduct m (Fintype.card_fin m) _ fun _ => hdL'
  have c2 := chernCharacter_iso C (g ≫ sX) _ _ ((Scheme.Modules.pullback g).mapIso D.eulerIso ≪≫
    (Scheme.Modules.pullback g).mapBiproduct (fun _ : Fin m => dualSheaf D.hyper) ≪≫
    biproduct.mapIso fun _ : Fin m =>
      Stacks.FundamentalGroup.pullbackDualSheafIso g D.hyper hL) p
  have c2' := chernCharacter_copies C (g ≫ sX)
    (dualSheaf ((Scheme.Modules.pullback g).obj D.hyper)) m p
  have c3 := chernCharacter_iso C (g ≫ sX) _ _ ((Scheme.Modules.pullback g).mapIso D.dualizingIso) p
  have c3' := chernCharacter_line C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing) p
  have hc3 : rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
      (chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj S.X₂) p) =
      ((p.factorial : ℚ)⁻¹) •
        lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing) ^ p :=
    (congrArg _ c3).trans c3'
  rw [key2, hc3, c1, cd1, c2, c2', map_smul, cd2, ite_eq_right hp, add_zero] at key
  rw [key]
  have hf : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  rw [← neg_one_smul ℚ (lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing)),
    smul_pow]
  generalize lineCap C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.dualizing) ^ p = w
  generalize rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
    (chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.hyper) p) = l
  generalize rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
    (chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj D.normal) p) = n
  exact arith w l n m _ _ hf (neg_one_pow_eq_or ℚ p)

end HodgeAtoms.SchemeGRR
