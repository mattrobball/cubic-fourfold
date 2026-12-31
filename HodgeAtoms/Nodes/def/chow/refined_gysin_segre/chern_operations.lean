module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.naturality
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.segre_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_tautological_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_model

/-! # Refined Gysin pullback commutes with Segre and Chern operations -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The étale module of the line on the projective bundle of `F` comes from a locally free module
of rank one. -/
private theorem exists_rankOne_of_projectiveBundle_line {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (P : StackOver (Spec (CommRingCat.of K)))
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (hP : P = stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF))
    (hL : HEq L (stackFiniteLocallyFree_toEtale
      (stackTautologicalLineSubbundle Y hY F hF).twisting)) :
    ∃ M : StackFiniteLocallyFreeModule P.X,
      (∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (M.pullback x).rank s = 1) ∧
        L = stackFiniteLocallyFree_toEtale M := by
  subst hP
  exact ⟨(stackTautologicalLineSubbundle Y hY F hF).twisting,
    (stackTautologicalLineSubbundle Y hY F hF).twisting_rank_eq, eq_of_heq hL⟩

/-- Degree bookkeeping: a family of maps lowering the degree by `d`, applied to a class known up to
transport of its degree. -/
private theorem rationalChowReindex_apply_eq_of_cast_eq {X W : StackInGroupoids.{u}} (d : ℤ)
    (G : ∀ a : ℤ, rationalChowGroup X a →ₗ[ℚ] rationalChowGroup W (a - d)) {a b c c' : ℤ}
    (h₁ : a = b) (h₃ : c = c') (h : b - d = c') (h₀ : a - d = c)
    (u : rationalChowGroup X a) (s : rationalChowGroup X b) (v : rationalChowGroup W c)
    (s' : rationalChowGroup W c') (hs : s = cast (congrArg (rationalChowGroup X) h₁) u)
    (hs' : s' = cast (congrArg (rationalChowGroup W) h₃) v)
    (key : rationalChowReindex h₀ (G a u) = v) : rationalChowReindex h (G b s) = s' := by
  subst h₁
  subst h₃
  exact (congrArg (fun y => rationalChowReindex h (G a y)) hs).trans (key.trans hs'.symm)

section

variable {K : Type u} [Field K] {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
  (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
  (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
  (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
  (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))

/-- Refined Gysin pullback commutes with the raw Segre operations: positive rank. -/
private theorem refinedGysin_segreOperations_succ (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
    (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r + 1)
    (hwF : ∀ (x : (StackOver.twoFibreProduct g i).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), ((stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g i).left F).pullback x).rank t = r + 1)
    (m : ℤ) (e : ℕ) (x : rationalChowGroup Z.X m)
    (h : m + ((r + 1 : ℕ) : ℤ) - 1 - (e : ℤ) - (d : ℤ) =
      m - (d : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) :
    rationalChowReindex h (refinedGysin hY' hY hZ i g d hi (m + ((r + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
        ((segreOperationsDMStacks Z hZ F (r + 1) hF).1 e m x)) =
      (segreOperationsDMStacks (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) (r + 1)
        hwF).1 e (m - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi m x) := by
  obtain ⟨P, hP, p, hp, hpf, hpd, L, hL, ⟨hPe, hpe, hLe⟩, hS⟩ := exists_segreModel Z hZ F r hF
  obtain ⟨P', hP', p', hp', hpf', hpd', L', hL', ⟨hPe', hpe', hLe'⟩, hS'⟩ :=
    exists_segreModel (StackOver.twoFibreProduct g i) hW
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) r hwF
  have hgp := projectiveBundlePullbackSections_tautologicalLine hZ.1 hW.1
    (StackOver.twoFibreProductFst g i) F hF P P' p p' hP.1 hP'.1 L L'
    ⟨hPe, hPe', hpe, hpe', hLe, hLe'⟩
  have hM := exists_rankOne_of_projectiveBundle_line Z hZ.1 F (r + 1) hF P L hPe hLe
  exact rationalChowReindex_apply_eq_of_cast_eq (d : ℤ)
    (fun a => refinedGysin hY' hY hZ i g d hi a) (by push_cast; omega) (by push_cast; omega) h
    (by omega) _ _ _ _ (hS m e x) (hS' (m - (d : ℤ)) e (refinedGysin hY' hY hZ i g d hi m x))
    (refinedGysin_segreExpression_model hY' hY hZ hP i g d hi hW hP' p p' hp hp' hpf hpf' r hpd hpd'
      L L' hM hgp m e x _)

/-- Refined Gysin pullback commutes with the raw Segre operations of a module of constant rank on
the test stack. -/
theorem refinedGysin_segreOperations (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
    (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hwF : ∀ (x : (StackOver.twoFibreProduct g i).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), ((stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g i).left F).pullback x).rank t = r)
    (m : ℤ) (e : ℕ) (x : rationalChowGroup Z.X m)
    (h : m + (r : ℤ) - 1 - (e : ℤ) - (d : ℤ) = m - (d : ℤ) + (r : ℤ) - 1 - (e : ℤ)) :
    rationalChowReindex h (refinedGysin hY' hY hZ i g d hi (m + (r : ℤ) - 1 - (e : ℤ))
        ((segreOperationsDMStacks Z hZ F r hF).1 e m x)) =
      (segreOperationsDMStacks (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) r
        hwF).1 e (m - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi m x) := by
  rcases r with _ | r
  · have hl : (segreOperationsDMStacks Z hZ F 0 hF).1 e m x = 0 := rfl
    have hr : (segreOperationsDMStacks (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) 0
        hwF).1 e (m - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi m x) = 0 := rfl
    exact (congrArg (fun y => rationalChowReindex h (refinedGysin hY' hY hZ i g d hi _ y))
      hl).trans (((congrArg (rationalChowReindex h) (map_zero _)).trans (map_zero _)).trans
        hr.symm)
  · exact refinedGysin_segreOperations_succ hY' hY hZ i g d hi hW F r hF hwF m e x h

/-- Refined Gysin pullback commutes with the Chern operations of a module of constant rank on the
test stack. -/
theorem refinedGysin_chernOperations (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
    (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hwF : ∀ (x : (StackOver.twoFibreProduct g i).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), ((stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g i).left F).pullback x).rank t = r)
    (j : ℕ) (m : ℤ) (h : m - (d : ℤ) - (j : ℤ) = m - (j : ℤ) - (d : ℤ)) :
    (rationalChowReindex h).comp
        ((chernOperationsDMStacks (StackOver.twoFibreProduct g i) hW
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) r hwF j
          (m - (d : ℤ))).comp (refinedGysin hY' hY hZ i g d hi m)) =
      (refinedGysin hY' hY hZ i g d hi (m - (j : ℤ))).comp
        (chernOperationsDMStacks Z hZ F r hF j m) := by
  refine LinearMap.ext fun x => ?_
  have hσ : ∀ a : ℤ, (fun a : ℤ => a - (d : ℤ)) a = a + (fun a : ℤ => a - (d : ℤ)) 0 := by
    intro a
    change a - (d : ℤ) = a + (0 - (d : ℤ))
    omega
  have hnat := chernOperationsDMStacks_naturality Z hZ F r hF (StackOver.twoFibreProduct g i) hW
    (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) hwF
    (fun a => a - (d : ℤ)) hσ (fun a => refinedGysin hY' hY hZ i g d hi a)
    (fun a e y => (cast_eq_rationalChowReindex _ _).trans
      (refinedGysin_segreOperations hY' hY hZ i g d hi hW F r hF hwF a e y (by omega))) m j x
  have hnat' := (cast_eq_rationalChowReindex h.symm _).symm.trans hnat
  exact (congrArg (rationalChowReindex h) hnat'.symm).trans
    ((rationalChowReindex_trans h.symm h _).trans (rationalChowReindex_rfl _))

end

end HodgeAtoms.Stack
