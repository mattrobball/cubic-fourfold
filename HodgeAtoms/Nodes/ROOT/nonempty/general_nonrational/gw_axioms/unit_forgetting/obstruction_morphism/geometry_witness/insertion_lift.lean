module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.universal_cartesian
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.StrictLocalRing

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A section on a stable geometric model avoiding the auxiliary marks
gives a point of the open chart with the prescribed pulled-back family. -/
@[blueprint "HodgeAtoms.Stack.insertion_point_lift"]
theorem insertion_point_lift {S : Scheme.{0}} {n m : ℕ} {K : Type} [Field K]
    (g : Spec (.of K) ⟶ S) (P : PointedPrestableFamily (Spec (.of K)) (n+m))
    (s : Spec (.of K) ⟶ P.total) (hP : GenusZero P.toBase)
    (hst : PrestableMap.IsStableMap (q := 𝟙 (Spec (.of K))) ⟨P,P.toBase,Category.comp_id _⟩)
    (hs : s ≫ P.toBase = 𝟙 _)
    (ha : ∀ j : Fin m, P.marking (Fin.natAdd n j) default ≠ s default)
    {M : Over S} (U : universalStableMarkedCurve M (n+m)) :
    let D := U.family.obj.of.obj.curve
    ∀ (V : D.total.Opens), (∀ x : D.total, x ∈ V ↔
      ∀ j, x ∈ Set.range (D.marking j) → j ∈ Set.range (Fin.castAddEmb m : Fin n ↪ Fin (n+m))) →
      ∃ (l : Spec (.of K) ⟶ V.toScheme) (v : P.total ⟶ D.total),
        g = ((l ≫ V.ι) ≫ D.toBase) ≫ M.hom ∧
        IsPullback v P.toBase D.toBase ((l ≫ V.ι) ≫ D.toBase) ∧
        (∀ j, P.marking j ≫ v = ((l ≫ V.ι) ≫ D.toBase) ≫ D.marking j) ∧
        s ≫ v = l ≫ V.ι := by
  intro D V hV
  let q := pullback.snd (𝟙 S) g
  let F := PrestableMap.const (q := q) P (inv q) (IsIso.inv_hom_id _)
  have hF : F.IsStableMap := by
    apply PrestableMap.IsStableMap.of_postcomp (r := 𝟙 _) q (Category.comp_id _)
    have he : F.postcomp q (Category.comp_id _) =
        (⟨P,P.toBase,Category.comp_id _⟩ : PrestableMap (𝟙 (Spec (.of K))) (n+m)) := by
      simp [PrestableMap.postcomp, F, PrestableMap.const]
    rwa [he]
  let Z : MarkedMapObject (𝟙 S) g (n+m) := Core.mk ⟨F,hP⟩
  obtain ⟨a,v,hv,hm⟩ := universalStableMarkedCurve_exists_cartesian U (Over.mk g) Z hF
  change P.total ⟶ D.total at v
  change IsPullback v P.toBase D.toBase a.left at hv
  change ∀ j, P.marking j ≫ v = a.left ≫ D.marking j at hm
  have hb : (s ≫ v) ≫ D.toBase = a.left := by
    rw [Category.assoc, hv.w, ← Category.assoc, hs, Category.id_comp]
  have hmem : (s ≫ v) default ∈ V := by
    apply (hV _).mpr
    intro j
    refine Fin.addCases (motive := fun i => (s ≫ v) default ∈ Set.range (D.marking i) →
      i ∈ Set.range (Fin.castAddEmb m : Fin n ↪ Fin (n+m))) (fun i _ => ⟨i,rfl⟩) ?_ j
    intro k h
    exfalso
    let t := D.marking (Fin.natAdd n k)
    have ht : t ≫ D.toBase = 𝟙 _ := D.marking_comp_toBase _
    have : IsClosedImmersion t := Scheme.Hom.isClosedImmersion_of_comp_eq_id _ ht
    have hr : Set.range (s ≫ v) ⊆ Set.range t := by
      rintro _ ⟨y,rfl⟩
      rw [Subsingleton.elim y default]
      exact h
    obtain ⟨b,hb'⟩ : ∃ b, b ≫ t = s ≫ v :=
      ⟨_, Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac t (s ≫ v) hr⟩
    have he : b = a.left := by
      rw [← hb, ← hb', Category.assoc, ht, Category.comp_id]
    have eq : P.marking (Fin.natAdd n k) = s := hv.hom_ext
      ((hm _).trans (he ▸ hb' : a.left ≫ t = s ≫ v)) ((P.marking_comp_toBase _).trans hs.symm)
    exact ha k (congrArg (fun f : Spec (.of K) ⟶ P.total => f default) eq)
  refine ⟨(V.liftSpecOfMem hmem).left,v,?_⟩
  rw [V.liftSpecOfMem_left_ι hmem, hb]
  exact ⟨(Over.w a).symm,hv,hm,rfl⟩

end HodgeAtoms.Stack
