module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_very_ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_component_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.ProjIso
public import StacksFrontier.AlgebraicGeometry.AmpleFibreLimit.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.StableCurveOverAmple
public import StacksFrontier.AlgebraicGeometry.TensorPowerCoherence.BraidingSelf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.tensor_power_section_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.tensor_power_laurent_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.relative_proj_tauceti_stacks_iso
import StacksFrontier.AlgebraicGeometry.RelativeAmple.ProjIso

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory DirectSum

namespace HodgeAtoms.HilbertGraph

variable {C S : Scheme.{0}}

public noncomputable section

/-- For a proper morphism π : C ⟶ S and an invertible sheaf L on C that is relatively ample
for π, the section algebra built from the pushforwards of the tensor powers of L satisfies
the section-algebra predicate for (π, L), and C is isomorphic over S to the relative Proj of
that algebra. -/
@[blueprint "single_curve_section_algebra_proj"]
theorem singleCurveSectionAlgebraProj {C S : Scheme.{0}} (π : C ⟶ S) [IsProper π]
    (L : InvertibleSheaf C) [Stacks.Ample.IsInvertibleModule C L.obj]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple π L.obj) :
    ∃ A : GradedQuasicoherentAlgebra S,
      (∃ e : ∀ m, A.obj.X m ≅
          (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj m),
        A.obj.toMon.one ≫ (e 0).hom =
          Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ∧
        ∀ i j, A.obj.toMon.mul i j ≫ (e (i + j)).hom =
          ((e i).hom ⊗ₘ (e j).hom) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
            (Scheme.Modules.pushforward π).map ((TauCeti.tensorPowAddIso L.obj i j).hom ≫
              eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i)))) ∧
      Nonempty (Over.mk π ≅ Over.mk A.obj.relativeProjToBase) := by
  obtain ⟨e, h1, h2⟩ := sectionAlg_sectionAlgebra π L
  refine ⟨sectionAlg π L, ⟨e, h1, h2⟩, ?_⟩
  haveI := hL.quasiCompact
  haveI := hL.quasiSeparated
  haveI hA : ∀ n, ((sectionAlg π L).obj.X n).IsQuasicoherent :=
    (isGradedQuasicoherentAlgebra_iff _).mp (sectionAlg π L).property
  let A := (sectionAlg π L).obj
  let B := Stacks.RelativeAmple.directImageAlgebra π L.obj
  let t : ∀ n, A.X n ≅ (Scheme.Modules.pushforward π).obj
      (Stacks.AmpleProjectiveImmersion.tensorPowerModule C L.obj (n : ℤ)) :=
    fun n => e n ≪≫ (Scheme.Modules.pushforward π).mapIso (tensorPowLaurentIso L.obj n)
  let f : ∀ (V : S.Opens) (n : ℕ), Γ(A.X n, V) →+ B.sectionPieces V n := fun V n =>
    (Scheme.Modules.Hom.app (t n).hom V).hom
  have hfbij : ∀ (V : S.Opens) (n : ℕ), Function.Bijective (f V n) := fun V n =>
    ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (t n).hom V)
  have hone : ∀ V : S.Opens, f V 0 (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, V))) =
      (GradedMonoid.GOne.one : B.sectionPieces V 0) := by
    intro V
    have h3 : Scheme.Modules.Hom.app (e 0).hom V
          (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, V))) =
        Scheme.Modules.Hom.app (Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π)) V
          (1 : Γ(S, V)) :=
      by
        have h6 : (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, V))) =
            Scheme.Modules.Hom.app A.toMon.one V (1 : Γ(S, V)) := by
          rw [A.sections_gOne_def, Scheme.Modules.sectionsFunctor_ε]
          rfl
        rw [h6]
        exact congrArg (fun φ => Scheme.Modules.Hom.app φ V (1 : Γ(S, V))) h1
    have h4 : Scheme.Modules.Hom.app (Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π)) V
        (1 : Γ(S, V)) = (1 : Γ(C, π ⁻¹ᵁ V)) := by
      have h5 := SheafOfModules.pushforward_ε π.toRingCatSheafHom
      refine (congrArg (fun φ => Scheme.Modules.Hom.app φ V (1 : Γ(S, V))) h5).trans ?_
      exact map_one (π.app V).hom
    change Scheme.Modules.Hom.app (tensorPowLaurentIso L.obj 0).hom (π ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app (e 0).hom V
          (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, V)))) = B.one V
    rw [h3, h4]
    exact tensorPowLaurentIso_zero_app_one π L.obj V
  have hmul : ∀ (V : S.Opens) (i j : ℕ) (x : Γ(A.X i, V)) (y : Γ(A.X j, V)),
      f V (i + j) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, V)) x y) =
        (GradedMonoid.GMul.mul (f V i x) (f V j y) : B.sectionPieces V (i + j)) := by
    intro V i j x y
    have h3 : Scheme.Modules.Hom.app (e (i + j)).hom V
          (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, V)) x y) =
        Scheme.Modules.Hom.app (tensorMul L.obj i j) (π ⁻¹ᵁ V)
          (Scheme.Modules.tmulRight (TauCeti.tensorPow L.obj i) (U := π ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app (e j).hom V y) (Scheme.Modules.Hom.app (e i).hom V x)) := by
      have h6 : GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, V)) x y =
          Scheme.Modules.Hom.app (A.toMon.mul i j) V (Scheme.Modules.tmulRight (A.X i) y x) := by
        rw [A.sections_gMul_def, Scheme.Modules.tmulRight_apply]
        rfl
      rw [h6]
      refine (congrArg (fun φ => Scheme.Modules.Hom.app φ V
        (Scheme.Modules.tmulRight (A.X i) y x)) (h2 i j)).trans ?_
      have h4 : Scheme.Modules.Hom.app ((e i).hom ⊗ₘ (e j).hom) V
            (Scheme.Modules.tmulRight (A.X i) y x) =
          Scheme.Modules.tmulRight ((Scheme.Modules.pushforward π).obj
              (TauCeti.tensorPow L.obj i))
            (Scheme.Modules.Hom.app (e j).hom V y) (Scheme.Modules.Hom.app (e i).hom V x) := by
        rw [MonoidalCategory.tensorHom_def]
        refine (congrArg (Scheme.Modules.Hom.app (_ ◁ (e j).hom) V)
          (whiskerRight_app_tmulRight (e i).hom y x)).trans ?_
        exact Scheme.Modules.whiskerLeft_app_tmulRight _ (e j).hom y _
      have h5 : Scheme.Modules.Hom.app (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π)
              (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j)) V
            (Scheme.Modules.tmulRight ((Scheme.Modules.pushforward π).obj
                (TauCeti.tensorPow L.obj i))
              (Scheme.Modules.Hom.app (e j).hom V y) (Scheme.Modules.Hom.app (e i).hom V x)) =
          Scheme.Modules.tmulRight (TauCeti.tensorPow L.obj i) (U := π ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app (e j).hom V y) (Scheme.Modules.Hom.app (e i).hom V x) :=
        pushforward_μ_app_tmulRight π _ _ V _ _
      rw [tensorMul_def]
      exact congrArg (Scheme.Modules.Hom.app ((TauCeti.tensorPowAddIso L.obj i j).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))) (π ⁻¹ᵁ V))
        ((congrArg _ h4).trans h5)
    change Scheme.Modules.Hom.app (tensorPowLaurentIso L.obj (i + j)).hom (π ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app (e (i + j)).hom V
          (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, V)) x y)) = _
    rw [h3]
    exact tensorPowLaurentIso_tensorMul L.obj i j (π ⁻¹ᵁ V) _ _
  let F : ∀ V : S.Opens, (⨁ n, Γ(A.X n, V)) →+* B.sectionRing V := fun V =>
    DirectSum.toSemiring (fun n => (DirectSum.of (B.sectionPieces V) n).comp (f V n))
      (congrArg (DirectSum.of (B.sectionPieces V) 0) (hone V))
      (fun {i j} x y => (congrArg (DirectSum.of (B.sectionPieces V) (i + j))
        (hmul V i j x y)).trans (DirectSum.of_mul_of _ _).symm)
  have hF : ∀ (V : S.Opens) (n : ℕ) (x : Γ(A.X n, V)),
      F V (DirectSum.of _ n x) = DirectSum.of (B.sectionPieces V) n (f V n x) := fun V n x => by
    dsimp only [F]
    rw [DirectSum.toSemiring_of]
    rfl
  have hFbij : ∀ V : S.Opens, Function.Bijective (F V) := by
    intro V
    have h3 : (F V).toAddMonoidHom = DirectSum.map (f V) :=
      DirectSum.addHom_ext fun n y => (hF V n y).trans (DirectSum.map_of (f V) n y).symm
    have h4 : ⇑(F V) = ⇑(DirectSum.map (f V)) := congrArg DFunLike.coe h3
    rw [h4]
    exact ⟨(DirectSum.map_injective (f V)).mpr fun n => (hfbij V n).1,
      (DirectSum.map_surjective (f V)).mpr fun n => (hfbij V n).2⟩
  let E : ∀ V : S.Opens, (⨁ n, Γ(A.X n, V)) ≃+* B.sectionRing V := fun V =>
    RingEquiv.ofBijective (F V) (hFbij V)
  let fwd : ∀ V : S.Opens, A.gradedSectionsGrading V →+*ᵍ B.grading V := fun V =>
    { F V with
      map_mem := fun {n x} hx => by
        obtain ⟨x', rfl⟩ := DirectSum.mem_summand.mp hx
        exact ⟨f V n x', (hF V n x').symm⟩ }
  let bwd : ∀ V : S.Opens, B.grading V →+*ᵍ A.gradedSectionsGrading V := fun V =>
    { (E V).symm.toRingHom with
      map_mem := fun {n y} hy => by
        obtain ⟨b, rfl⟩ := hy
        obtain ⟨a, rfl⟩ := (hfbij V n).2 b
        have h3 : (E V).symm (DirectSum.of (B.sectionPieces V) n (f V n a)) =
            DirectSum.of _ n a :=
          (E V).symm_apply_eq.mpr (hF V n a).symm
        change (E V).symm (DirectSum.of (B.sectionPieces V) n (f V n a)) ∈
          A.gradedSectionsGrading V n
        rw [h3]
        exact A.of_mem_gradedSectionsGrading n a }
  have I := over_mk_relativeProjToBase_iso A B (fun U => fwd U.toOpens) (fun U => bwd U.toOpens)
    (fun U => GradedRingHom.ext fun w => (E U.toOpens).symm_apply_apply w)
    (fun U => GradedRingHom.ext fun w => (E U.toOpens).apply_symm_apply w)
    (fun {U V} h hU hV => GradedRingHom.ext fun w => by
      rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply,
        A.restrictGradedSectionsGradedHom_apply]
      change F U (A.restrictGradedSections (homOfLE h) w) = B.resRingHom h (F V w)
      induction w using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of n x =>
        rw [A.restrictGradedSections_of, hF, hF, B.resRingHom_of]
        exact congrArg (DirectSum.of (B.sectionPieces U) n)
          (NatTrans.naturality_apply (Scheme.Modules.Hom.mapPresheaf (t n).hom) (homOfLE h).op x)
      | add a b ha hb => simp only [map_add, ha, hb])
    (fun U r => Subtype.ext (by
      rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap]
      refine Eq.trans ?_ (Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.coe_strZero_apply
        B.toGradedAlgebra U r).symm
      change F U.toOpens (algebraMap Γ(S, U.toOpens) (⨁ n, Γ(A.X n, U.toOpens)) r) =
        DirectSum.of (B.sectionPieces U.toOpens) 0 (r • B.one U.toOpens)
      have h3 : algebraMap Γ(S, U.toOpens) (⨁ n, Γ(A.X n, U.toOpens)) r =
          DirectSum.of (fun n => Γ(A.X n, U.toOpens)) 0
            (r • GradedMonoid.GOne.one (A := fun n => Γ(A.X n, U.toOpens))) := by
        rw [Algebra.algebraMap_eq_smul_one, DirectSum.one_def, ← DirectSum.of_smul]
      rw [h3, hF]
      refine congrArg (DirectSum.of (B.sectionPieces U.toOpens) 0) ?_
      refine (Scheme.Modules.Hom.app_smul (t 0).hom r _).trans ?_
      exact congrArg (r • ·) (hone U.toOpens)))
  haveI : IsIso (Stacks.RelativeAmple.relativeAmpleProjHom π L.obj hL) :=
    Stacks.RelativeAmple.isIso_relativeAmpleProjHom π L.obj hL
  have J : Over.mk π ≅
      Over.mk (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase :=
    Over.isoMk (f := Over.mk π)
      (g := Over.mk (Stacks.AlgebraicGeometry.RelativeProj.relativeProj B).toBase)
      (asIso (Stacks.RelativeAmple.relativeAmpleProjHom π L.obj hL))
      (Stacks.RelativeAmple.relativeAmpleProjHom_toBase π L.obj hL)
  exact ⟨J ≪≫ I.symm⟩

end

end HodgeAtoms.HilbertGraph
