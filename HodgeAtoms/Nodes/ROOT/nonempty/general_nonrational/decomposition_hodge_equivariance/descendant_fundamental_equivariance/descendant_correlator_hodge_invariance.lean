module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.algebraic_cycle_pairing_circle_invariance
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_form_hodge_invariant
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.Ring.FilteredColimitsLocal
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.CategoryTheory.Adhesive.Subobject
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.NNRat.Encodable
import Mathlib.Data.NNRat.Floor
import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Order.WithTop
import TauCeti.AlgebraicTopology.Singular.Additivity

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped CategoryTheory DirectSum MonObj TensorProduct

namespace HodgeAtoms

/-- The fixed numerical degree descendant correlator is invariant under the complex points of
the Hodge group of the geometric rational Hodge structure on total cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance"]
theorem descendantCorrelatorsHodgeInvariant
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ) :
    let H := ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    letI : FiniteDimensional ℚ H := by
      let TY := TopCat.of (ComplexPoint Y.over)
      let B (T : TopCat) (d : ℕ) : Type :=
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
      let comp :
          (DirectSum ℕ fun d => (AlgebraicTopology.Singular.Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
        DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
      letI := ((geometricHodgeFacts).1 Y.over).1
      exact comp.finiteDimensional
    let TY := TopCat.of (ComplexPoint Y.over)
    let comp :
        (DirectSum ℕ fun d => (AlgebraicTopology.Singular.Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    ∀ (d : effectiveNumericalCurveClasses Y.structureMap),
      ∃ (D : RationalHodgeStructure H),
        D.piece = (fun pq =>
          ((canonicalRationalHodgeStructure Y.over).piece pq).map compC.toLinearMap) ∧
        ∃ (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ),
          (∀ (α : Fin n → H), F α = (descendantCorrelators Y n b).2 d α) ∧
          let F_C := formStabilizerScalarExtension F ℂ
          letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
              (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
            ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
              (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
          ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
                  (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X)
            (v : Fin n → ℂ ⊗[ℚ] H),
            F_C (fun i => hodgeGroupComplexPointActionHom H D p (v i)) = F_C v := by
  intro H TY comp compC d
  have : FiniteDimensional ℚ H := by
    let := ((geometricHodgeFacts).1 Y.over).1
    exact comp.finiteDimensional
  have hD : ∃ (D : RationalHodgeStructure H),
      D.piece = (fun pq =>
        ((canonicalRationalHodgeStructure Y.over).piece pq).map compC.toLinearMap) := by
    have hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    have : SmoothOfRelativeDimension hd.choose Y.structureMap :=
      hd.choose_spec
    have hProd : Nonempty (CategoryTheory.Limits.IsLimit
        (CategoryTheory.Limits.Fan.mk (f := fun _ : Fin 1 => Y.over) Y.over
          (fun _ => CategoryTheory.CategoryStruct.id Y.over))) := by
      refine ⟨CategoryTheory.Limits.Fan.IsLimit.mk
        (CategoryTheory.Limits.Fan.mk (f := fun _ : Fin 1 => Y.over) Y.over
          (fun _ => CategoryTheory.CategoryStruct.id Y.over))
        (fun s => s.proj 0) ?_ ?_⟩
      · intro s j
        have hj : j = 0 := Subsingleton.elim _ _
        simp [hj]
      · intro s m hm
        have h0 := hm 0
        simp at h0
        exact h0
    obtain ⟨D', hDD', Φ', hPhi', hCirc'⟩ :=
      algebraicCyclePairingCircleInvariance Y Y hd.choose 1 (by norm_num)
        (fun _ => CategoryTheory.CategoryStruct.id Y.over) hProd 0
    exact ⟨D', hDD'⟩
  obtain ⟨D, hD⟩ := hD
  have hF : ∃ (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ),
      (∀ (α : Fin n → H), F α = (descendantCorrelators Y n b).2 d α) ∧
      (let F_C := formStabilizerScalarExtension F ℂ
       ∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H),
         F_C (fun i => D.complexWeightAction z (v i)) = F_C v) := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨MultilinearMap.mk' (fun α => (descendantCorrelators Y 0 b).2 d α)
        (fun m i x y => Fin.elim0 i) (fun m i c x => Fin.elim0 i), fun α => rfl, ?_⟩
      intro F_C z v
      have heq : (fun i => D.complexWeightAction z (v i)) = v :=
        funext fun i => Fin.elim0 i
      rw [heq]
    · have hm : 0 < n := Nat.pos_of_ne_zero hn
      have hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
      let N : ℕ := hd.choose
      have : SmoothOfRelativeDimension N Y.structureMap := hd.choose_spec
      have : SmoothOfRelativeDimension N Y.over.hom := hd.choose_spec
      let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
      have hpower_zero : schemePower Y.over 0 ≅ Over.mk (𝟙 S) := by
        refine Over.isoMk ?_ ?_
        · exact {
            hom := Limits.WidePullback.base (fun _ : Fin 0 => Y.over.hom)
            inv := Limits.WidePullback.lift (𝟙 S) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            hom_inv_id := by
              dsimp only [schemePower, Over.mk_left]
              apply Limits.WidePullback.hom_ext
              · intro i; exact Fin.elim0 i
              · rw [Category.assoc, Limits.WidePullback.lift_base, Category.comp_id, Category.id_comp]
            inv_hom_id := by
              dsimp only [schemePower, Over.mk_left]
              rw [Limits.WidePullback.lift_base]
          }
        · simp [schemePower]
      have hpower_succ : ∀ k : ℕ,
          schemePower Y.over (k + 1) ≅
            Over.mk (Limits.pullback.fst (schemePower Y.over k).hom Y.over.hom ≫
              (schemePower Y.over k).hom) := by
        intro k
        let f : ∀ (m : ℕ), Fin m → (Y.over.left ⟶ S) := fun _ _ => Y.over.hom
        let fk : Limits.widePullback S (fun _ : Fin k => Y.over.left) (f k) ⟶ S :=
          Limits.WidePullback.base (f k)
        let e : Limits.widePullback S (fun _ : Fin (k + 1) => Y.over.left) (f (k + 1)) ≅
            Limits.pullback fk Y.over.hom := {
          hom := Limits.pullback.lift
            (Limits.WidePullback.lift (Limits.WidePullback.base (f (k + 1)))
              (fun i => Limits.WidePullback.π (f (k + 1)) i.castSucc)
              (fun i => Limits.WidePullback.π_arrow (f (k + 1)) i.castSucc))
            (Limits.WidePullback.π (f (k + 1)) (Fin.last k))
            (by rw [Limits.WidePullback.lift_base, Limits.WidePullback.π_arrow])
          inv := Limits.WidePullback.lift
            (Limits.pullback.fst fk Y.over.hom ≫ fk)
            (Fin.lastCases (Limits.pullback.snd fk Y.over.hom)
              (fun i => Limits.pullback.fst fk Y.over.hom ≫ Limits.WidePullback.π (f k) i))
            (by
              intro i
              refine Fin.lastCases ?_ ?_ i
              · simpa [f] using Limits.pullback.condition.symm
              · intro j
                rw [Fin.lastCases_castSucc, Category.assoc]
                exact congrArg (Limits.pullback.fst fk Y.over.hom ≫ ·)
                  (Limits.WidePullback.π_arrow (f k) j))
          hom_inv_id := by
            apply Limits.WidePullback.hom_ext
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · rw [Category.assoc, Limits.WidePullback.lift_π, Fin.lastCases_last,
                  Limits.pullback.lift_snd, Category.id_comp]
              · intro j
                rw [Category.assoc, Limits.WidePullback.lift_π, Fin.lastCases_castSucc,
                  ← Category.assoc, Limits.pullback.lift_fst, Limits.WidePullback.lift_π,
                  Category.id_comp]
            · rw [Category.assoc, Limits.WidePullback.lift_base (f (k + 1)), ← Category.assoc,
                Limits.pullback.lift_fst]
              dsimp only [fk]
              rw [Limits.WidePullback.lift_base (f k), Category.id_comp]
          inv_hom_id := by
            apply Limits.pullback.hom_ext
            · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
              apply Limits.WidePullback.hom_ext
              · intro j
                rw [Category.assoc, Limits.WidePullback.lift_π, Limits.WidePullback.lift_π,
                  Fin.lastCases_castSucc]
              · rw [Category.assoc, Limits.WidePullback.lift_base (f k),
                  Limits.WidePullback.lift_base (f (k + 1))]
            · rw [Category.assoc, Limits.pullback.lift_snd, Limits.WidePullback.lift_π,
                Fin.lastCases_last, Category.id_comp]
        }
        exact Over.isoMk e (by
          change e.hom ≫ Limits.pullback.fst fk Y.over.hom ≫ fk = Limits.WidePullback.base (f (k + 1))
          rw [← Category.assoc, Limits.pullback.lift_fst, Limits.WidePullback.lift_base])
      have hSmoothPower : ∀ k : ℕ, SmoothOfRelativeDimension (k * N) (schemePower Y.over k).hom := by
        intro k
        induction k with
        | zero =>
          have : IsIso hpower_zero.hom.left :=
            ⟨hpower_zero.inv.left, congrArg CommaMorphism.left hpower_zero.hom_inv_id,
              congrArg CommaMorphism.left hpower_zero.inv_hom_id⟩
          have hw : (schemePower Y.over 0).hom = hpower_zero.hom.left := by
            have h := (Over.w hpower_zero.hom).symm
            simpa using h
          rw [Nat.zero_mul, hw]
          infer_instance
        | succ k ih =>
          have : IsIso (hpower_succ k).hom.left :=
            ⟨(hpower_succ k).inv.left, congrArg CommaMorphism.left (hpower_succ k).hom_inv_id,
              congrArg CommaMorphism.left (hpower_succ k).inv_hom_id⟩
          have hw : (schemePower Y.over (k + 1)).hom =
              (hpower_succ k).hom.left ≫
                (Limits.pullback.fst (schemePower Y.over k).hom Y.over.hom ≫
                  (schemePower Y.over k).hom) :=
            (Over.w (hpower_succ k).hom).symm
          have hdimEq : (k + 1) * N = 0 + (N + k * N) := by ring
          rw [hdimEq, hw]
          infer_instance
      have hYnProps := schemePower_projective_integral Y n
      have hYnSmoothDim : SmoothOfRelativeDimension (n * N) (schemePower Y.over n).hom :=
        hSmoothPower n
      have hYnSmooth : Smooth (schemePower Y.over n).hom :=
        SmoothOfRelativeDimension.smooth (n * N) (schemePower Y.over n).hom
      let Yn : SmoothProjectiveComplexVariety :=
        { scheme := (schemePower Y.over n).left
          isIntegral := hYnProps.1
          structureMap := (schemePower Y.over n).hom
          smooth := hYnSmooth
          projective := hYnProps.2.2.1 }
      let pr : Fin n → (Yn.over ⟶ Y.over) := fun i =>
        Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
      have hProd : Nonempty (CategoryTheory.Limits.IsLimit
          (CategoryTheory.Limits.Fan.mk (f := fun _ : Fin n => Y.over) Yn.over pr)) := by
        refine ⟨CategoryTheory.Limits.Fan.IsLimit.mk
          (CategoryTheory.Limits.Fan.mk (f := fun _ : Fin n => Y.over) Yn.over pr)
          (fun s => schemePowerLift Y.over n (fun i => s.proj i)) ?_ ?_⟩
        · intro s i
          apply Over.OverMorphism.ext
          exact Limits.WidePullback.lift_π _ _ _ _ i
        · intro s m hm
          apply Over.OverMorphism.ext
          apply Limits.WidePullback.hom_ext
          · intro i
            change m.left ≫ Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i =
              Limits.WidePullback.lift s.pt.hom (fun j => (s.proj j).left)
                (fun j => Over.w (s.proj j)) ≫
                Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i
            rw [Limits.WidePullback.lift_π]
            exact congrArg CommaMorphism.left (hm i)
          · change m.left ≫ Limits.WidePullback.base (fun _ : Fin n => Y.over.hom) =
              Limits.WidePullback.lift s.pt.hom (fun j => (s.proj j).left)
                (fun j => Over.w (s.proj j)) ≫
                Limits.WidePullback.base (fun _ : Fin n => Y.over.hom)
            rw [Limits.WidePullback.lift_base]
            exact Over.w m
      have hMixedEq : ∀ (T : TopCat.{0}) (m : ℕ)
          (c : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m)
          (z : AlgebraicTopology.Singular.Homology ℚ T m),
          mixedKroneckerPairing ℚ T m c z =
            (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ m c).hom z := by
        intro T m c z
        dsimp only [mixedKroneckerPairing, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        let F := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℚ)
        let e : F ≅ 𝟭 (ModuleCat.{0} ℚ) := ModuleCat.restrictScalarsId' (algebraMap ℚ ℚ) rfl
        let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of ℚ ℚ) :=
          ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℚ) _ _
            { toFun := algebraMap ℚ ℚ
              map_add' := (algebraMap ℚ ℚ).map_add
              map_smul' := (algebraMap ℚ ℚ).map_mul }
        let X := TopCat.toSSet.obj T
        let C := AlgebraicTopology.Singular.SingularChainComplex ℚ T
        let chainMap : C ⟶ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj C :=
          ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app X ≫
            (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℚ ℚ)).inv.app X
        let extend : AlgebraicTopology.Singular.Homology ℚ T m ⟶
            F.obj (AlgebraicTopology.Singular.Homology ℚ T m) :=
          HomologicalComplex.homologyMap chainMap m ≫ ((C.sc m).mapHomologyIso F).hom
        have hcoeff : coeff ≫ e.hom.app (ModuleCat.of ℚ ℚ) = 𝟙 (ModuleCat.of ℚ ℚ) := by
          ext
          rfl
        have hchain : ∀ k : ℕ, chainMap.f k ≫ e.hom.app (C.X k) = 𝟙 (C.X k) := by
          intro k
          apply SSet.chainComplex_hom_ext
          intro σ
          change (TopCat.toSSet.obj T).ιChainComplex σ ≫
              ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app X).f k ≫
                ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℚ ℚ)).inv.app X).f k) ≫
              e.hom.app (((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℚ ℚ)).X k) =
            (TopCat.toSSet.obj T).ιChainComplex σ ≫
              𝟙 (((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℚ ℚ)).X k)
          rw [Category.comp_id, Category.assoc]
          have hnat : (TopCat.toSSet.obj T).ιChainComplex σ ≫
              (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app
                (TopCat.toSSet.obj T)).f k =
              coeff ≫ (TopCat.toSSet.obj T).ιChainComplex σ := by
            dsimp [SSet.ιChainComplex, SSet.chainComplexFunctor]
            simp
          rw [← Category.assoc, hnat, Category.assoc,
            SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f_assoc,
            e.hom.naturality, ← Category.assoc, hcoeff, Category.id_comp]
          rfl
        have hsc : ∀ (S : ShortComplex (ModuleCat.{0} ℚ)) (φ : S ⟶ S.map F),
            φ.τ₂ ≫ e.hom.app S.X₂ = 𝟙 S.X₂ →
            ShortComplex.homologyMap φ ≫ (S.mapHomologyIso F).hom ≫ e.hom.app S.homology =
              𝟙 S.homology := by
          intro S φ hτ₂
          have hnat_i : F.map S.iCycles ≫ e.hom.app S.X₂ = e.hom.app S.cycles ≫ S.iCycles :=
            e.hom.naturality S.iCycles
          have hnat_p : F.map S.homologyπ ≫ e.hom.app S.homology =
              e.hom.app S.cycles ≫ S.homologyπ :=
            e.hom.naturality S.homologyπ
          have hcyc : ShortComplex.cyclesMap φ ≫ (S.mapCyclesIso F).hom ≫ e.hom.app S.cycles =
              𝟙 S.cycles := by
            rw [← cancel_mono S.iCycles, Category.id_comp, Category.assoc, Category.assoc,
              ← hnat_i, ShortComplex.mapCyclesIso_hom_iCycles_assoc,
              ShortComplex.cyclesMap_i_assoc, hτ₂, Category.comp_id]
          have hpi : (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
              (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
            let hl := S.homologyData.left
            rw [hl.mapHomologyIso_eq F, hl.mapCyclesIso_eq F]
            dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
            rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
            change (hl.map F).cyclesIso.hom ≫ F.map hl.π ≫ F.map hl.homologyIso.inv =
              ((hl.map F).cyclesIso.hom ≫ F.map hl.cyclesIso.inv) ≫ F.map S.homologyπ
            rw [Category.assoc, ← F.map_comp, ← F.map_comp,
              ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
          rw [← cancel_epi S.homologyπ, Category.comp_id,
            ShortComplex.homologyπ_naturality_assoc, reassoc_of% hpi, hnat_p,
            ← Category.assoc, ← Category.assoc]
          rw [show (ShortComplex.cyclesMap φ ≫ (S.mapCyclesIso F).hom) ≫ e.hom.app S.cycles =
              𝟙 S.cycles by simpa only [Category.assoc] using hcyc, Category.id_comp]
        have hext : extend ≫ e.hom.app (C.sc m).homology = 𝟙 (C.sc m).homology :=
          hsc (C.sc m) ((HomologicalComplex.shortComplexFunctor _ _ m).map chainMap) (hchain m)
        have hz : (extend ≫ e.hom.app (C.sc m).homology).hom z = z := by
          rw [hext]
          rfl
        exact hz
      have hPullEq : ∀ (i : Fin n) (x : H),
          (ordinaryCohomologyPullback ℚ (complexAnalytification.map (pr i)).hom) x =
            DirectSum.lmap (fun d =>
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) d).map (complexAnalytification.map (pr i)).op).hom) x := by
        intro i x
        have hl : (ordinaryCohomologyPullback ℚ (complexAnalytification.map (pr i)).hom).toLinearMap =
            DirectSum.lmap (fun d =>
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) d).map (complexAnalytification.map (pr i)).op).hom) := by
          apply DirectSum.linearMap_ext
          intro r
          refine LinearMap.ext fun y => ?_
          change (ordinaryCohomologyPullback ℚ (complexAnalytification.map (pr i)).hom)
              (DirectSum.of _ r y) =
            DirectSum.lmap (fun d =>
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) d).map (complexAnalytification.map (pr i)).op).hom)
              (DirectSum.of _ r y)
          erw [DirectSum.lmap_of]
          dsimp only [ordinaryCohomologyPullback]
          rw [DirectSum.toAlgebra_apply]
          erw [DirectSum.toSemiring_of]
          rfl
        exact congrArg (fun f => f x) hl
      have : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
      have : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
      have hChowZero : ∀ (k : ℕ), ¬ k ≤ n * N →
          ∀ (a : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left
            (Int.ofNat k)), a = 0 := by
        intro k hk a
        have hkrull : Order.krullDim (schemePower Y.over n).left = ((n * N : ℕ) : WithBot ℕ∞) :=
          SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := (schemePower Y.over n).hom)
            (d := n * N)
        have hpts : TauCeti.AlgebraicGeometry.Chow.pointsOfDimension
            (schemePower Y.over n).left (Int.ofNat k) = ∅ := by
          ext x
          simp only [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension, Set.mem_empty_iff_false,
            iff_false, not_exists, not_and]
          intro m hm hmEq
          have hmk : m = k := Int.ofNat.inj hmEq
          rw [hmk] at hm
          have hle : (Order.height x : WithBot ℕ∞) ≤ ((n * N : ℕ) : WithBot ℕ∞) := by
            rw [← hkrull]
            exact Order.height_le_krullDim x
          rw [hm] at hle
          have : k ≤ n * N := by exact_mod_cast hle
          exact hk this
        have hcyc : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension
            (schemePower Y.over n).left (Int.ofNat k) = ⊥ := by
          ext α
          rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff, hpts,
            AddSubgroup.mem_bot, Set.subset_empty_iff, Function.support_eq_empty_iff]
          exact ⟨fun h => Function.locallyFinsuppWithin.ext (congrFun h), fun h => h ▸ rfl⟩
        have hchow : ∀ c : TauCeti.AlgebraicGeometry.Chow.ChowGroup
            (schemePower Y.over n).left (Int.ofNat k), c = 0 := by
          intro c
          obtain ⟨z, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective c
          have hz : z = 0 := by
            have hzmem : (z : AlgebraicCycle (schemePower Y.over n).left ℤ) ∈
                (⊥ : AddSubgroup (AlgebraicCycle (schemePower Y.over n).left ℤ)) := by
              rw [← hcyc]
              exact z.2
            exact Subtype.ext (AddSubgroup.mem_bot.mp hzmem)
          rw [hz, map_zero]
        refine TensorProduct.inductionOn (motive := fun x => x = 0) a ?_ ?_
        · intro q c
          rw [hchow c, TensorProduct.tmul_zero]
        · intro x y hx hy
          rw [hx, hy, add_zero]
      have hExtSum : ∀ {J : Type} (s : Finset J)
          (G : J → MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ)
          (v : Fin n → ℂ ⊗[ℚ] H),
          formStabilizerScalarExtension (∑ j ∈ s, G j) ℂ v =
            ∑ j ∈ s, formStabilizerScalarExtension (G j) ℂ v := by
        intro J s G v
        simp only [formStabilizerScalarExtension, sum_apply,
          MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, map_sum,
          Finset.smul_sum, Finset.sum_comm (s := Finset.univ)]
      have hFixedβ : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
            (ComplexPoint Y.over)),
          ∃ (Fβ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ),
            (∀ (α : Fin n → H), Fβ α = (descendantCorrelators Y n b).1 β α) ∧
            (∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H),
              formStabilizerScalarExtension Fβ ℂ (fun i => D.complexWeightAction z (v i)) =
                formStabilizerScalarExtension Fβ ℂ v) := by
        have : IsProjective (schemePower Y.over n).hom := hYnProps.2.2.1
        have : LocallyOfFiniteType (schemePower Y.over n).hom := hYnProps.2.2.2.1
        let : (schemePower Y.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower Y.over n).hom⟩
        have : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
        let evalCycle (E : ℤ)
            (c : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left E) :
            (Fin n → H) → ℚ :=
          match E with
          | .negSucc _ => fun _ => 0
          | .ofNat k =>
            let TYn : TopCat := TopCat.of (ComplexPoint (schemePower Y.over n))
            let projTop : Fin n → (TYn ⟶ TY) := fun i =>
              complexAnalytification.map
                (Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
                  (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))
            let extProd := externalCupProduct ℚ n projTop
            let B : AlgebraicTopology.Singular.Homology ℚ TYn (2 * k) :=
              projectiveCycleClass (schemePower Y.over n) (Int.ofNat k) c
            let comp2d :
                (⨁ r : ℕ, ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                  (ModuleCat.of ℚ ℚ) r)) →ₗ[ℚ]
                  ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k)) :=
              DirectSum.component ℚ ℕ
                (fun r => ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
                (2 * k)
            fun α => mixedKroneckerPairing ℚ TYn (2 * k) (comp2d (extProd α)) B
        have hEval : ∀ (E : ℤ)
            (c : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left E),
            ∃ (Fβ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ),
              (∀ (α : Fin n → H), Fβ α = evalCycle E c α) ∧
              (∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H),
                formStabilizerScalarExtension Fβ ℂ (fun i => D.complexWeightAction z (v i)) =
                  formStabilizerScalarExtension Fβ ℂ v) := by
          intro E c
          cases E with
          | negSucc m =>
            refine ⟨0, fun _ => rfl, ?_⟩
            intro z v
            simp [formStabilizerScalarExtension]
          | ofNat k =>
            by_cases hk : k ≤ n * N
            · obtain ⟨D', hDD', Φ', hPhi', hCirc'⟩ :=
                algebraicCyclePairingCircleInvariance Y Yn N n hm pr hProd (Int.ofNat k)
              have hD_eq : D' = D := by
                cases D
                cases D'
                congr
                exact hDD'.trans hD.symm
              subst hD_eq
              refine ⟨Φ' c, ?_, ?_⟩
              · intro α
                rw [hPhi']
                dsimp only [evalCycle]
                simp only [hk, ↓reduceIte]
                rw [hMixedEq]
                rfl
              · intro z v
                exact hCirc' c z v
            · refine ⟨0, ?_, ?_⟩
              · intro α
                change 0 = evalCycle (Int.ofNat k) c α
                dsimp only [evalCycle]
                rw [hChowZero k hk c, map_zero, map_zero]
              · intro z v
                simp [formStabilizerScalarExtension]
        have hEvalDesc : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
            (ComplexPoint Y.over)) (α : Fin n → H),
            evalCycle _ (descendantEvaluationCycle Y n β b) α =
              (descendantCorrelators Y n b).1 β α := by
          intro β α
          unfold descendantCorrelators
          dsimp only
          have hStep : ∀ (z : ℤ) (P : ℤ → Sort _) (c : P z)
              (f : (x : ℤ) → P x → ℚ)
              (g : (k : ℕ) → z = Int.ofNat k → (Fin n → H) → ℚ),
              (∀ (m : ℕ) (_ : z = Int.negSucc m), f z c = 0) →
              (∀ (k : ℕ) (hk : z = Int.ofNat k), f z c = g k hk α) →
              f z c =
                (match (generalizing := false) hdim : z with
                  | .negSucc _ => fun _ : Fin n → H => (0 : ℚ)
                  | .ofNat k => g k hdim) α := by
            intro z P c f g hneg hpos
            cases z with
            | negSucc m => exact hneg m rfl
            | ofNat k => exact hpos k rfl
          refine hStep _
            (fun x => ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left x)
            (descendantEvaluationCycle Y n β b)
            (fun x c => evalCycle x c α)
            _ ?_ ?_
          · intro m hm
            have hneg : ∀ (x : ℤ) (_ : x = Int.negSucc m)
                (c : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup
                  (schemePower Y.over n).left x), evalCycle x c α = 0 := by
              rintro _ rfl c
              rfl
            exact hneg _ hm (descendantEvaluationCycle Y n β b)
          · intro k hk
            have hpos : ∀ (x : ℤ) (hx : x = Int.ofNat k)
                (c : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup
                  (schemePower Y.over n).left x),
                evalCycle x c α =
                  mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n)))
                    (2 * k)
                    (DirectSum.component ℚ ℕ
                      (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
                        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
                      (externalCupProduct ℚ n
                        (fun i => complexAnalytification.map
                          (Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
                            (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))) α))
                    (by simpa only [hx] using
                      (projectiveCycleClass (schemePower Y.over n) x c)) := by
              rintro _ rfl c
              rfl
            exact hpos _ hk (descendantEvaluationCycle Y n β b)
        intro β
        obtain ⟨Fβ, hFβ_eq, hFβ_circ⟩ := hEval _ (descendantEvaluationCycle Y n β b)
        exact ⟨Fβ, fun α => (hFβ_eq α).trans (hEvalDesc β α), hFβ_circ⟩
      choose Fβ hFβ_eq hFβ_circ using hFixedβ
      let s := (representedStableMapHomologyClasses_finite Y d).toFinset
      refine ⟨∑ β ∈ s, Fβ β, ?_, ?_⟩
      · intro α
        simp only [sum_apply, hFβ_eq]
        rfl
      · intro F_C z v
        dsimp only [F_C]
        rw [hExtSum, hExtSum]
        exact Finset.sum_congr rfl fun β _ => hFβ_circ β z v
  obtain ⟨F, hF, hCircle⟩ := hF
  refine ⟨D, hD, F, hF, ?_⟩
  have hCancel : ∀ (z : Circle) (w : Fin n → ℂ ⊗[ℚ] H),
      (formStabilizerScalarExtension F ℂ) (fun i =>
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (w i)) =
      (formStabilizerScalarExtension F ℂ) w := by
    intro z w
    have hc : ∀ (x : ℂ ⊗[ℚ] H),
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) x =
        D.complexWeightAction z x := by
      intro x
      have h := (CircleAction.circle_action_complexification D).2 z
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    have heq : (fun i =>
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (w i)) =
        (fun i => D.complexWeightAction z (w i)) :=
      funext fun i => hc (w i)
    rw [heq]
    exact hCircle z w
  exact rationalFormHodgeInvariant H D n F hCancel

end HodgeAtoms
