module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
import all HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
import HodgeAtoms.Nodes.def.iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Bundle
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Projection formula for the actual weight-one pairing: on the Borel-generated curve
subgroup, the descended weight-one pairing of `h` equals the weight-one equivariant divisor
pairing on a point of the Borel projection of `h.1`, since the weight-one equivariant line
bundle is pulled back from a point. -/
theorem weightOnePairing_proj {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    ∀ (h : borelGeneratedCurveSubgroup W[X,I]),
      ∃ (hρ_one : ∀ (y : ComplexPoint W[X,I]) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ)) = ⟨y, v⟩)
        (hρ_mul : ∀ (s t : ℂˣ) (y : ComplexPoint W[X,I]) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ))))
        (h₁₀ : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hₘ₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hcont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        weightOnePairing g (QuotientAddGroup.mk h) =
          equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
            (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h₁₀ hₘ₀ hcont₀
            ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).map
                (borelApproximationMap (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
                  (fun t y => Subsingleton.elim _ _) 2)).hom h.1) := by
  intro h
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  have hρ_one : ∀ (y : ComplexPoint W[X,I]) (v : ℂ),
      (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ)) = ⟨y, v⟩ := by
    intro y v
    simp
  have hρ_mul : ∀ (s t : ℂˣ) (y : ComplexPoint W[X,I]) (v : ℂ),
      (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ)) =
        ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
          ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩ := by
    intro s t y v
    simp [mul_smul, mul_assoc]
  have hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ) =>
      (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
        TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨?_, ?_⟩
    · exact (continuous_smul.comp (continuous_fst.prodMk
        ((FiberBundle.continuous_proj ℂ (fun _ : ComplexPoint W[X,I] => ℂ)).comp
          continuous_snd))).continuousAt
    · change ContinuousAt (fun p : ℂˣ × TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ) =>
        (p.1 : ℂ) * p.2.2) p₀
      have hsnd : Continuous (fun q : TotalSpace ℂ (fun _ : ComplexPoint W[X,I] => ℂ) =>
          q.2) := by
        rw [continuous_iff_continuousAt]
        intro q₀
        exact ((FiberBundle.continuousAt_totalSpace (F := ℂ)
          (E := fun _ : ComplexPoint W[X,I] => ℂ) id).mp continuousAt_id).2
      exact ((Units.continuous_val.comp continuous_fst).mul
        (hsnd.comp continuous_snd)).continuousAt
  have h₁₀ : ∀ (y : PUnit.{1}) (v : ℂ),
      (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩ := by
    intro y v
    simp
  have hₘ₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
      (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
        ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
          ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩ := by
    intro s t y v
    simp [mul_smul, mul_assoc]
  have hcont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
      (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
        TotalSpace ℂ (fun _ : PUnit.{1} => ℂ))) := by
    have hsnd : Continuous (fun x : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) => x.2) :=
      continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous
    refine (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).comp_continuous_iff.mp ?_
    refine Continuous.prodMk continuous_const ?_
    have hh : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
        (q.1 : ℂ) * q.2.2) :=
      (Units.continuous_val.comp continuous_fst).mul (hsnd.comp continuous_snd)
    simpa using hh
  refine ⟨hρ_one, hρ_mul, hρ_cont, h₁₀, hₘ₀, hcont₀, ?_⟩
  have hf : ∀ (t : ℂˣ) (y : ComplexPoint W[X,I]),
      ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit (t • y) =
        t • ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit y :=
    fun t y => Subsingleton.elim _ _
  have hc1 : (ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ)
        (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) hf 2))
        (equivariantFirstChernClass PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h₁₀ hₘ₀ hcont₀) =
      equivariantFirstChernClass (ComplexPoint W[X,I]) (fun _ => ℂ)
        (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont := by
    obtain ⟨hP₁, hPₘ, hPcont, hpull⟩ :=
      (equivariantFirstChernClass_pullback_dual
        (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) hf).1
        (fun _ : PUnit.{1} => ℂ) (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        h₁₀ hₘ₀ hcont₀
    refine hpull.trans ?_
    have hcore : ∀ (ρP : ∀ (t : ℂˣ) (y : ComplexPoint W[X,I]),
          (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
            fun _ : PUnit.{1} => ℂ) y →L[ℂ]
            (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
              fun _ : PUnit.{1} => ℂ) (t • y))
        (hρP : ∀ (t : ℂˣ) (y : ComplexPoint W[X,I]),
          ρP t y = (t : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        (hP₁ : ∀ (y : ComplexPoint W[X,I])
          (v : (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
            fun _ : PUnit.{1} => ℂ) y),
          (⟨(1 : ℂˣ) • y, ρP 1 y v⟩ :
            TotalSpace ℂ (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
              fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hPₘ : ∀ (s t : ℂˣ) (y : ComplexPoint W[X,I])
          (v : (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
            fun _ : PUnit.{1} => ℂ) y),
          (⟨(s * t) • y, ρP (s * t) y v⟩ :
            TotalSpace ℂ (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
              fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, ρP s (t • y) (ρP t y v)⟩)
        (hPcont : Continuous (fun p : ℂˣ ×
            TotalSpace ℂ (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
              fun _ : PUnit.{1} => ℂ) =>
          (⟨p.1 • p.2.1, ρP p.1 p.2.1 p.2.2⟩ :
            TotalSpace ℂ (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
              fun _ : PUnit.{1} => ℂ)))),
        @borelAssociatedLineBundle (ComplexPoint W[X,I]) _ _ _
          (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
            fun _ : PUnit.{1} => ℂ)
          (fun _ => inferInstanceAs (AddCommGroup ℂ))
          (fun _ => inferInstanceAs (Module ℂ ℂ)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ)
            (E := fun _ : PUnit.{1} => ℂ)
            (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit))
          ρP hP₁ hPₘ hPcont 2 =
        borelAssociatedLineBundle (ComplexPoint W[X,I]) (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
          hρ_one hρ_mul hρ_cont 2 := by
      intro ρP hρP hP₁ hPₘ hPcont
      have h1T : ∀ y, trivializationAt ℂ (fun _ : ComplexPoint W[X,I] => ℂ) y
          = Bundle.Trivial.trivialization (ComplexPoint W[X,I]) ℂ :=
        fun y => Bundle.Trivial.fiberBundle_trivializationAt' (ComplexPoint W[X,I]) ℂ y
      have h1pt : ∀ z, trivializationAt ℂ (fun _ : PUnit.{1} => ℂ) z
          = Bundle.Trivial.trivialization PUnit.{1} ℂ :=
        fun z => Bundle.Trivial.fiberBundle_trivializationAt' PUnit.{1} ℂ z
      have h1P : ∀ y, trivializationAt ℂ
            (⇑(ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) *ᵖ
              fun _ : PUnit.{1} => ℂ) y
          = (Bundle.Trivial.trivialization PUnit.{1} ℂ).pullback
              (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) := by
        intro y
        have hh : FiberBundle.trivializationAt' y
            = (trivializationAt ℂ (fun _ : PUnit.{1} => ℂ)
                (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit y)).pullback
                (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit) :=
          FiberBundle.pullback_trivializationAt' _ y
        exact hh.trans (congrArg
          (fun e => e.pullback (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit))
          (h1pt _))
      unfold borelAssociatedLineBundle
      dsimp only
      congr 1
      funext a b
      congr 1
      funext ⟨e, y⟩
      by_cases h : (e.val a.1 ≠ 0 ∧ e.val b.1 ≠ 0)
      · rw [if_pos h, if_pos h]
        apply ContinuousLinearMap.ext
        intro v
        simp only [h1T, h1P,
          Bundle.Trivialization.continuousLinearMapAt_pullback,
          Bundle.Trivialization.pullback_symmL_apply,
          Bundle.Trivial.symmL_trivialization]
        change (Trivial.trivialization PUnit.{1} ℂ).continuousLinearMapAt ℂ _
            (ρP _ _ (((Trivial.trivialization PUnit.{1} ℂ).pullback
              (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)).symmL ℂ _ v)) = _
        rw [hρP, Bundle.Trivialization.pullback_symmL_apply,
          Bundle.Trivial.symmL_trivialization]
        simp [h.1, h.2] <;> rfl
      · rw [if_neg h, if_neg h]
    unfold equivariantFirstChernClass
    exact congrArg (fun Z : VectorBundleCore ℂ (borelApproximation (ComplexPoint W[X,I]) 2) ℂ
        (Fin (2 + 1) × ComplexPoint W[X,I]) => (-(Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) :
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)))
      (hcore (hP₁ := hP₁) (hPₘ := hPₘ) (hPcont := hPcont)
        (hρP := fun t y => ContinuousLinearMap.ext fun v => rfl))
  have happly : weightOnePairing g (QuotientAddGroup.mk h) =
      equivariantDivisorPairing (ComplexPoint W[X,I]) (fun _ => ℂ)
        (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont h.1 := by
    simp only [weightOnePairing, QuotientAddGroup.lift_mk]
    rfl
  rw [happly, equivariantDivisorPairing_apply, equivariantDivisorPairing_apply, ← hc1]
  exact singularKronecker_integralToComplexHomology_naturality _ _ _

/-- The ordinary subgroup is generated by classes of smooth projective curve maps. -/
theorem masterOrdinarySubgroup_eq_closure {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    masterOrdinarySubgroup g = AddSubgroup.closure
      { q | ∃ (C : Over S) (_ : SmoothOfRelativeDimension 1 C.hom)
          (_ : IsProjective C.hom) (_ : ConnectedSpace C.left) (f : C ⟶ W[X,I]),
          q = masterFibreCurveClass W[X,I] C f } := by
  rfl

open AlgebraicTopology in
/-- Generation by smooth projective fibre curves and fixed sections descends
through the equivariant numerical quotient. -/
theorem equivariantNumericalCurveGroup_eq_top (W : Over S) [MulAction ℂˣ (ComplexPoint W)]
    [ContinuousSMul ℂˣ (ComplexPoint W)] (P : AddSubgroup (EquivariantNumericalCurveGroup W))
    (hf : ∀ (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
      [ConnectedSpace C.left] (f : C ⟶ W), masterFibreCurveClass W C f ∈ P)
    (hs : letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
      ∀ (p : ComplexPoint W) (hp : ∀ t : ℂˣ, t • p = p)
        (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)),
        let sec := borelApproximationMap (ContinuousMap.const PUnit.{1} p)
          (fun t _ => (hp t).symm) 2
        let β := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map sec).hom σ
        ∀ hβ : β ∈ borelGeneratedCurveSubgroup W,
          QuotientAddGroup.mk ⟨β, hβ⟩ ∈ P) :
    P = ⊤ := by
  apply top_unique
  intro z _
  refine QuotientAddGroup.induction_on z ?_
  rintro ⟨b, hb⟩
  let Q := QuotientAddGroup.mk' (equivariantDivisorPairingKernel
    (ComplexPoint W) (borelGeneratedCurveSubgroup W))
  change Q ⟨b, hb⟩ ∈ P
  induction hb using AddSubgroup.closure_induction with
  | mem b hb =>
    rcases hb with ⟨C, hC, hp, hc, f, rfl⟩ | ⟨p, hp, σ, rfl⟩
    · exact hf C f
    · exact hs p hp σ _
  | zero =>
    change Q 0 ∈ P
    rw [map_zero]
    exact P.zero_mem
  | add a b ha hb ia ib =>
    change Q (⟨a, ha⟩ + ⟨b, hb⟩) ∈ P
    rw [map_add]
    exact P.add_mem ia ib
  | neg a ha ia =>
    change Q (-⟨a, ha⟩) ∈ P
    rw [map_neg]
    exact P.neg_mem ia

/-- The ordinary equivariant curve class of the image class of a curve map `f : C ⟶ W`,
with its complex orientation, is the fibre curve class of `f`. -/
theorem ordinaryEquivariantCurveClass_apply_generator (W : Over S)
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    [ConnectedSpace C.left] (f : C ⟶ W)
    (c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2)
    (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
      φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
      ∀ hx : x ∈ φ₀.source,
        (AlgebraicTopology.Singular.relativeHomologyProjection ℤ
          (AlgebraicTopology.Singular.pointComplementPair x) 2).hom c =
          chartLocalClass 1 φ₀ x hx)
    (m : ↥(projectiveEffectiveCurveHomology W))
    (hm : m.1 = IntegralKronecker.integralHomologyMap 2
      (TopCat.ofHom (Point.continuousMap f))
      ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) :
    ordinaryEquivariantCurveClass W m = masterFibreCurveClass W C f := by
  have hceq : c = Classical.choose (integral_complex_fundamental_class 1 C) :=
    (integral_complex_fundamental_class 1 C).unique hc
      (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1
  show QuotientAddGroup.mk
        (⟨(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
            (borelFibreInclusion (ComplexPoint W) 2)).hom
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint W)) 2 m.1), _⟩ :
          borelGeneratedCurveSubgroup W) =
      QuotientAddGroup.mk
        (⟨(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom (Point.continuousMap f) ≫
              borelFibreInclusion (ComplexPoint W) 2)).hom
          (Classical.choose (integral_complex_fundamental_class 1 C)), _⟩ :
          borelGeneratedCurveSubgroup W)
  have hrep : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelFibreInclusion (ComplexPoint W) 2)).hom
      (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint W)) 2 m.1) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (Point.continuousMap f) ≫
          borelFibreInclusion (ComplexPoint W) 2)).hom
      (Classical.choose (integral_complex_fundamental_class 1 C)) := by
    rw [hm, IntegralKronecker.homologyComparison_naturality,
      AddEquiv.apply_symm_apply, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, hceq]
    rfl
  congr 1
  exact Subtype.ext hrep

end HodgeAtoms
