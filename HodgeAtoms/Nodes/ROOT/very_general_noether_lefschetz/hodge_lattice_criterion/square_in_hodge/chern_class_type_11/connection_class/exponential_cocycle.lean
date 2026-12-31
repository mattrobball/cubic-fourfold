module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
import TauCeti.Geometry.Manifold.SmoothGoodCover.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_smooth
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_cocycle
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_c1_class

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a refinement of the bundle cover, logarithms of the transition functions have a
Čech coboundary valued in 2πi times the integer cocycle of the exponential Chern class. -/
@[blueprint "connection_exponential_cocycle"]
theorem connectionExponentialCocycle {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y] {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω) :
    letI := hZ
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∃ (κ : Type) (U : κ → Opens X) (r : κ → ι),
      ∃ (hU : IsOpenCover U)
        (_hr : ∀ j, (U j : Set Y) ⊆ Z.baseSet (r j))
        (f : κ → κ → Y → ℂ)
        (z : ((cechComplexFunctor U).obj F.obj).cycles 2),
        (∀ j k, ∀ y ∈ U j ⊓ U k,
          ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y ∧
            Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ)) ∧
        (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
          ∀ (y : Y) (hy : y ∈ W),
            let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
              (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
            let m : ℤ := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
              (TopCat.Presheaf.germ F.obj W y hy zₛ)
            f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
              (2 * Real.pi * Complex.I) * (m : ℂ)) ∧
        (let a := cechToSheafCohomologyComparison X κ U hU F 2
            (((cechComplexFunctor U).obj F.obj).homologyπ 2 z)
         let c := SheafSingular.singularToConstantSheafCohomology n Y 2
            (integralFirstChernClass n Y Z.Fiber)
         a = c ∨ a = -c) := by
  classical
  letI := hZ
  let X := TopCat.of Y
  let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
  have hgeom :
      ∃ (κ : Type) (U : κ → Opens X) (r : κ → ι),
        ∃ (hU : IsOpenCover U)
          (_hr : ∀ j, (U j : Set Y) ⊆ Z.baseSet (r j))
          (f : κ → κ → Y → ℂ)
          (z : ((cechComplexFunctor U).obj F.obj).cycles 2),
          (∀ j k, ∀ y ∈ U j ⊓ U k,
            ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y ∧
              Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ)) ∧
          (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
            ∀ (y : Y) (hy : y ∈ W),
              let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
                (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
              let m : ℤ :=
                (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
                  (TopCat.Presheaf.germ F.obj W y hy zₛ)
              f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
                (2 * Real.pi * Complex.I) * (m : ℂ)) := by
    have hgoodCover :
        ∃ (C : TauCeti.SmoothGoodCover (𝓘(ℝ, Fin n → ℂ)) (M := Y))
          (r : C.Index → ι),
          IsOpenCover C.openSet ∧ ∀ j, (C.openSet j : Set Y) ⊆ Z.baseSet (r j) := by
      let V : ι → Opens Y := fun i => ⟨Z.baseSet i, Z.isOpen_baseSet i⟩
      have hV : ∀ y : Y, ∃ i, y ∈ V i := by
        intro y
        exact ⟨Z.indexAt y, Z.mem_baseSet_at y⟩
      obtain ⟨C, href⟩ :=
        TauCeti.exists_smoothGoodCover_refining (I := 𝓘(ℝ, Fin n → ℂ)) V hV
      let r : C.Index → ι := fun j => Classical.choose (href j)
      refine ⟨C, r, C.isOpenCover, ?_⟩
      intro j y hy
      have hsub : C.openSet j ≤ V (r j) := Classical.choose_spec (href j)
      exact hsub hy
    obtain ⟨C, r, hU, hr⟩ := hgoodCover
    let κ := C.Index
    let U := C.openSet
    let trans (j k : κ) (y : Y) : ℂ := Z.coordChange (r j) (r k) y (1 : ℂ)
    have hdata :
        ∃ (f : κ → κ → Y → ℂ)
          (z : ((cechComplexFunctor U).obj F.obj).cycles 2),
          (∀ j k, ∀ y ∈ U j ⊓ U k,
            ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y ∧
              Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ)) ∧
          (∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
            ∀ (y : Y) (hy : y ∈ W),
              let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
                (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
              let m : ℤ :=
                (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
                  (TopCat.Presheaf.germ F.obj W y hy zₛ)
              f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
                (2 * Real.pi * Complex.I) * (m : ℂ)) := by
      have hlogExists (j k : κ)
          (hW : ((U j ⊓ U k : Opens Y) : Set Y).Nonempty) :
          ∃ g : Y → ℂ, ContinuousOn g (U j ⊓ U k : Set Y) ∧
            Set.EqOn (Complex.exp ∘ g) (trans j k) (U j ⊓ U k : Set Y) := by
        let s : Finset κ := {j, k}
        have hs : s.Nonempty := ⟨j, by simp [s]⟩
        have hs_inf : s.inf U = U j ⊓ U k := by simp [s]
        have hs_inf' : s.inf C.openSet = U j ⊓ U k := by simpa [U] using hs_inf
        have hcontract : ContractibleSpace ↥(U j ⊓ U k) := by
          rw [← hs_inf]
          exact C.contractibleSpace_inf s hs (by simpa [hs_inf'] using hW)
        letI : ContractibleSpace ↥(U j ⊓ U k) := hcontract
        let e : ↥(U j ⊓ U k) ≃ₜ ↥((U j : Set Y) ∩ (U k : Set Y)) :=
          Homeomorph.ofEqSubtypes (by
            funext y
            simp)
        have hsimple : IsSimplyConnected (U j ⊓ U k : Set Y) := by
          change SimplyConnectedSpace ↥((U j : Set Y) ∩ (U k : Set Y))
          exact e.toHomotopyEquiv.simplyConnectedSpace
        letI : LocallyPathConnectedSpace Y :=
          ChartedSpace.locallyPathConnectedSpace (Fin n → ℂ) Y
        have hsub : (U j ⊓ U k : Set Y) ⊆ Z.baseSet (r j) ∩ Z.baseSet (r k) := by
          intro y hy
          exact ⟨hr j hy.1, hr k hy.2⟩
        have hcont : ContinuousOn (trans j k) (U j ⊓ U k : Set Y) := by
          have hcoord :
              ContinuousOn (fun y => Z.coordChange (r j) (r k) y)
                (Z.baseSet (r j) ∩ Z.baseSet (r k)) := Z.continuousOn_coordChange (r j) (r k)
          have hcoord' := hcoord.mono hsub
          exact ContinuousOn.clm_apply hcoord' continuousOn_const
        have hnonzero (y : Y) (hy : y ∈ U j ⊓ U k) : trans j k y ≠ 0 := by
          change Z.coordChange (r j) (r k) y (1 : ℂ) ≠ 0
          intro h
          have hyj : y ∈ Z.baseSet (r j) := hr j hy.1
          have hyk : y ∈ Z.baseSet (r k) := hr k hy.2
          have htriple :
              y ∈ Z.baseSet (r j) ∩ Z.baseSet (r k) ∩ Z.baseSet (r j) := by
            simp only [Set.mem_inter_iff]
            exact ⟨⟨hyj, hyk⟩, hyj⟩
          have hcomp := VectorBundleCore.coordChange_comp Z (r j) (r k) (r j) y
            htriple (1 : ℂ)
          rw [h, map_zero, Z.coordChange_self (r j) y hyj (1 : ℂ)] at hcomp
          exact zero_ne_one hcomp
        have h0 : 0 ∉ trans j k '' (U j ⊓ U k : Set Y) := by
          rintro ⟨y, hy, hzero⟩
          exact hnonzero y hy hzero
        exact Complex.exists_continuousOn_eqOn_exp_comp hsimple (U j ⊓ U k).isOpen hcont h0
      let f : κ → κ → Y → ℂ := fun j k =>
        if hW : ((U j ⊓ U k : Opens Y) : Set Y).Nonempty then
          Classical.choose (hlogExists j k hW)
        else fun _ => 0
      have hlog_exp : ∀ j k, ∀ y ∈ U j ⊓ U k, Complex.exp (f j k y) = trans j k y := by
        intro j k y hy
        have hW : ((U j ⊓ U k : Opens Y) : Set Y).Nonempty := ⟨y, hy⟩
        have h := (Classical.choose_spec (hlogExists j k hW)).2 hy
        dsimp only [f]
        rw [dif_pos hW]
        exact h
      have hregular : ∀ j k, ∀ y ∈ U j ⊓ U k,
          ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y := by
        intro j k y hy
        have hfcont : ContinuousOn (f j k) (U j ⊓ U k : Opens Y) := by
          by_cases hW : ((U j ⊓ U k : Opens Y) : Set Y).Nonempty
          · dsimp only [f]
            rw [dif_pos hW]
            exact (Classical.choose_spec (hlogExists j k hW)).1
          · dsimp only [f]
            rw [dif_neg hW]
            exact continuousOn_const
        have hsub : ((U j ⊓ U k : Opens Y) : Set Y) ⊆
            Z.baseSet (r j) ∩ Z.baseSet (r k) := by
          intro x hx
          exact ⟨hr j hx.1, hr k hx.2⟩
        have hexp : ∀ x ∈ (U j ⊓ U k : Opens Y),
            Complex.exp (f j k x) = Z.coordChange (r j) (r k) x (1 : ℂ) := by
          intro x hx
          simpa [trans] using hlog_exp j k x hx
        exact connectionLogSmooth Y Z hZ (r j) (r k) (U j ⊓ U k : Set Y)
          (U j ⊓ U k).isOpen hsub (f j k) hfcont hexp y hy
      have hlogs : ∀ j k, ∀ y ∈ U j ⊓ U k,
          ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y ∧
            Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ) := by
        intro j k y hy
        exact ⟨hregular j k y hy, by simpa [trans] using hlog_exp j k y hy⟩
      have hz :
          ∃ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
            ∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
            ∀ (y : Y) (hy : y ∈ W),
              let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
                (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
              let m : ℤ :=
                (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
                  (TopCat.Presheaf.germ F.obj W y hy zₛ)
              f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
                (2 * Real.pi * Complex.I) * (m : ℂ) := by
        exact connectionLogCocycle Y Z hZ C r hr f (fun j k y hy => hregular j k y hy) (by
          intro j k y hy
          simpa [trans] using hlog_exp j k y hy)
      obtain ⟨z, hcocycle⟩ := hz
      exact ⟨f, z, hlogs, hcocycle⟩
    obtain ⟨f, z, hlogs, hcocycle⟩ := hdata
    exact ⟨κ, U, r, hU, hr, f, z, hlogs, hcocycle⟩
  obtain ⟨κ, U, r, hU, hr, f, z, hlogs, hcocycle⟩ := hgeom
  have hclass :
      (let a := cechToSheafCohomologyComparison X κ U hU F 2
          (((cechComplexFunctor U).obj F.obj).homologyπ 2 z)
       let c := SheafSingular.singularToConstantSheafCohomology n Y 2
          (integralFirstChernClass n Y Z.Fiber)
       a = c ∨ a = -c) := by
    exact connectionLogC1Class Y Z hZ U r hU hr f z
      (fun j k y hy => (hlogs j k y hy).2)
      (fun j k y hy => ((hlogs j k y hy).1.continuousAt).continuousWithinAt) hcocycle
  exact ⟨κ, U, r, hU, hr, f, z, hlogs, hcocycle, hclass⟩

end HodgeAtoms
