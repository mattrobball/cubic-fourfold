module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_lifted_coboundary
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_frame
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import StacksFrontier.Algebra.Category.Grp.Products
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.connection_log_triple_identity
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Coordinates

public section

open CategoryTheory Limits Opposite TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Step 1 of assessment 657 for `connection_log_c1_class`: the normalized logarithm
cochain (transported to the exponential sequence) and the frame-extension cochain
satisfy `δh = S.f(ρ⁻¹z)`, `E.g(σ) = res(1)` componentwise, and
`δσ = -E.f(S.g(h))`. -/
@[blueprint "connection_log_cochain_pair"]
theorem connectionLogCochainPair {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    [hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω]
    {κ : Type} (U : κ → Opens (TopCat.of Y)) (r : κ → ι)
    (hU : IsOpenCover U)
    (hr : ∀ j, (U j : Set Y) ⊆ Z.baseSet (r j))
    (f : κ → κ → Y → ℂ)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (hexp : ∀ j k, ∀ y ∈ U j ⊓ U k,
      Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ))
    (hcont : ∀ j k, ContinuousOn (f j k) ((U j ⊓ U k : Opens Y) : Set Y))
    (hcocycle : ∀ s : Fin 3 → κ, let W := ∏ᶜ (U ∘ s)
      ∀ (y : Y) (hy : y ∈ W),
        let X := TopCat.of Y
        let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
        let zₛ := Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
          (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
        let m : ℤ :=
          (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
        f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
          (2 * Real.pi * Complex.I) * (m : ℂ))
    (E : FrameExtension n Y Z.Fiber)
    (ρ : (exponentialSequence n Y).X₁ ≅
      TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ))
    (hρ : ρ = (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).mapIso
      AddEquiv.ulift.toAddCommGrpIso) :
    ∃ h : ↑(((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).X 1),
    ∃ σ : ↑(((cechComplexFunctor U).obj E.X.obj).X 0),
      ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h =
        (((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
          ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
            (((cechComplexFunctor U).obj
              (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) ∧
      (∀ a : Fin 1 → κ,
        E.g.hom.app (op (∏ᶜ (U ∘ a)))
            ((Pi.π (fun a : Fin 1 → κ => E.X.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom σ) =
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from (∏ᶜ (U ∘ a))).op
            (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat
              Limits.terminalIsTerminal).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)))
                (ULift.up 1))) ∧
      ((((cechComplexFunctor U).obj E.X.obj).d 0 1).hom σ =
        -(((cechComplexFunctor U).map E.f.hom).f 1).hom
          ((((cechComplexFunctor U).map (exponentialSequence n Y).g.hom).f 1).hom h)) := by
  classical
  obtain ⟨h₁, hh₁pt, hh₁δ⟩ :=
    connectionLogLiftedCoboundary Y Z hZ U r hU hr f z hexp hcont hcocycle
  let h : ↑(((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).X 1) := h₁
  have hτ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hframes : ∀ j, ∃ s : LocalFrame n Y Z.Fiber (U j),
      ∀ x : (U j), (Z.localTriv (r j)).continuousLinearMapAt ℂ x.1 (s.toSection x) = 1 := by
    intro j
    let sec : ∀ x : (U j), Z.Fiber x.1 := fun x => (Z.localTriv (r j)).symmL ℂ x.1 1
    have hcoord : ∀ x : (U j),
        (Z.localTriv (r j)).continuousLinearMapAt ℂ x.1 (sec x) = 1 := fun x =>
      (Z.localTriv (r j)).continuousLinearMapAt_symmL (hr j x.2) 1
    have hne : ∀ x, sec x ≠ 0 := by
      intro x hx
      have hc := hcoord x
      rw [hx, map_zero] at hc
      exact one_ne_zero hc.symm
    have hdiff : ContMDiff 𝓘(ℂ, Fin n → ℂ) ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun x : (U j) => (⟨x.1, sec x⟩ : TotalSpace ℂ Z.Fiber)) := by
      intro x
      have hOn : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) ω
          (fun y : Y => (⟨y, (Z.localTriv (r j)).symmL ℂ y 1⟩ : TotalSpace ℂ Z.Fiber))
          ((U j : Opens (TopCat.of Y)) : Set Y) :=
        (Z.localTriv (r j)).contMDiffOn_section_symmL
          (fun y hy => hr j hy) contMDiffOn_const
      exact ContMDiffAt.comp x (hOn.contMDiffAt ((U j).2.mem_nhds x.2))
        contMDiff_subtypeVal.contMDiffAt
    exact ⟨⟨sec, LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff sec hne hdiff⟩, hcoord⟩
  choose s hs using hframes
  let g : ∀ a : Fin 2 → κ,
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of Y))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
        (op (∏ᶜ (U ∘ a))) := fun a =>
    (Pi.π (fun a : Fin 2 → κ =>
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of Y))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
        (op (∏ᶜ (U ∘ a)))) a).hom
      ((((cechComplexFunctor U).map (exponentialSequence n Y).g.hom).f 1).hom h)
  have hscale : ∀ (a : Fin 2 → κ) (x : (∏ᶜ (U ∘ a) : Opens (TopCat.of Y))),
      (s (a 0)).toSection ⟨x.1, (Pi.π (U ∘ a) 0).le x.2⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) _
          (op (∏ᶜ (U ∘ a))) (Additive.toMul (g a)).val x) •
          (s (a 1)).toSection ⟨x.1, (Pi.π (U ∘ a) 1).le x.2⟩ := by
    intro a x
    have hx0 : x.1 ∈ U (a 0) := (Pi.π (U ∘ a) 0).le x.2
    have hx1 : x.1 ∈ U (a 1) := (Pi.π (U ∘ a) 1).le x.2
    have hga : (exponentialSequence n Y).g.hom.app (op (∏ᶜ (U ∘ a)))
        ((Pi.π (fun a : Fin 2 → κ =>
          (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom h) = g a := by
      have hmap := TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U
        (exponentialSequence n Y).X₂.obj (exponentialSequence n Y).g.hom 1 a
      exact (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm.trans
        ((CategoryTheory.ConcreteCategory.congr_hom hmap h).symm.trans
          (CategoryTheory.ConcreteCategory.comp_apply _ _ _))
    have hscalar : TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) _
        (op (∏ᶜ (U ∘ a))) (Additive.toMul (g a)).val x
        = Z.coordChange (r (a 0)) (r (a 1)) x.1 1 := by
      have hgval := exponentialSequence_g_apply n Y (∏ᶜ (U ∘ a))
        ((Pi.π (fun a : Fin 2 → κ =>
          (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom h) x
      rw [hga] at hgval
      have hhval : TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) Y
          (op (∏ᶜ (U ∘ a)))
          ((Pi.π (fun a : Fin 2 → κ =>
            (exponentialSequence n Y).X₂.obj.obj (op (∏ᶜ (U ∘ a)))) a).hom h) x
          = f (a 0) (a 1) x.1 / (2 * Real.pi * Complex.I) := hh₁pt a x
      rw [hhval] at hgval
      refine hgval.trans ?_
      rw [mul_div_cancel₀ _ hτ]
      exact hexp (a 0) (a 1) x.1 ⟨hx0, hx1⟩
    have hmem : x.1 ∈ Z.baseSet (Z.indexAt x.1) ∩ Z.baseSet (r (a 0)) ∩
        Z.baseSet (r (a 1)) :=
      ⟨⟨Z.mem_baseSet_at x.1, hr (a 0) hx0⟩, hr (a 1) hx1⟩
    have hcomp := Z.coordChange_comp (Z.indexAt x.1) (r (a 0)) (r (a 1)) x.1 hmem
      ((s (a 0)).toSection ⟨x.1, hx0⟩)
    have h0 : Z.coordChange (Z.indexAt x.1) (r (a 0)) x.1
        ((s (a 0)).toSection ⟨x.1, hx0⟩) = 1 := by
      have hcc := hs (a 0) ⟨x.1, hx0⟩
      rwa [Z.localTriv_continuousLinearMapAt (hr (a 0) hx0)] at hcc
    have hL : (Z.localTriv (r (a 1))).continuousLinearMapAt ℂ x.1
        ((s (a 0)).toSection ⟨x.1, hx0⟩)
        = Z.coordChange (r (a 0)) (r (a 1)) x.1 1 := by
      rw [Z.localTriv_continuousLinearMapAt (hr (a 1) hx1)]
      exact hcomp.symm.trans (congrArg _ h0)
    have hR : (Z.localTriv (r (a 1))).continuousLinearMapAt ℂ x.1
        ((TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin n → ℂ) _
          (op (∏ᶜ (U ∘ a))) (Additive.toMul (g a)).val x) •
          (s (a 1)).toSection ⟨x.1, hx1⟩)
        = Z.coordChange (r (a 0)) (r (a 1)) x.1 1 := by
      rw [map_smul, hs (a 1) ⟨x.1, hx1⟩, smul_eq_mul, mul_one, hscalar]
    exact Function.LeftInverse.injective
      (g := (Z.localTriv (r (a 1))).symmL ℂ x.1)
      (fun v => (Z.localTriv (r (a 1))).symmL_continuousLinearMapAt (hr (a 1) hx1) v)
      (hL.trans hR.symm)
  have hδh : ((((cechComplexFunctor U).obj (exponentialSequence n Y).X₂.obj).d 1 2).hom h =
        (((cechComplexFunctor U).map (exponentialSequence n Y).f.hom).f 2).hom
          ((((cechComplexFunctor U).map ρ.inv.hom).f 2).hom
            (((cechComplexFunctor U).obj
              (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))) :=
    connectionLogTripleIdentity Y U z ρ hρ h (fun s y hy => hh₁δ s y hy)
  obtain ⟨σ, hσg, hσδ⟩ := connectionLogFrame E U s g hscale
  refine ⟨h, σ, hδh, hσg, ?_⟩
  rw [hσδ]
  congr 2
  have hgh : (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 2 → κ =>
          ((CategoryTheory.Sheaf.additiveUnitsFunctor
              (Opens.grothendieckTopology (TopCat.of Y))).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
            (op (∏ᶜ (U ∘ a))))).hom.hom
        ((((cechComplexFunctor U).map (exponentialSequence n Y).g.hom).f 1).hom h) = g := by
    funext a
    exact Stacks.AddCommGrpCat.piIsoPi_hom_apply _ _ _
  have hinv := congrArg (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 2 → κ =>
          ((CategoryTheory.Sheaf.additiveUnitsFunctor
              (Opens.grothendieckTopology (TopCat.of Y))).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
            (op (∏ᶜ (U ∘ a))))).inv.hom hgh
  have e1 : (Stacks.AddCommGrpCat.piIsoPi
        (fun a : Fin 2 → κ =>
          ((CategoryTheory.Sheaf.additiveUnitsFunctor
              (Opens.grothendieckTopology (TopCat.of Y))).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
              (op (∏ᶜ (U ∘ a))))).inv.hom
        ((Stacks.AddCommGrpCat.piIsoPi
          (fun a : Fin 2 → κ =>
            ((CategoryTheory.Sheaf.additiveUnitsFunctor
                (Opens.grothendieckTopology (TopCat.of Y))).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj
                (op (∏ᶜ (U ∘ a))))).hom.hom
          ((((cechComplexFunctor U).map (exponentialSequence n Y).g.hom).f 1).hom h)) =
      ((((cechComplexFunctor U).map (exponentialSequence n Y).g.hom).f 1).hom h) :=
    CategoryTheory.Iso.hom_inv_id_apply _ _
  rw [e1] at hinv
  exact hinv.symm

end HodgeAtoms
