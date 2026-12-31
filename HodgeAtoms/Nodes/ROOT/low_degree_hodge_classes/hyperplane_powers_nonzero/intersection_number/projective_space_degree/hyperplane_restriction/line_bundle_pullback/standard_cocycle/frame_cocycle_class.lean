module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCochainOfPairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechPair_cechCochainOfPairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3_public.cechD_neg_eq_zero_of_pairs
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.cech_sigma_cycle
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.comparison_cech_to_h
import Oka.Topology.Sheaves.Cohomology.CechDegreeOne
import TauCeti.CategoryTheory.Sites.Units

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite Bundle Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

variable (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

/-- Let `L` be a holomorphic line bundle on a complex manifold `M`, `(W_a)` an open cover of
`M` with holomorphic local frames `e_a` on `W_a`, and units `c_ab` of the holomorphic
functions on `W_a ∩ W_b` with `e_b = c_ab e_a`. Then the Mathlib Čech complex of `O^*` for
`W` has 1-cycles `z` and `z_inv` whose pair components are the restrictions of `c_ab` and
of the inverse units, and the Čech-to-sheaf comparison sends their classes to `lineBundleClass`
and to its negative.

Proof route: set `g = cechCochainOfPairs` of the inverse units so frames obey
`e_a = g_ab e_b`; prove the triple law by cancelling the nonzero frame; apply
`lineBundleClass_eq_cechToH` to get the class of `-g`; transport `-g` and `g` to Mathlib
cycles by `cechSigmaOfMathlib_cycle`; identify with `cechToSheafCohomologyComparison_one_eq_cechToH`;
use `cechToH_add` for the reciprocal sign. -/
theorem frameCocycle_cech_class
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    (A : Type) (W : A → TopologicalSpace.Opens (TopCat.of M))
    (hW : TopologicalSpace.IsOpenCover W)
    (e_frame : ∀ a_idx : A, LocalFrame d M L (W a_idx))
    (c : ∀ a_idx b_idx : A,
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
        (op (W a_idx ⊓ W b_idx)))ˣ)
    (hc : ∀ (a_idx b_idx : A) (x : (W a_idx ⊓ W b_idx : TopologicalSpace.Opens M)),
      (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _
          (op ((W a_idx ⊓ W b_idx : TopologicalSpace.Opens M)))
          (c a_idx b_idx).val x) • (e_frame a_idx).toSection ⟨x.1, x.2.1⟩) :
    let Ostar := (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M)
    let C_W := (CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens (TopCat.of M)) (A := AddCommGrpCat.{0}) W).obj
      ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M))
        AddCommGrpCat.{0}).obj Ostar)
    ∃ (z z_inv : C_W.cycles 1),
      (∀ p : Fin 2 → A,
        AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z =
        Ostar.obj.map (homOfLE (le_inf
          (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
          (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
          (Additive.ofMul (c (p (0 : Fin 2)) (p (1 : Fin 2))))) ∧
      (∀ p : Fin 2 → A,
        AddCommGrpCat.Hom.hom (C_W.iCycles 1 ≫ Limits.Pi.π _ p) z_inv =
        Ostar.obj.map (homOfLE (le_inf
          (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
          (CategoryTheory.leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2))))).op
          (Additive.ofMul
            (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
              (op (W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)))))ˣ)
            ((c (p (0 : Fin 2)) (p (1 : Fin 2)))⁻¹))) ∧
      cechToSheafCohomologyComparison (TopCat.of M) A W hW Ostar 1
        ((C_W.homologyπ 1).hom z) = lineBundleClass d M L ∧
      cechToSheafCohomologyComparison (TopCat.of M) A W hW Ostar 1
        ((C_W.homologyπ 1).hom z_inv) = -lineBundleClass d M L := by
  intro Ostar C_W
  -- Oka cochain of inverse units: frames satisfy e_a = g_ab e_b.
  let γ_inv : ∀ a_idx b_idx : A, Ostar.obj.obj (op (W a_idx ⊓ W b_idx)) :=
    fun a_idx b_idx => Additive.ofMul
      (α := ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
        (op (W a_idx ⊓ W b_idx)))ˣ)
      ((c a_idx b_idx)⁻¹)
  let g : TopCat.Presheaf.CechCochain (X := TopCat.of M) W Ostar.obj 1 :=
    cechCochainOfPairs γ_inv
  -- Frames rewritten in the lineBundleClass_eq_cechToH convention.
  have hs : ∀ a_idx b_idx (x : ↥(W a_idx ⊓ W b_idx)),
      (e_frame a_idx).toSection ⟨x.1, (inf_le_left : W a_idx ⊓ W b_idx ≤ W a_idx) x.2⟩ =
        (((Additive.toMul (cechPair g a_idx b_idx) :
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
              (Opposite.op (W a_idx ⊓ W b_idx)))ˣ) :
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
            (Opposite.op (W a_idx ⊓ W b_idx))) x) •
          (e_frame b_idx).toSection ⟨x.1, (inf_le_right : W a_idx ⊓ W b_idx ≤ W b_idx) x.2⟩ := by
    intro a_idx b_idx x
    have hc' := hc a_idx b_idx x
    set cab := c a_idx b_idx
    -- Use CoeFun for section evaluation (toFun is sealed).
    set scal : ℂ := (cab.val : _) x
    have hmul1 : ((cab⁻¹).val : _) x * scal = 1 := by
      have hsec : (cab⁻¹).val * cab.val =
          (1 : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
            (op (W a_idx ⊓ W b_idx))) := Units.inv_mul cab
      have hx := congrArg (fun f : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj
          (op (W a_idx ⊓ W b_idx)) => (f : _) x) hsec
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        TauCeti.holomorphicStructureSheaf.one_apply] at hx
      simpa [scal] using hx
    have hscal_ne : scal ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul1
      exact zero_ne_one hmul1
    have hinv_eval : ((cab⁻¹).val : _) x = scal⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul1
    -- hc' uses toFun; align with CoeFun
    have hc'' : (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ =
        scal • (e_frame a_idx).toSection ⟨x.1, x.2.1⟩ := by
      simpa [scal] using hc'
    have hrew : (e_frame a_idx).toSection ⟨x.1, x.2.1⟩ =
        scal⁻¹ • (e_frame b_idx).toSection ⟨x.1, x.2.2⟩ := by
      have h := congrArg (fun v => scal⁻¹ • v) hc''
      simpa [inv_smul_smul₀ hscal_ne] using h.symm
    rw [cechPair_cechCochainOfPairs, toMul_ofMul]
    -- goal: e_a = ((cab⁻¹).val) x • e_b
    rw [hinv_eval]
    exact hrew
  -- Triple law for g by cancelling the nonzero frame on W_a ∩ W_b ∩ W_c.
  have hg : ∀ a_idx b_idx c_idx,
      Ostar.obj.map (homOfLE
          (show W a_idx ⊓ W b_idx ⊓ W c_idx ≤ W a_idx ⊓ W b_idx from inf_le_left)).op
        (cechPair g a_idx b_idx) +
        Ostar.obj.map (homOfLE
          (show W a_idx ⊓ W b_idx ⊓ W c_idx ≤ W b_idx ⊓ W c_idx from
            le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
          (cechPair g b_idx c_idx) =
      Ostar.obj.map (homOfLE
          (show W a_idx ⊓ W b_idx ⊓ W c_idx ≤ W a_idx ⊓ W c_idx from
            le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
        (cechPair g a_idx c_idx) := by
    intro a_idx b_idx c_idx
    set T : Opens (TopCat.of M) := W a_idx ⊓ W b_idx ⊓ W c_idx
    set hTab : T ≤ W a_idx ⊓ W b_idx := inf_le_left
    set hTbc : T ≤ W b_idx ⊓ W c_idx :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    set hTac : T ≤ W a_idx ⊓ W c_idx :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    -- Unfold cechPair g = γ_inv = ofMul(c⁻¹).
    dsimp only [g]
    rw [cechPair_cechCochainOfPairs, cechPair_cechCochainOfPairs, cechPair_cechCochainOfPairs]
    -- Additive equation ↔ multiplicative Units equation on T; evaluate pointwise.
    refine Additive.toMul.injective (Units.ext (TauCeti.holomorphicStructureSheaf.ext fun x => ?_))
    let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M
    let cabInv : (O.obj.obj (op (W a_idx ⊓ W b_idx)))ˣ := (c a_idx b_idx)⁻¹
    let cbcInv : (O.obj.obj (op (W b_idx ⊓ W c_idx)))ˣ := (c b_idx c_idx)⁻¹
    let cacInv : (O.obj.obj (op (W a_idx ⊓ W c_idx)))ˣ := (c a_idx c_idx)⁻¹
    let uab : (O.obj.obj (op T))ˣ := Additive.toMul
      (Ostar.obj.map (homOfLE hTab).op (Additive.ofMul cabInv))
    let ubc : (O.obj.obj (op T))ˣ := Additive.toMul
      (Ostar.obj.map (homOfLE hTbc).op (Additive.ofMul cbcInv))
    let uac : (O.obj.obj (op T))ˣ := Additive.toMul
      (Ostar.obj.map (homOfLE hTac).op (Additive.ofMul cacInv))
    have hab : (uab : O.obj.obj (op T)) x =
        (cabInv : O.obj.obj (op (W a_idx ⊓ W b_idx))) ⟨x.1, hTab x.2⟩ :=
      holomorphicUnits_map_apply d M hTab cabInv x
    have hbc : (ubc : O.obj.obj (op T)) x =
        (cbcInv : O.obj.obj (op (W b_idx ⊓ W c_idx))) ⟨x.1, hTbc x.2⟩ :=
      holomorphicUnits_map_apply d M hTbc cbcInv x
    have hac : (uac : O.obj.obj (op T)) x =
        (cacInv : O.obj.obj (op (W a_idx ⊓ W c_idx))) ⟨x.1, hTac x.2⟩ :=
      holomorphicUnits_map_apply d M hTac cacInv x
    change ((uab * ubc : (O.obj.obj (op T))ˣ) : O.obj.obj (op T)) x =
      (uac : O.obj.obj (op T)) x
    rw [Units.val_mul, TauCeti.holomorphicStructureSheaf.mul_apply, hab, hbc, hac]
    -- Pointwise: (c_ab)⁻¹(x) * (c_bc)⁻¹(x) = (c_ac)⁻¹(x) via e_c = c_ac•e_a = c_bc•c_ab•e_a.
    set xa : ↥(W a_idx) := ⟨x.1, (hTab.trans inf_le_left) x.2⟩
    set xb : ↥(W b_idx) := ⟨x.1, (hTab.trans inf_le_right) x.2⟩
    set xc : ↥(W c_idx) := ⟨x.1, (hTbc.trans inf_le_right) x.2⟩
    set xab : ↥(W a_idx ⊓ W b_idx) := ⟨x.1, hTab x.2⟩
    set xbc : ↥(W b_idx ⊓ W c_idx) := ⟨x.1, hTbc x.2⟩
    set xac : ↥(W a_idx ⊓ W c_idx) := ⟨x.1, hTac x.2⟩
    set α : ℂ := ((c a_idx b_idx).val : _) xab
    set β : ℂ := ((c b_idx c_idx).val : _) xbc
    set γ : ℂ := ((c a_idx c_idx).val : _) xac
    have hαinv : (cabInv : O.obj.obj (op (W a_idx ⊓ W b_idx))) xab = α⁻¹ := by
      have hsec : cabInv.val * (c a_idx b_idx).val =
          (1 : O.obj.obj (op (W a_idx ⊓ W b_idx))) := by
        simp only [cabInv]; exact Units.inv_mul _
      have hx := congrArg (fun f : O.obj.obj (op (W a_idx ⊓ W b_idx)) => (f : _) xab) hsec
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        TauCeti.holomorphicStructureSheaf.one_apply] at hx
      exact eq_inv_of_mul_eq_one_left (by simpa [α] using hx)
    have hβinv : (cbcInv : O.obj.obj (op (W b_idx ⊓ W c_idx))) xbc = β⁻¹ := by
      have hsec : cbcInv.val * (c b_idx c_idx).val =
          (1 : O.obj.obj (op (W b_idx ⊓ W c_idx))) := by
        simp only [cbcInv]; exact Units.inv_mul _
      have hx := congrArg (fun f : O.obj.obj (op (W b_idx ⊓ W c_idx)) => (f : _) xbc) hsec
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        TauCeti.holomorphicStructureSheaf.one_apply] at hx
      exact eq_inv_of_mul_eq_one_left (by simpa [β] using hx)
    have hγinv : (cacInv : O.obj.obj (op (W a_idx ⊓ W c_idx))) xac = γ⁻¹ := by
      have hsec : cacInv.val * (c a_idx c_idx).val =
          (1 : O.obj.obj (op (W a_idx ⊓ W c_idx))) := by
        simp only [cacInv]; exact Units.inv_mul _
      have hx := congrArg (fun f : O.obj.obj (op (W a_idx ⊓ W c_idx)) => (f : _) xac) hsec
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        TauCeti.holomorphicStructureSheaf.one_apply] at hx
      exact eq_inv_of_mul_eq_one_left (by simpa [γ] using hx)
    rw [hαinv, hβinv, hγinv]
    -- Frame relations: e_b = α•e_a, e_c = β•e_b = γ•e_a ⇒ γ = β*α.
    have heb : (e_frame b_idx).toSection xb =
        α • (e_frame a_idx).toSection xa := by
      have := hc a_idx b_idx xab
      simpa [α, xa, xb, xab] using this
    have hec_bc : (e_frame c_idx).toSection xc =
        β • (e_frame b_idx).toSection xb := by
      have := hc b_idx c_idx xbc
      simpa [β, xb, xc, xbc] using this
    have hec_ac : (e_frame c_idx).toSection xc =
        γ • (e_frame a_idx).toSection xa := by
      have := hc a_idx c_idx xac
      simpa [γ, xa, xc, xac] using this
    have hγeq : γ = β * α := by
      have hchain : (e_frame c_idx).toSection xc =
          (β * α) • (e_frame a_idx).toSection xa := by
        rw [hec_bc, heb, smul_smul]
      have hne := (e_frame a_idx).ne_zero xa
      exact (smul_left_injective (R := ℂ) hne) (hec_ac.symm.trans hchain)
    rw [hγeq, mul_inv_rev, mul_comm]
  have hU : ∀ x : M, ∃ i, x ∈ W i := fun x => hW.exists_mem x
  have hneg : TopCat.Presheaf.cechD W Ostar.obj 1 (-g) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) W Ostar.obj g hg
  have hgD : TopCat.Presheaf.cechD W Ostar.obj 1 g = 0 := by
    have := congrArg Neg.neg hneg
    simpa [map_neg, neg_neg] using this
  -- lineBundleClass = cechToH(-g).
  have hclass : lineBundleClass d M L =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W)
        (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) Ostar (-g) hneg :=
    lineBundleClass_eq_cechToH d M L W hU e_frame g hs hg
  -- Mathlib cycles for -g (direct units) and g (inverse units).
  obtain ⟨z, hz_i, hz_π⟩ := cechSigmaOfMathlib_cycle Ostar W (-g) hneg
  obtain ⟨z_inv, hz_inv_i, hz_inv_π⟩ := cechSigmaOfMathlib_cycle Ostar W g hgD
  refine ⟨z, z_inv, ?_, ?_, ?_, ?_⟩
  · -- pair projections of z equal restrictions of c
    intro p
    have hPi_cech : (∏ᶜ fun a => W (p a)) ≤ TopCat.Presheaf.cechOpen (X := TopCat.of M) W p :=
      le_iInf fun a => leOfHom (Limits.Pi.π _ a)
    have hcech_inf : TopCat.Presheaf.cechOpen (X := TopCat.of M) W p ≤
        W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)) :=
      le_inf (iInf_le _ (0 : Fin 2)) (iInf_le _ (1 : Fin 2))
    have hPi_inf : (∏ᶜ fun a => W (p a)) ≤ W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)) :=
      le_inf (leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
        (leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2)))
    have hγ_neg : -γ_inv (p (0 : Fin 2)) (p (1 : Fin 2)) =
        Additive.ofMul (c (p (0 : Fin 2)) (p (1 : Fin 2))) := by
      dsimp [γ_inv]; exact neg_neg _
    have hcomp : (homOfLE hcech_inf).op ≫ (homOfLE hPi_cech).op = (homOfLE hPi_inf).op :=
      Subsingleton.elim _ _
    refine (hz_π p).trans ?_
    -- map(∏≤cechOpen)((-g)p) = map(∏≤inf)(ofMul c)
    have hgp : (-g) p =
        Ostar.obj.map (homOfLE hcech_inf).op (-γ_inv (p 0) (p 1)) := by
      simp only [g, cechCochainOfPairs, Pi.neg_apply, map_neg]
    rw [hgp, ← ConcreteCategory.comp_apply, ← Ostar.obj.map_comp, hcomp, hγ_neg]
    -- Remaining: two homOfLE proofs of ∏ ≤ W(p0)⊓W(p1) may differ
    exact congrArg (fun (e : _ ⟶ _) =>
      (ConcreteCategory.hom (Ostar.obj.map e) :
          _ → _) (Additive.ofMul (c (p 0) (p 1)))) (Subsingleton.elim _ _)
  · -- pair projections of z_inv equal restrictions of c⁻¹
    intro p
    have hPi_cech : (∏ᶜ fun a => W (p a)) ≤ TopCat.Presheaf.cechOpen (X := TopCat.of M) W p :=
      le_iInf fun a => leOfHom (Limits.Pi.π _ a)
    have hcech_inf : TopCat.Presheaf.cechOpen (X := TopCat.of M) W p ≤
        W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)) :=
      le_inf (iInf_le _ (0 : Fin 2)) (iInf_le _ (1 : Fin 2))
    have hPi_inf : (∏ᶜ fun a => W (p a)) ≤ W (p (0 : Fin 2)) ⊓ W (p (1 : Fin 2)) :=
      le_inf (leOfHom (Limits.Pi.π (W ∘ p) (0 : Fin 2)))
        (leOfHom (Limits.Pi.π (W ∘ p) (1 : Fin 2)))
    have hcomp : (homOfLE hcech_inf).op ≫ (homOfLE hPi_cech).op = (homOfLE hPi_inf).op :=
      Subsingleton.elim _ _
    refine (hz_inv_π p).trans ?_
    have hgp : g p = Ostar.obj.map (homOfLE hcech_inf).op (γ_inv (p 0) (p 1)) := rfl
    rw [hgp, ← ConcreteCategory.comp_apply, ← Ostar.obj.map_comp, hcomp]
  · -- comparison of z is lineBundleClass
    have hcmp := cechToSheafCohomologyComparison_one_eq_cechToH
      (TopCat.of M) A W hW Ostar (-g) hneg z (fun p => hz_π p)
    -- hcmp : comparison (homologyπ z) = cechToH (-g) = lineBundleClass
    rw [hcmp, hclass]
  · -- comparison of z_inv is -lineBundleClass via cechToH_add
    have hcmp_inv := cechToSheafCohomologyComparison_one_eq_cechToH
      (TopCat.of M) A W hW Ostar g hgD z_inv (fun p => hz_inv_π p)
    rw [hcmp_inv]
    have hneg_class :
        TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W)
          (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) Ostar g hgD =
          - TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W)
            (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) Ostar (-g) hneg := by
      set hUtop : (⨆ i, W i) = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (hU x)
      have hadd := TopCat.Sheaf.cechToH_add (X := TopCat.of M) (U := W) hUtop Ostar
        (z := g) (z' := -g) hgD hneg
      have hsum : g + (-g) =
          (0 : TopCat.Presheaf.CechCochain (X := TopCat.of M) W Ostar.obj 1) :=
        add_neg_cancel g
      have hzero :
          TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W) hUtop Ostar (0 : _)
            (by rw [map_zero]) = 0 :=
        (TopCat.Sheaf.cechToH_eq_zero_iff (X := TopCat.of M) (U := W) hUtop Ostar
          (z := 0) (by rw [map_zero])).2 ⟨0, by rw [map_zero]⟩
      have hsum_class :
          TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W) hUtop Ostar (g + (-g))
            (by rw [map_add, hgD, hneg, add_zero]) = 0 := by
        refine (TopCat.Sheaf.cechToH_congr (X := TopCat.of M) (U := W) hUtop Ostar
          hsum _ _).trans hzero
      have : TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W) hUtop Ostar g hgD +
          TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W) hUtop Ostar (-g) hneg = 0 := by
        rw [← hadd, hsum_class]
      exact eq_neg_of_add_eq_zero_left this
    rw [hneg_class, hclass]

end HodgeAtoms
