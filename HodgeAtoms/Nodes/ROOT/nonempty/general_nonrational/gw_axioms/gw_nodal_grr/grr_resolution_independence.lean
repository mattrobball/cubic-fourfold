module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_e_filtration

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- The Chern character operations of a finite locally free module vanish when its small étale
module is a zero object. -/
theorem grrChernCharacter_zero_of_toEtale_isZero
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hzero : IsZero (stackFiniteLocallyFree_toEtale F))
    (j : ℕ) (m : ℤ) :
    (dmStackChernCharacter Y hY).1 F r hF j m = 0 := by
  let X := stackFiniteLocallyFree_toEtale F
  let S : ShortComplex (SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) :=
    ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) (by simp)
  have hzeroEnd : (0 : X ⟶ X) = 𝟙 X := hzero.eq_of_src _ _
  let sp : S.Splitting :=
    { r := 0
      s := 0
      f_r := hzeroEnd
      s_g := hzeroEnd
      id := by
        change (0 : X ⟶ X) + (0 : X ⟶ X) = 𝟙 X
        rw [add_zero]
        exact hzeroEnd }
  have hSE : S.ShortExact := sp.shortExact
  have hadd := ((chernOperations_whitney Y hY).2 F F F r r r hF hF hF
    (0 : X ⟶ X) (0 : X ⟶ X) (by simp) hSE).2 j m
  apply LinearMap.ext
  intro γ
  have h := congrArg (fun L : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) =>
    L γ) hadd
  simp only [LinearMap.add_apply] at h
  have h0 : ((dmStackChernCharacter Y hY).1 F r hF j m) γ + 0 =
      ((dmStackChernCharacter Y hY).1 F r hF j m) γ +
        ((dmStackChernCharacter Y hY).1 F r hF j m) γ := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h0).symm

/-- If `f = l ≫ i` factors through the kernel `i` of the second map of a short exact sequence and
the short complex `(f, g)` is exact, then `l` is an epimorphism. -/
theorem grrShortComplex_epi_of_factor_kernel
    {C : Type*} [Category* C] [Abelian C]
    {A B K D : C} (f : A ⟶ B) (g : B ⟶ D) (i : K ⟶ B) (l : A ⟶ K)
    (w : f ≫ g = 0) (wi : i ≫ g = 0)
    (hf : f = l ≫ i)
    (hex : (ShortComplex.mk f g w).Exact)
    (hK : (ShortComplex.mk i g wi).ShortExact) :
    Epi l := by
  haveI := hK.mono_f
  let e : K ≅ Limits.kernel g :=
    IsLimit.conePointUniqueUpToIso hK.fIsKernel (Limits.limit.isLimit _)
  have he : e.hom ≫ Limits.kernel.ι g = i :=
    IsLimit.conePointUniqueUpToIso_hom_comp hK.fIsKernel (Limits.limit.isLimit _)
      WalkingParallelPair.zero
  have he_inv : e.inv ≫ i = Limits.kernel.ι g := by
    rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hLift : Epi (Limits.kernel.lift g f w) :=
    (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk f g w)).1 hex
  have hcomp : Limits.kernel.lift g f w ≫ e.inv = l := by
    apply (cancel_mono i).1
    rw [Category.assoc, he_inv, Limits.kernel.lift_ι]
    exact hf
  rw [← hcomp]
  infer_instance

/-- If `(f, l ≫ i)` is exact and `i` is a monomorphism, then `(f, l)` is exact. -/
theorem grrShortComplex_exact_of_comp_mono
    {C : Type*} [Category* C] [Abelian C]
    {A B K D : C} (f : A ⟶ B) (l : B ⟶ K) (i : K ⟶ D)
    [Mono i] (w : f ≫ (l ≫ i) = 0) (w' : f ≫ l = 0)
    (hex : (ShortComplex.mk f (l ≫ i) w).Exact) :
    (ShortComplex.mk f l w').Exact := by
  have hex' := (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk f (l ≫ i) w)).1 hex
  rw [ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk f l w')]
  change Epi (Limits.kernel.lift l f w')
  have hrel : Limits.kernel.lift l f w' ≫ (Limits.kernelCompMono l i).inv =
      Limits.kernel.lift (l ≫ i) f w := by
    apply (cancel_mono (Limits.kernel.ι (l ≫ i))).1
    calc
      (Limits.kernel.lift l f w' ≫ (Limits.kernelCompMono l i).inv) ≫
          Limits.kernel.ι (l ≫ i)
          = Limits.kernel.lift l f w' ≫
              ((Limits.kernelCompMono l i).inv ≫ Limits.kernel.ι (l ≫ i)) :=
            Category.assoc _ _ _
      _ = Limits.kernel.lift l f w' ≫ Limits.kernel.ι l := by
            rw [Limits.kernelCompMono_inv, Limits.kernel.lift_ι]
      _ = f := Limits.kernel.lift_ι l f w'
      _ = Limits.kernel.lift (l ≫ i) f w ≫ Limits.kernel.ι (l ≫ i) :=
            (Limits.kernel.lift_ι (l ≫ i) f w).symm
  have hleft : Epi (Limits.kernel.lift l f w' ≫ (Limits.kernelCompMono l i).inv) := by
    rw [hrel]
    exact hex'
  exact (epi_comp_iff_of_isIso (Limits.kernel.lift l f w')
    (Limits.kernelCompMono l i).inv).1 hleft

/-- For an exact finite chain of finite locally free modules of constant ranks on a separated
finite-type Deligne–Mumford stack, the alternating sum of the Chern character operations of the
terms vanishes. -/
theorem grrAltChern_exact_chain_zero
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y)
    (N : ℕ) (E : ℕ → StackFiniteLocallyFreeModule Y.X) (r : ℕ → ℕ)
    (hr : ∀ (i : ℕ) (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((E i).pullback x).rank t = r i)
    (d : ∀ i : ℕ, (E i).carrier ⟶ (E (i + 1)).carrier)
    (hdzero : ∀ i : ℕ, d i ≫ d (i + 1) = 0)
    (hbase : N = 0 → IsZero (stackFiniteLocallyFree_toEtale (E 0)))
    (hmono : 0 < N → Mono (stackFiniteLocallyFree_toEtaleMap (d 0)))
    (hepi : 0 < N → Epi (stackFiniteLocallyFree_toEtaleMap (d (N - 1))))
    (hmiddle : ∀ k : ℕ, k + 1 < N →
      (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap (d k))
        (stackFiniteLocallyFree_toEtaleMap (d (k + 1)))
        (by rw [← stackFiniteLocallyFree_toEtaleMap_comp, hdzero k,
          stackFiniteLocallyFree_toEtaleMap_zero])).Exact)
    (j : ℕ) (m : ℤ) :
    (∑ i ∈ Finset.Icc 0 N, ((i : ℤ).negOnePow) •
      (dmStackChernCharacter Y hY).1 (E i) (r i) (hr i) j m) = 0 := by
  classical
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, Int.negOnePow_zero,
      Units.smul_def, Units.val_one, one_smul]
    exact grrChernCharacter_zero_of_toEtale_isZero hY (E 0) (r 0) (hr 0) (hbase rfl) j m
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hNm : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
    let chE : ℕ → (rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ))) :=
      fun t => (dmStackChernCharacter Y hY).1 (E t) (r t) (hr t) j m
    let Sfrom : ℕ → (rationalChowGroup Y.X m →ₗ[ℚ]
        rationalChowGroup Y.X (m - (j : ℤ))) :=
      fun a => ∑ t ∈ Finset.Icc a N, ((t : ℤ).negOnePow) • chE t
    let PS : ℕ → Prop := fun i =>
      ∃ (Bnext : StackFiniteLocallyFreeModule Y.X) (snext : ℕ)
        (hsnext : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (Bnext.pullback x).rank t = snext)
        (ιnext : Bnext.carrier ⟶ (E (i + 1)).carrier),
        Mono ιnext ∧
        Mono (stackFiniteLocallyFree_toEtaleMap ιnext) ∧
        ∃ (δ : (E i).carrier ⟶ Bnext.carrier),
          δ ≫ ιnext = d i ∧
          Epi (stackFiniteLocallyFree_toEtaleMap δ) ∧
          Sfrom (i + 1) = (((i + 1 : ℕ) : ℤ).negOnePow) •
            (dmStackChernCharacter Y hY).1 Bnext snext hsnext j m
    have hstateTop : PS (N - 1) := by
      dsimp only [PS]
      refine ⟨E (N - 1 + 1), r (N - 1 + 1), hr (N - 1 + 1),
        𝟙 (E (N - 1 + 1)).carrier, ?_, ?_, d (N - 1), ?_, hepi hNpos, ?_⟩
      · infer_instance
      · rw [stackFiniteLocallyFree_toEtaleMap_id]
        infer_instance
      · simp
      · dsimp only [Sfrom]
        rw [hNm, Finset.Icc_self, Finset.sum_singleton]
    let step : ∀ k, k < N - 1 → PS (k + 1) → PS k := by
      intro k hk hstate
      dsimp only [PS] at hstate ⊢
      obtain ⟨Bnext, snext, hsnext, ιnext, hιmono, hιmonoEt, δ, hδeq, hδepi, hS⟩ := hstate
      obtain ⟨B, iB, hmonoB, hBrank, ⟨hzeroB, hBSE⟩, hBlift⟩ :=
        stackFiniteLocallyFree_exists_kernel_of_epi hY.1 δ hδepi
      let s : ℕ := r (k + 1) - snext
      have hs : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (B.pullback x).rank t = s := by
        intro x t
        dsimp only [s]
        rw [hBrank x t, hr (k + 1) x t, hsnext x t]
      have hadd : chE (k + 1) =
          (dmStackChernCharacter Y hY).1 B s hs j m +
            (dmStackChernCharacter Y hY).1 Bnext snext hsnext j m := by
        exact ((chernOperations_whitney Y hY).2 B (E (k + 1)) Bnext s (r (k + 1)) snext
          hs (hr (k + 1)) hsnext (stackFiniteLocallyFree_toEtaleMap iB)
          (stackFiniteLocallyFree_toEtaleMap δ) hzeroB hBSE).2 j m
      have hcompZero : d k ≫ δ = 0 := by
        apply (cancel_mono ιnext).1
        calc
          (d k ≫ δ) ≫ ιnext = d k ≫ (δ ≫ ιnext) := Category.assoc _ _ _
          _ = d k ≫ d (k + 1) := by rw [hδeq]
          _ = 0 := hdzero k
          _ = 0 ≫ ιnext := zero_comp.symm
      obtain ⟨δnew, hδnew_eq⟩ := hBlift (d k) hcompZero
      have hcompZeroEt : stackFiniteLocallyFree_toEtaleMap (d k) ≫
          stackFiniteLocallyFree_toEtaleMap δ = 0 := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, hcompZero,
          stackFiniteLocallyFree_toEtaleMap_zero]
      have hge : stackFiniteLocallyFree_toEtaleMap (d (k + 1)) =
          stackFiniteLocallyFree_toEtaleMap δ ≫ stackFiniteLocallyFree_toEtaleMap ιnext := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, hδeq]
      have hcompEt : stackFiniteLocallyFree_toEtaleMap (d k) ≫
          (stackFiniteLocallyFree_toEtaleMap δ ≫
            stackFiniteLocallyFree_toEtaleMap ιnext) = 0 := by
        calc
          stackFiniteLocallyFree_toEtaleMap (d k) ≫
              (stackFiniteLocallyFree_toEtaleMap δ ≫
                stackFiniteLocallyFree_toEtaleMap ιnext)
              = stackFiniteLocallyFree_toEtaleMap (d k) ≫
                  stackFiniteLocallyFree_toEtaleMap (d (k + 1)) := by rw [← hge]
          _ = stackFiniteLocallyFree_toEtaleMap (d k ≫ d (k + 1)) := by
                rw [stackFiniteLocallyFree_toEtaleMap_comp]
          _ = 0 := by rw [hdzero k, stackFiniteLocallyFree_toEtaleMap_zero]
      have hmid' : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap (d k))
          (stackFiniteLocallyFree_toEtaleMap δ ≫
            stackFiniteLocallyFree_toEtaleMap ιnext) hcompEt).Exact := by
        have hmid := hmiddle k (by omega)
        simpa only [hge] using hmid
      haveI : Mono (stackFiniteLocallyFree_toEtaleMap ιnext) := hιmonoEt
      have hexFactor := grrShortComplex_exact_of_comp_mono
        (stackFiniteLocallyFree_toEtaleMap (d k))
        (stackFiniteLocallyFree_toEtaleMap δ)
        (stackFiniteLocallyFree_toEtaleMap ιnext)
        hcompEt hcompZeroEt hmid'
      have hfac : stackFiniteLocallyFree_toEtaleMap (d k) =
          stackFiniteLocallyFree_toEtaleMap δnew ≫
            stackFiniteLocallyFree_toEtaleMap iB := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, hδnew_eq]
      have hδnew_epi : Epi (stackFiniteLocallyFree_toEtaleMap δnew) :=
        grrShortComplex_epi_of_factor_kernel
          (stackFiniteLocallyFree_toEtaleMap (d k))
          (stackFiniteLocallyFree_toEtaleMap δ)
          (stackFiniteLocallyFree_toEtaleMap iB)
          (stackFiniteLocallyFree_toEtaleMap δnew)
          hcompZeroEt hzeroB hfac hexFactor hBSE
      have hsign : ∀ x : (rationalChowGroup Y.X m →ₗ[ℚ]
          rationalChowGroup Y.X (m - (j : ℤ))),
          (((k + 1 : ℕ) : ℤ).negOnePow • x) +
            ((((((k + 1) + 1 : ℕ) : ℤ)).negOnePow) • x) = 0 := by
        intro x
        have hcast : ((((k + 1) + 1 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) + 1 := by
          push_cast
          ring
        have hpow : (((((k + 1) + 1 : ℕ) : ℤ)).negOnePow) =
            - (((k + 1 : ℕ) : ℤ).negOnePow) := by
          rw [hcast, Int.negOnePow_succ]
        rw [hpow, Units.neg_smul, add_neg_cancel]
      have hSnew : Sfrom (k + 1) = (((k + 1 : ℕ) : ℤ).negOnePow) •
          (dmStackChernCharacter Y hY).1 B s hs j m := by
        have hsplit : Sfrom (k + 1) =
            (((k + 1 : ℕ) : ℤ).negOnePow) • chE (k + 1) + Sfrom (k + 2) := by
          dsimp only [Sfrom]
          have hIcc : Finset.Icc (k + 1) N = insert (k + 1) (Finset.Icc (k + 2) N) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp)]
        calc
          Sfrom (k + 1) =
              (((k + 1 : ℕ) : ℤ).negOnePow) • chE (k + 1) + Sfrom (k + 2) := hsplit
          _ = (((k + 1 : ℕ) : ℤ).negOnePow) •
                ((dmStackChernCharacter Y hY).1 B s hs j m +
                  (dmStackChernCharacter Y hY).1 Bnext snext hsnext j m) +
              ((((k + 1) + 1 : ℕ) : ℤ).negOnePow) •
                (dmStackChernCharacter Y hY).1 Bnext snext hsnext j m := by
            rw [show Sfrom (k + 2) = Sfrom ((k + 1) + 1) from rfl, hS, hadd]
          _ = (((k + 1 : ℕ) : ℤ).negOnePow) •
                (dmStackChernCharacter Y hY).1 B s hs j m := by
            rw [smul_add, add_assoc,
              hsign ((dmStackChernCharacter Y hY).1 Bnext snext hsnext j m), add_zero]
      refine ⟨B, s, hs, iB, hmonoB, hBSE.mono_f, δnew, hδnew_eq, hδnew_epi, hSnew⟩
    have hstate0 : PS 0 :=
      Nat.decreasingInduction (n := N - 1) (m := 0)
        (motive := fun i _ => PS i) (fun k hk hnext => step k hk hnext)
        hstateTop (Nat.zero_le _)
    dsimp only [PS] at hstate0
    obtain ⟨B1, s1, hs1, ι1, hι1mono, hι1monoEt, δ0, hδ0eq, hδ0epi, hS1⟩ := hstate0
    obtain ⟨B0, i0, hmono0, hB0rank, ⟨hzero0, hSE0⟩, hBlift0⟩ :=
      stackFiniteLocallyFree_exists_kernel_of_epi hY.1 δ0 hδ0epi
    let s0 : ℕ := r 0 - s1
    have hs0 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (B0.pullback x).rank t = s0 := by
      intro x t
      dsimp only [s0]
      rw [hB0rank x t, hr 0 x t, hs1 x t]
    have hd0eq : stackFiniteLocallyFree_toEtaleMap (d 0) =
        stackFiniteLocallyFree_toEtaleMap δ0 ≫
          stackFiniteLocallyFree_toEtaleMap ι1 := by
      rw [← stackFiniteLocallyFree_toEtaleMap_comp, hδ0eq]
    haveI : Mono (stackFiniteLocallyFree_toEtaleMap (d 0)) := hmono hNpos
    haveI : Mono (stackFiniteLocallyFree_toEtaleMap δ0 ≫
        stackFiniteLocallyFree_toEtaleMap ι1) := by
      rwa [← hd0eq]
    have hδ0mono : Mono (stackFiniteLocallyFree_toEtaleMap δ0) :=
      mono_of_mono (stackFiniteLocallyFree_toEtaleMap δ0)
        (stackFiniteLocallyFree_toEtaleMap ι1)
    haveI := hδ0mono
    have hB0zeroEt : IsZero (stackFiniteLocallyFree_toEtale B0) :=
      KernelFork.IsLimit.isZero_of_mono hSE0.fIsKernel
    have hB0chzero : (dmStackChernCharacter Y hY).1 B0 s0 hs0 j m = 0 :=
      grrChernCharacter_zero_of_toEtale_isZero hY B0 s0 hs0 hB0zeroEt j m
    have hadd0 : chE 0 =
        (dmStackChernCharacter Y hY).1 B0 s0 hs0 j m +
          (dmStackChernCharacter Y hY).1 B1 s1 hs1 j m := by
      exact ((chernOperations_whitney Y hY).2 B0 (E 0) B1 s0 (r 0) s1
        hs0 (hr 0) hs1 (stackFiniteLocallyFree_toEtaleMap i0)
        (stackFiniteLocallyFree_toEtaleMap δ0) hzero0 hSE0).2 j m
    have hsplit0 : Sfrom 0 = chE 0 + Sfrom 1 := by
      dsimp only [Sfrom]
      have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [chE]
    have hS1' : Sfrom 1 = - ((dmStackChernCharacter Y hY).1 B1 s1 hs1 j m) := by
      simpa [Int.negOnePow_one, Units.smul_def] using hS1
    change Sfrom 0 = 0
    rw [hsplit0, hS1', hadd0]
    have hcancel : ((dmStackChernCharacter Y hY).1 B0 s0 hs0 j m +
        (dmStackChernCharacter Y hY).1 B1 s1 hs1 j m) +
        -((dmStackChernCharacter Y hY).1 B1 s1 hs1 j m) =
        (dmStackChernCharacter Y hY).1 B0 s0 hs0 j m := by
      abel
    rw [hcancel]
    exact hB0chzero

end HodgeAtoms.Stack
