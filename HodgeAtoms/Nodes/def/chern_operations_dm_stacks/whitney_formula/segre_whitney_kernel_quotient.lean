module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2_map
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_e_filtration
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem segreWhitney_kernel_quotient_core
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' n : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r' + (n + 1))
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = n + 1)
    (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
    (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
    (w : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g w).ShortExact) :
    let E''_et := stackFiniteLocallyFree_toEtale E''
    let hE''_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''
    let P := stackProjectiveBundleStack Y hY.1 E''_et hE''_et
    let π := stackProjectiveBundleProj Y hY.1 E''_et hE''_et
    let taut := stackTautologicalLineSubbundle Y hY.1 E'' hE''
    ∀ (Q : StackFiniteLocallyFreeModule P.X)
      (qQ : (stackFiniteLocallyFree_pullback π.left E'').carrier ⟶ Q.carrier)
      (hQ : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (Q.pullback x).rank t = n)
      (_hcompT : stackFiniteLocallyFree_toEtaleMap taut.inclusion ≫
          stackFiniteLocallyFree_toEtaleMap qQ = 0)
      (_hseqT : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap taut.inclusion)
        (stackFiniteLocallyFree_toEtaleMap qQ) _hcompT).ShortExact),
      ∃ (KQ : StackFiniteLocallyFreeModule P.X)
        (hK : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (KQ.pullback x).rank t = r' + 1)
        (iK : (stackFiniteLocallyFree_pullback π.left E').carrier ⟶ KQ.carrier)
        (qK : KQ.carrier ⟶ taut.line.carrier)
        (iE : KQ.carrier ⟶ (stackFiniteLocallyFree_pullback π.left E).carrier)
        (qE : (stackFiniteLocallyFree_pullback π.left E).carrier ⟶ Q.carrier),
        (∃ hcomp : stackFiniteLocallyFree_toEtaleMap iK ≫
            stackFiniteLocallyFree_toEtaleMap qK = 0,
          (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iK)
            (stackFiniteLocallyFree_toEtaleMap qK) hcomp).ShortExact) ∧
        (∃ hcomp : stackFiniteLocallyFree_toEtaleMap iE ≫
            stackFiniteLocallyFree_toEtaleMap qE = 0,
          (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iE)
            (stackFiniteLocallyFree_toEtaleMap qE) hcomp).ShortExact) := by
  intro E''_et hE''_et P π taut Q qQ hQ hcompT hseqT
  obtain ⟨hPA, -, -, -, -, -, -, -, -, -⟩ :=
    projectiveBundleGeometryA Y hY (Nat.succ_pos n) E'' hE''
  let δ : E.carrier ⟶ E''.carrier := etaleMap_carrierMap Y hY.1 E E'' hE hE'' g
  have hδ_eq : stackFiniteLocallyFree_toEtaleMap δ = g :=
    etaleMap_carrierMap_toEtaleMap Y hY.1 E E'' hE hE'' g
  have hδet : CategoryTheory.Epi (stackFiniteLocallyFree_toEtaleMap δ) := by
    rw [hδ_eq]
    exact hseq.epi_g
  obtain ⟨Kδ, KQ, Kε, iδ, iK0, qK0, iE, iε, hKδ_rk, hKQ_rk, hKε_rk,
      ⟨hδ0, hδse⟩, ⟨hε0, hεse⟩, ⟨hstep0, hstepse⟩, ⟨hM0, hMse⟩⟩ :=
    kernel_pullback_twoStep_shortExact hPA.1 hY.1 π.left δ qQ hδet hseqT.epi_g
  have hKδ_rank : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Kδ.pullback x).rank t = r' := fun x t => by
    rw [hKδ_rk x t, hE x t, hE'' x t]; omega
  have hKQ_rank : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (KQ.pullback x).rank t = r' + 1 := fun x t => by
    rw [hKQ_rk x t]
    convert (show (r' + (n + 1)) - n = r' + 1 by omega) using 2
    · exact hE ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t
    · exact hQ x t
  have hKε_rank : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Kε.pullback x).rank t = 1 := fun x t => by
    rw [hKε_rk x t]
    convert (show (n + 1) - n = 1 by omega) using 2
    · exact hE'' ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t
    · exact hQ x t
  -- Identify `E'` with `Kδ` via their kernels of `g = toEtaleMap δ`.
  have hδ0' : stackFiniteLocallyFree_toEtaleMap iδ ≫ g = 0 := by rw [← hδ_eq]; exact hδ0
  have hδse' : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iδ) g hδ0').ShortExact := by
    let eSC : ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iδ)
          (stackFiniteLocallyFree_toEtaleMap δ) hδ0 ≅
        ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iδ) g hδ0' :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [hδ_eq])
    exact ShortComplex.shortExact_of_iso eSC hδse
  let eY : stackFiniteLocallyFree_toEtale E' ≅ stackFiniteLocallyFree_toEtale Kδ :=
    IsLimit.conePointUniqueUpToIso hseq.fIsKernel hδse'.fIsKernel
  let ΦY : E'.carrier ≅ Kδ.carrier := etaleIso_carrierIso Y hY.1 E' Kδ hE' hKδ_rank eY
  let ΦYp : (stackFiniteLocallyFree_pullback π.left E').carrier ≅
      (stackFiniteLocallyFree_pullback π.left Kδ).carrier :=
    { hom := stackFiniteLocallyFree_pullbackMap π.left ΦY.hom
      inv := stackFiniteLocallyFree_pullbackMap π.left ΦY.inv
      hom_inv_id := by
        apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro y
        have h1 := congrArg (fun k => k.app y) (stackFiniteLocallyFree_pullbackMap_val π.left ΦY.hom)
        have h2 := congrArg (fun k => k.app y) (stackFiniteLocallyFree_pullbackMap_val π.left ΦY.inv)
        change (stackFiniteLocallyFree_pullbackMap π.left ΦY.hom).val.app y ≫
            (stackFiniteLocallyFree_pullbackMap π.left ΦY.inv).val.app y = 𝟙 _
        rw [h1, h2]
        exact congrArg (fun k => k.val.app (op ((Pseudofunctor.CoGrothendieck.map π.left).obj y.unop)))
          ΦY.hom_inv_id
      inv_hom_id := by
        apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro y
        have h1 := congrArg (fun k => k.app y) (stackFiniteLocallyFree_pullbackMap_val π.left ΦY.inv)
        have h2 := congrArg (fun k => k.app y) (stackFiniteLocallyFree_pullbackMap_val π.left ΦY.hom)
        change (stackFiniteLocallyFree_pullbackMap π.left ΦY.inv).val.app y ≫
            (stackFiniteLocallyFree_pullbackMap π.left ΦY.hom).val.app y = 𝟙 _
        rw [h1, h2]
        exact congrArg (fun k => k.val.app (op ((Pseudofunctor.CoGrothendieck.map π.left).obj y.unop)))
          ΦY.inv_hom_id }
  -- Identify `Kε` with `taut.line` via their kernels of `toEtaleMap qQ`.
  let eP : stackFiniteLocallyFree_toEtale Kε ≅ stackFiniteLocallyFree_toEtale taut.line :=
    IsLimit.conePointUniqueUpToIso hεse.fIsKernel hseqT.fIsKernel
  let ΦP : Kε.carrier ≅ taut.line.carrier :=
    etaleIso_carrierIso P hPA.1 Kε taut.line hKε_rank taut.line_rank_eq eP
  let iK : (stackFiniteLocallyFree_pullback π.left E').carrier ⟶ KQ.carrier := ΦYp.hom ≫ iK0
  let qK : KQ.carrier ⟶ taut.line.carrier := qK0 ≫ ΦP.hom
  let qE : (stackFiniteLocallyFree_pullback π.left E).carrier ⟶ Q.carrier :=
    stackFiniteLocallyFree_pullbackMap π.left δ ≫ qQ
  have hK0 : stackFiniteLocallyFree_toEtaleMap iK ≫ stackFiniteLocallyFree_toEtaleMap qK = 0 := by
    show stackFiniteLocallyFree_toEtaleMap (ΦYp.hom ≫ iK0) ≫
        stackFiniteLocallyFree_toEtaleMap (qK0 ≫ ΦP.hom) = 0
    have hc1 : stackFiniteLocallyFree_toEtaleMap (ΦYp.hom ≫ iK0) =
        stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫ stackFiniteLocallyFree_toEtaleMap iK0 :=
      stackFiniteLocallyFree_toEtaleMap_comp _ _
    have hc2 : stackFiniteLocallyFree_toEtaleMap (qK0 ≫ ΦP.hom) =
        stackFiniteLocallyFree_toEtaleMap qK0 ≫ stackFiniteLocallyFree_toEtaleMap ΦP.hom :=
      stackFiniteLocallyFree_toEtaleMap_comp _ _
    have hc2' : (stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫
          stackFiniteLocallyFree_toEtaleMap iK0) ≫
          stackFiniteLocallyFree_toEtaleMap (qK0 ≫ ΦP.hom) =
        (stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫ stackFiniteLocallyFree_toEtaleMap iK0) ≫
          (stackFiniteLocallyFree_toEtaleMap qK0 ≫ stackFiniteLocallyFree_toEtaleMap ΦP.hom) :=
      congrArg _ hc2
    rw [hc1, hc2']
    calc (stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫ stackFiniteLocallyFree_toEtaleMap iK0) ≫
          (stackFiniteLocallyFree_toEtaleMap qK0 ≫ stackFiniteLocallyFree_toEtaleMap ΦP.hom)
        = stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫
            ((stackFiniteLocallyFree_toEtaleMap iK0 ≫ stackFiniteLocallyFree_toEtaleMap qK0) ≫
              stackFiniteLocallyFree_toEtaleMap ΦP.hom) := by
          simp only [Category.assoc]
      _ = stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫
            (0 ≫ stackFiniteLocallyFree_toEtaleMap ΦP.hom) :=
          congrArg (stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫ ·)
            (congrArg (· ≫ stackFiniteLocallyFree_toEtaleMap ΦP.hom) hstep0)
      _ = 0 := by rw [zero_comp, comp_zero]
  have hcΦYp1 : stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫
        stackFiniteLocallyFree_toEtaleMap ΦYp.inv =
      stackFiniteLocallyFree_toEtaleMap (ΦYp.hom ≫ ΦYp.inv) :=
    (stackFiniteLocallyFree_toEtaleMap_comp _ _).symm
  have hcΦYp2 : stackFiniteLocallyFree_toEtaleMap ΦYp.inv ≫
        stackFiniteLocallyFree_toEtaleMap ΦYp.hom =
      stackFiniteLocallyFree_toEtaleMap (ΦYp.inv ≫ ΦYp.hom) :=
    (stackFiniteLocallyFree_toEtaleMap_comp _ _).symm
  have : IsIso (stackFiniteLocallyFree_toEtaleMap ΦYp.hom) :=
    ⟨stackFiniteLocallyFree_toEtaleMap ΦYp.inv,
      by rw [hcΦYp1, ΦYp.hom_inv_id, stackFiniteLocallyFree_toEtaleMap_id],
      by rw [hcΦYp2, ΦYp.inv_hom_id, stackFiniteLocallyFree_toEtaleMap_id]⟩
  have hcΦP1 : stackFiniteLocallyFree_toEtaleMap ΦP.hom ≫
        stackFiniteLocallyFree_toEtaleMap ΦP.inv =
      stackFiniteLocallyFree_toEtaleMap (ΦP.hom ≫ ΦP.inv) :=
    (stackFiniteLocallyFree_toEtaleMap_comp _ _).symm
  have hcΦP2 : stackFiniteLocallyFree_toEtaleMap ΦP.inv ≫
        stackFiniteLocallyFree_toEtaleMap ΦP.hom =
      stackFiniteLocallyFree_toEtaleMap (ΦP.inv ≫ ΦP.hom) :=
    (stackFiniteLocallyFree_toEtaleMap_comp _ _).symm
  have : IsIso (stackFiniteLocallyFree_toEtaleMap ΦP.hom) :=
    ⟨stackFiniteLocallyFree_toEtaleMap ΦP.inv,
      by rw [hcΦP1, ΦP.hom_inv_id, stackFiniteLocallyFree_toEtaleMap_id],
      by rw [hcΦP2, ΦP.inv_hom_id, stackFiniteLocallyFree_toEtaleMap_id]⟩
  have hKse : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iK)
      (stackFiniteLocallyFree_toEtaleMap qK) hK0).ShortExact := by
    let eSC : ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iK0)
          (stackFiniteLocallyFree_toEtaleMap qK0) hstep0 ≅
        ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iK)
          (stackFiniteLocallyFree_toEtaleMap qK) hK0 :=
      ShortComplex.isoMk (asIso (stackFiniteLocallyFree_toEtaleMap ΦYp.hom)).symm
        (Iso.refl _) (asIso (stackFiniteLocallyFree_toEtaleMap ΦP.hom))
        (by
          have hc : stackFiniteLocallyFree_toEtaleMap (ΦYp.hom ≫ iK0) =
              stackFiniteLocallyFree_toEtaleMap ΦYp.hom ≫ stackFiniteLocallyFree_toEtaleMap iK0 :=
            stackFiniteLocallyFree_toEtaleMap_comp _ _
          show inv (stackFiniteLocallyFree_toEtaleMap ΦYp.hom) ≫
              stackFiniteLocallyFree_toEtaleMap (ΦYp.hom ≫ iK0) =
            stackFiniteLocallyFree_toEtaleMap iK0
          rw [hc, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
          rfl)
        (by simp [qK, stackFiniteLocallyFree_toEtaleMap_comp])
    exact ShortComplex.shortExact_of_iso eSC hstepse
  exact ⟨KQ, hKQ_rank, iK, qK, iE, qE, ⟨hK0, hKse⟩, ⟨hM0, hMse⟩⟩

/-- On `P(E'')` for a short exact sequence `0 → E' → E → E'' → 0` with `rank E'' = n + 1`,
constructs the tautological quotient `Q` (rank `n`) of `π^*E''` and the kernel `KQ` (rank `r' + 1`)
of `π^*E → π^*E'' → Q`, fitting into short exact sequences `0 → π^*E' → KQ → ℓ → 0` and
`0 → KQ → π^*E → Q → 0` on the small étale site. -/
theorem segreWhitney_kernel_quotient_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' n : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r' + (n + 1))
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = n + 1)
    (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
    (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
    (w : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g w).ShortExact) :
    let E''_et := stackFiniteLocallyFree_toEtale E''
    let hE''_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''
    let P := stackProjectiveBundleStack Y hY.1 E''_et hE''_et
    let π := stackProjectiveBundleProj Y hY.1 E''_et hE''_et
    let taut := stackTautologicalLineSubbundle Y hY.1 E'' hE''
    ∃ (KQ : StackFiniteLocallyFreeModule P.X) (Q : StackFiniteLocallyFreeModule P.X)
      (hK : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (KQ.pullback x).rank t = r' + 1)
      (hQ : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (Q.pullback x).rank t = n)
      (iK : (stackFiniteLocallyFree_pullback π.left E').carrier ⟶ KQ.carrier)
      (qK : KQ.carrier ⟶ taut.line.carrier)
      (iE : KQ.carrier ⟶ (stackFiniteLocallyFree_pullback π.left E).carrier)
      (qE : (stackFiniteLocallyFree_pullback π.left E).carrier ⟶ Q.carrier)
      (qQ : (stackFiniteLocallyFree_pullback π.left E'').carrier ⟶ Q.carrier),
      (∃ hcomp : stackFiniteLocallyFree_toEtaleMap iK ≫
          stackFiniteLocallyFree_toEtaleMap qK = 0,
        (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iK)
          (stackFiniteLocallyFree_toEtaleMap qK) hcomp).ShortExact) ∧
      (∃ hcomp : stackFiniteLocallyFree_toEtaleMap iE ≫
          stackFiniteLocallyFree_toEtaleMap qE = 0,
        (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iE)
          (stackFiniteLocallyFree_toEtaleMap qE) hcomp).ShortExact) ∧
      (∃ hcomp : stackFiniteLocallyFree_toEtaleMap taut.inclusion ≫
          stackFiniteLocallyFree_toEtaleMap qQ = 0,
        (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap taut.inclusion)
          (stackFiniteLocallyFree_toEtaleMap qQ) hcomp).ShortExact) := by
  intro E''_et hE''_et P π taut
  obtain ⟨hPA, -, -, -, -, -, Q, qQ, hQ0, hcompT, hseqT⟩ :=
    projectiveBundleGeometryA Y hY (Nat.succ_pos n) E'' hE''
  have hQ : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Q.pullback x).rank t = n := fun x t => by simpa using hQ0 x t
  obtain ⟨KQ, hKQ_rank, iK, qK, iE, qE, ⟨hK0, hKse⟩, ⟨hM0, hMse⟩⟩ :=
    segreWhitney_kernel_quotient_core Y hY E' E E'' r' n hE' hE hE'' f g w hseq
      Q qQ hQ hcompT hseqT
  exact ⟨KQ, Q, hKQ_rank, hQ, iK, qK, iE, qE, qQ, ⟨hK0, hKse⟩, ⟨hM0, hMse⟩, ⟨hcompT, hseqT⟩⟩

end HodgeAtoms.Stack
