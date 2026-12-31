module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.dimension_point
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An integral separated finite-type Deligne–Mumford stack over a field whose whole integral
closed substack has finite dimension `n` has an integral closed substack of dimension `k`
for every `k ≤ n`. -/
@[blueprint "birational_alg_space.codimension_one_open.descent_exists_codim_one"]
theorem birational_algSpace_codimension_one_open_descentExistsCodimOne
    {K : Type u} [Field K]
    (n k : ℕ) (hk : k ≤ n)
    {Y : StackOver (Spec (.of K))}
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (hDim : YW.dimension = (n : WithBot ℕ∞)) :
    ∃ E : IntegralClosedSubstack Y,
      E.dimension = WithBot.some (k : ℕ∞) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points YW.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology YW.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y :=
    ⟨YW.isDeligneMumford, YW.isSeparated, YW.isFiniteType⟩
  have hsurj : Function.Surjective YW.W.pointsMap := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    have hmem : YW.W.objects.prop ⟨op a.S⟩ a.x := by rw [hYW]; trivial
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, rfl⟩
  have hhomeo : IsHomeomorph YW.W.pointsMap :=
    (YW.W.pointsMap_embedding.toHomeomorphOfSurjective hsurj).isHomeomorph
  have hKdimY : topologicalKrullDim (dmFiniteTypeProperStacks.points Y.X) = (n : WithBot ℕ∞) := by
    rw [← hhomeo.topologicalKrullDim_eq, integralClosedSubstack_points_dimension Y YW, hDim]
  let : Preorder (dmFiniteTypeProperStacks.points Y.X) := specializationPreorder _
  have : QuasiSober (dmFiniteTypeProperStacks.points Y.X) := stackPoints_quasiSober Y hY
  have hneY : Nonempty (dmFiniteTypeProperStacks.points Y.X) := by
    obtain ⟨w⟩ := YW.irreducible.toNonempty
    exact ⟨YW.W.pointsMap w⟩
  have hkrull : Order.krullDim (dmFiniteTypeProperStacks.points Y.X) = (n : WithBot ℕ∞) := by
    rw [Order.krullDim_eq_iSup_height, ← TauCeti.topologicalKrullDim_eq_iSup_height]
    exact hKdimY
  have hex_series : ∃ p : LTSeries (dmFiniteTypeProperStacks.points Y.X), p.length = n := by
    by_cases hn : n = 0
    · subst hn
      exact ⟨RelSeries.singleton _ (Classical.choice hneY), rfl⟩
    · have hlt : (((n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) < (n : WithBot ℕ∞) := by
        exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos
      rw [← hkrull, Order.krullDim] at hlt
      obtain ⟨p, hp⟩ := lt_iSup_iff.mp hlt
      have hge : n ≤ p.length := by
        have hp' : n - 1 < p.length := by exact_mod_cast hp
        omega
      have hle : p.length ≤ n := by
        have h1 : (p.length : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
          rw [← hkrull]
          exact le_iSup (fun q : LTSeries (dmFiniteTypeProperStacks.points Y.X) =>
            (q.length : WithBot ℕ∞)) p
        exact_mod_cast h1
      exact ⟨p, le_antisymm hle hge⟩
  obtain ⟨p, hplen⟩ := hex_series
  let x : dmFiniteTypeProperStacks.points Y.X := p ⟨k, by omega⟩
  have hht_ge : (k : ℕ∞) ≤ Order.height x := by
    let p₁ : LTSeries (dmFiniteTypeProperStacks.points Y.X) :=
      { length := k
        toFun := fun i => p ⟨i.1, by omega⟩
        step := fun i => by
          have hstep := p.step ⟨i.1, by omega⟩
          exact hstep }
    have hlast : p₁.last = x := by
      simp [p₁, RelSeries.last, x]
    have hle : (p₁.length : ℕ∞) ≤ Order.height p₁.last :=
      Order.length_le_height (p := p₁) le_rfl
    simpa [p₁, hlast] using hle
  have hht_le : Order.height x ≤ (k : ℕ∞) := by
    rw [Order.height]
    refine iSup_le fun q => iSup_le fun hqlast => ?_
    let r : LTSeries (dmFiniteTypeProperStacks.points Y.X) :=
      { length := q.length + (n - k)
        toFun := fun i =>
          if h : i.1 ≤ q.length then q ⟨i.1, by omega⟩
          else p ⟨k + (i.1 - q.length), by omega⟩
        step := fun i => by
          change (if h : (i.castSucc : ℕ) ≤ q.length then q ⟨i.castSucc, by omega⟩
              else p ⟨k + ((i.castSucc : ℕ) - q.length), by omega⟩) <
            (if h : (i.succ : ℕ) ≤ q.length then q ⟨i.succ, by omega⟩
              else p ⟨k + ((i.succ : ℕ) - q.length), by omega⟩)
          split_ifs with h1 h2 h3
          · exact q.step ⟨i.1, by simp only [Fin.val_succ] at h2; omega⟩
          · have h1eq : i.1 = q.length := by
              simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
            have hql : q ⟨i.castSucc, by omega⟩ ≤ x := by
              have : (⟨i.castSucc, by omega⟩ : Fin (q.length + 1)) = Fin.last q.length :=
                Fin.ext (by simp [h1eq])
              rw [this]; exact hqlast
            have hidx : (⟨k + ((i.succ : ℕ) - q.length), by omega⟩ : Fin (p.length + 1)) =
                (⟨k, by omega⟩ : Fin p.length).succ :=
              Fin.ext (by simp [Fin.val_succ, h1eq])
            rw [hidx]
            exact lt_of_le_of_lt hql (p.step ⟨k, by omega⟩)
          · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h3; omega
          · have hidx1 : (⟨k + ((i.castSucc : ℕ) - q.length), by omega⟩ : Fin (p.length + 1)) =
                (⟨k + (i.1 - q.length), by omega⟩ : Fin p.length).castSucc :=
              Fin.ext (by simp [Fin.val_castSucc])
            have hidx2 : (⟨k + ((i.succ : ℕ) - q.length), by omega⟩ : Fin (p.length + 1)) =
                (⟨k + (i.1 - q.length), by omega⟩ : Fin p.length).succ :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ] at h1 ⊢; omega)
            rw [hidx1, hidx2]
            exact p.step ⟨k + (i.1 - q.length), by omega⟩ }
    have hrle : (r.length : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      rw [← hkrull]
      exact le_iSup (fun s : LTSeries (dmFiniteTypeProperStacks.points Y.X) =>
        (s.length : WithBot ℕ∞)) r
    have hnat : q.length + (n - k) ≤ n := by exact_mod_cast hrle
    have hqle : q.length ≤ k := by omega
    exact_mod_cast hqle
  have hht_eq : Order.height x = (k : ℕ∞) := le_antisymm hht_le hht_ge
  let T : Set (dmFiniteTypeProperStacks.points Y.X) := closure ({x} : Set _)
  obtain ⟨E, hE_iff⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY T
    isClosed_closure isIrreducible_singleton.closure
  have hE_range : Set.range E.W.pointsMap = T := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      refine Quot.inductionOn w fun a => ?_
      exact (hE_iff ⟨a.S, a.isSpecOfField, a.x.1⟩).mp a.x.2
    · intro hq
      refine Quot.inductionOn q (fun a ha => ?_) hq
      have hmem : E.W.objects.prop ⟨op a.S⟩ a.x := (hE_iff a).mpr ha
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, rfl⟩
  have hgen : IsGenericPoint x (Set.range E.W.pointsMap) := by
    rw [hE_range]
    exact isGenericPoint_closure
  refine ⟨E, ?_⟩
  rw [strictTransform_dimension_eq_height Y hY E x hgen, hht_eq]

end HodgeAtoms.Stack
