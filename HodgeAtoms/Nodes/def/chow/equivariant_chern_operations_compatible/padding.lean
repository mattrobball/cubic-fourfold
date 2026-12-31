module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.scheme_maps_module
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.clopen_line
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

private theorem rankLe_isClopen (F : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) (k : ℕ) :
    IsClopen {t : y.base | (F.pullback y).rank t ≤ k} :=
  ⟨⟨(F.pullback y).rank.isLocallyConstant {n | n ≤ k}ᶜ⟩,
    (F.pullback y).rank.isLocallyConstant {n | n ≤ k}⟩

private theorem rankLe_compat (F : StackFiniteLocallyFreeModule Z) (k : ℕ)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    f.base ≫ clopenLineClassify y.base {t | (F.pullback y).rank t ≤ k} (rankLe_isClopen F y k) =
      clopenLineClassify y'.base {t | (F.pullback y').rank t ≤ k} (rankLe_isClopen F y' k) :=
  clopenLineClassify_comp f.base _ _ _ _ (by
    ext t
    change (F.pullback y').rank t ≤ k ↔ (F.pullback y).rank (f.base t) ≤ k
    rw [stackFiniteLocallyFree_rank_hom F f t])

/-- The line which has rank one where the rank of `F` is at most `k` and vanishes elsewhere. -/
@[blueprint "stack_rank_line"]
def stackRankLine (F : StackFiniteLocallyFreeModule Z) (k : ℕ) : StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofSchemeMaps clopenLineUniversal
    (fun y => clopenLineClassify y.base {t | (F.pullback y).rank t ≤ k} (rankLe_isClopen F y k))
    (rankLe_compat F k)

/-- The ranks of the rank line. -/
@[blueprint "stack_rank_line_rank"]
theorem stackRankLine_rank (F : StackFiniteLocallyFreeModule Z) (k : ℕ)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackRankLine F k).pullback x).rank t = if (F.pullback x).rank t ≤ k then 1 else 0 := by
  have h := clopenLine_rank x.base {t | (F.pullback x).rank t ≤ k} (rankLe_isClopen F x k) t
  unfold stackRankLine
  rw [stackFiniteLocallyFree_ofSchemeMaps_rank (hc := rankLe_compat F k)]
  split
  · next hk => exact h.1 hk
  · next hk => exact h.2 hk

/-- Where every rank of `F` is at most `k`, the rank line is trivial. -/
@[blueprint "stack_rank_line_unit"]
theorem stackRankLine_iso_unit (F : StackFiniteLocallyFreeModule Z) (k : ℕ)
    (hk : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t ≤ k) :
    Nonempty ((stackRankLine F k).carrier ≅ (stackFiniteLocallyFree_unit Z).carrier) := by
  obtain ⟨S0, j, a, ha, hj, ⟨e⟩⟩ := clopenLine_univ_trivial.{u}
  unfold stackRankLine
  refine stackFiniteLocallyFree_ofSchemeMaps_iso_unit _ j e _ (rankLe_compat F k)
    (fun y => a y.base)
    (fun f => ha f.base) (fun y => ?_)
  refine (hj y.base).trans ?_
  refine (clopenLineClassify_comp (𝟙 y.base) _ _ _ (rankLe_isClopen F y k) ?_).symm.trans
    (Category.id_comp _) |>.symm
  rw [Set.eq_univ_of_forall (s := {t : y.base | (F.pullback y).rank t ≤ k}) (hk y)]
  rfl

/-- `F` padded by the rank lines of all levels below `n`. -/
@[blueprint "stack_padding"]
def stackPadding (F : StackFiniteLocallyFreeModule Z) : ℕ → StackFiniteLocallyFreeModule Z
  | 0 => F
  | n + 1 => stackFiniteLocallyFree_biprod (stackPadding F n) (stackRankLine F n)

/-- The padding of level zero is the module itself. -/
@[blueprint "stack_padding_zero"]
theorem stackPadding_zero (F : StackFiniteLocallyFreeModule Z) : stackPadding F 0 = F := (rfl)

/-- Padding raises every rank below `n` to `n`. -/
@[blueprint "stack_padding_rank"]
theorem stackPadding_rank (F : StackFiniteLocallyFreeModule Z) (n : ℕ)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackPadding F n).pullback x).rank t = max ((F.pullback x).rank t) n := by
  induction n with
  | zero => exact (Nat.max_zero _).symm
  | succ n ih =>
    change (((stackPadding F n).pullback x) ⊞ ((stackRankLine F n).pullback x)).rank t = _
    rw [FiniteLocallyFreeSheaf.rank_biprod_apply, ih, stackRankLine_rank]
    split <;> omega

/-- One step of the padding is a split extension by the rank line. -/
@[blueprint "stack_padding_succ"]
theorem stackPadding_succ_splitting (F : StackFiniteLocallyFreeModule Z) (n : ℕ) :
    ∃ (i : (stackRankLine F n).carrier ⟶ (stackPadding F (n + 1)).carrier)
      (q : (stackPadding F (n + 1)).carrier ⟶ (stackPadding F n).carrier)
      (r : (stackPadding F (n + 1)).carrier ⟶ (stackRankLine F n).carrier)
      (s : (stackPadding F n).carrier ⟶ (stackPadding F (n + 1)).carrier),
      i ≫ r = 𝟙 _ ∧ s ≫ q = 𝟙 _ ∧ i ≫ q = 0 ∧ r ≫ i + q ≫ s = 𝟙 _ := by
  obtain ⟨i, s, h1, h2, h3, h4⟩ :=
    stackFiniteLocallyFree_biprod_splitting (stackPadding F n) (stackRankLine F n)
  exact ⟨i, stackFiniteLocallyFree_biprod_fst _ _, stackFiniteLocallyFree_biprod_snd _ _, s,
    h1, h2, h3, h4⟩

/-- A module with split maps to and from two modules is isomorphic to the direct sum of any
modules isomorphic to these two. -/
private theorem stackBiprod_nonempty_iso {M N M' N' P : StackFiniteLocallyFreeModule Z}
    (a : M'.carrier ≅ M.carrier) (b : N'.carrier ≅ N.carrier)
    (i : N.carrier ⟶ P.carrier) (q : P.carrier ⟶ M.carrier)
    (r : P.carrier ⟶ N.carrier) (s : M.carrier ⟶ P.carrier)
    (h1 : i ≫ r = 𝟙 _) (h2 : s ≫ q = 𝟙 _) (h3 : i ≫ q = 0) (h3' : s ≫ r = 0)
    (h4 : r ≫ i + q ≫ s = 𝟙 _) :
    Nonempty ((stackFiniteLocallyFree_biprod M' N').carrier ≅ P.carrier) := by
  obtain ⟨ψ, hψ1, hψ2⟩ :=
    stackFiniteLocallyFree_biprod_exists_lift (M := M') (N := N') (q ≫ a.inv) (r ≫ b.inv)
  let φ : (stackFiniteLocallyFree_biprod M' N').carrier ⟶ P.carrier :=
    stackFiniteLocallyFree_biprod_fst M' N' ≫ a.hom ≫ s +
      stackFiniteLocallyFree_biprod_snd M' N' ≫ b.hom ≫ i
  have hq : φ ≫ q = stackFiniteLocallyFree_biprod_fst M' N' ≫ a.hom := by
    simp only [φ, Preadditive.add_comp, Category.assoc, h2, h3, Category.comp_id, comp_zero,
      add_zero]
  have hr : φ ≫ r = stackFiniteLocallyFree_biprod_snd M' N' ≫ b.hom := by
    simp only [φ, Preadditive.add_comp, Category.assoc, h1, h3', Category.comp_id, comp_zero,
      zero_add]
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · apply stackFiniteLocallyFree_biprod_hom_ext
    · rw [Category.assoc, hψ1, ← Category.assoc, hq, Category.assoc, a.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hψ2, ← Category.assoc, hr, Category.assoc, b.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · simp only [φ, Preadditive.comp_add, ← Category.assoc, hψ1, hψ2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [add_comm, h4]

/-- Isomorphic modules have the same rank at every point of every scheme over the stack. -/
@[blueprint "stack_rank_eq_of_carrier_iso"]
theorem stackFiniteLocallyFree_rank_eq_of_iso {F G : StackFiniteLocallyFreeModule Z}
    (e : F.carrier ≅ G.carrier) (y : Z.toSchPseudofunctor.CoGrothendieck) (t : y.base) :
    (F.pullback y).rank t = (G.pullback y).rank t := by
  have h1 : stackFiniteLocallyFree_pullbackHom e.hom y ≫
      stackFiniteLocallyFree_pullbackHom e.inv y = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackHom_comp, e.hom_inv_id,
      stackFiniteLocallyFree_pullbackHom_id]
  have h2 : stackFiniteLocallyFree_pullbackHom e.inv y ≫
      stackFiniteLocallyFree_pullbackHom e.hom y = 𝟙 _ := by
    rw [← stackFiniteLocallyFree_pullbackHom_comp, e.inv_hom_id,
      stackFiniteLocallyFree_pullbackHom_id]
  exact congrArg (fun r => r t) (FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((ObjectProperty.ι _).mapIso (⟨_, _, h1, h2⟩ : F.pullback y ≅ G.pullback y)))

private theorem clopenLineClassify_congr {T : Scheme.{u}} {U V : Set T} (h : U = V)
    (hU : IsClopen U) (hV : IsClopen V) :
    clopenLineClassify T U hU = clopenLineClassify T V hV := by
  subst h
  rfl

private theorem ofSchemeMaps_congr {B : Scheme.{u}} (L : FiniteLocallyFreeSheaf B)
    {c c' : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B} (h : c = c')
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (hc' : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c' y = c' y') :
    stackFiniteLocallyFree_ofSchemeMaps L c hc = stackFiniteLocallyFree_ofSchemeMaps L c' hc' := by
  subst h
  rfl

/-- The rank line depends only on the ranks. -/
private theorem stackRankLine_congr {F G : StackFiniteLocallyFreeModule Z}
    (h : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (F.pullback y).rank t = (G.pullback y).rank t) (k : ℕ) :
    stackRankLine F k = stackRankLine G k := by
  unfold stackRankLine
  refine ofSchemeMaps_congr _ (funext fun y => clopenLineClassify_congr ?_ _ _) _ _
  exact Set.ext fun t => by
    change (F.pullback y).rank t ≤ k ↔ (G.pullback y).rank t ≤ k
    rw [h y t]

/-- Isomorphic modules have isomorphic paddings. -/
@[blueprint "stack_padding_iso"]
theorem stackPadding_nonempty_iso {F G : StackFiniteLocallyFreeModule Z}
    (e : F.carrier ≅ G.carrier) (n : ℕ) :
    Nonempty ((stackPadding F n).carrier ≅ (stackPadding G n).carrier) := by
  induction n with
  | zero => exact ⟨e⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨i, s, h1, h2, h3, h4⟩ :=
      stackFiniteLocallyFree_biprod_splitting (stackPadding G n) (stackRankLine G n)
    have h3' : s ≫ stackFiniteLocallyFree_biprod_snd (stackPadding G n) (stackRankLine G n)
        = 0 := by
      have h := congrArg (fun φ => s ≫ φ ≫ stackFiniteLocallyFree_biprod_snd _ _) h4
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, h1, Category.comp_id,
        Category.id_comp] at h
      rw [← Category.assoc s (stackFiniteLocallyFree_biprod_fst _ _), h2, Category.id_comp] at h
      exact add_eq_right.mp h
    exact stackBiprod_nonempty_iso
      (P := stackFiniteLocallyFree_biprod (stackPadding G n) (stackRankLine G n)) a
      (eqToIso (congrArg (fun M : StackFiniteLocallyFreeModule Z => M.carrier)
        (stackRankLine_congr (stackFiniteLocallyFree_rank_eq_of_iso e) n)))
      i _ _ s h1 h2 h3 h3' h4

section Pullback

variable {W : StackInGroupoids.{u}} (p : StackInGroupoids.Hom W Z)

private theorem stackPullbackMap_comp {L M N : StackFiniteLocallyFreeModule Z}
    (φ : L.carrier ⟶ M.carrier) (ψ : M.carrier ⟶ N.carrier) :
    stackFiniteLocallyFree_pullbackMap p (φ ≫ ψ) =
      stackFiniteLocallyFree_pullbackMap p φ ≫ stackFiniteLocallyFree_pullbackMap p ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro w
  simp only [stackFiniteLocallyFree_pullbackMap_val, SheafOfModules.comp_val]
  rfl

private theorem stackPullbackMap_id (M : StackFiniteLocallyFreeModule Z) :
    stackFiniteLocallyFree_pullbackMap p (𝟙 M.carrier) = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro w
  simp only [stackFiniteLocallyFree_pullbackMap_val]
  rfl

private theorem stackPullbackMap_zero (M N : StackFiniteLocallyFreeModule Z) :
    stackFiniteLocallyFree_pullbackMap p (0 : M.carrier ⟶ N.carrier) = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro w
  simp only [stackFiniteLocallyFree_pullbackMap_val]
  rfl

private theorem stackPullbackMap_add {M N : StackFiniteLocallyFreeModule Z}
    (φ ψ : M.carrier ⟶ N.carrier) :
    stackFiniteLocallyFree_pullbackMap p (φ + ψ) =
      stackFiniteLocallyFree_pullbackMap p φ + stackFiniteLocallyFree_pullbackMap p ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro w
  change _ = (stackFiniteLocallyFree_pullbackMap p φ).val.app w +
    (stackFiniteLocallyFree_pullbackMap p ψ).val.app w
  simp only [stackFiniteLocallyFree_pullbackMap_val]
  rfl

/-- The rank line of a pulled-back module is the pulled-back rank line. -/
@[blueprint "stack_rank_line_pullback"]
theorem stackRankLine_pullback (F : StackFiniteLocallyFreeModule Z) (n : ℕ) :
    Nonempty ((stackRankLine (stackFiniteLocallyFree_pullback p F) n).carrier ≅
      (stackFiniteLocallyFree_pullback p (stackRankLine F n)).carrier) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_ofSchemeMaps_pullback p clopenLineUniversal
    (fun y => clopenLineClassify y.base {t | (F.pullback y).rank t ≤ n} (rankLe_isClopen F y n))
    (rankLe_compat F n)
    (fun w => clopenLineClassify w.base
      {t | ((stackFiniteLocallyFree_pullback p F).pullback w).rank t ≤ n}
      (rankLe_isClopen _ w n))
    (rankLe_compat (stackFiniteLocallyFree_pullback p F) n)
    (fun w => rfl)
  exact ⟨e.symm⟩

/-- Padding commutes with pullback. -/
@[blueprint "stack_padding_pullback"]
theorem stackPadding_pullback (F : StackFiniteLocallyFreeModule Z) (n : ℕ) :
    Nonempty ((stackPadding (stackFiniteLocallyFree_pullback p F) n).carrier ≅
      (stackFiniteLocallyFree_pullback p (stackPadding F n)).carrier) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := stackRankLine_pullback p F n
    obtain ⟨i, s, h1, h2, h3, h4⟩ :=
      stackFiniteLocallyFree_biprod_splitting (stackPadding F n) (stackRankLine F n)
    have h3' : s ≫ stackFiniteLocallyFree_biprod_snd (stackPadding F n) (stackRankLine F n)
        = 0 := by
      have h := congrArg (fun φ => s ≫ φ ≫ stackFiniteLocallyFree_biprod_snd _ _) h4
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, h1, Category.comp_id,
        Category.id_comp] at h
      rw [← Category.assoc s (stackFiniteLocallyFree_biprod_fst _ _), h2, Category.id_comp] at h
      exact add_eq_right.mp h
    exact stackBiprod_nonempty_iso
      (P := stackFiniteLocallyFree_pullback p
        (stackFiniteLocallyFree_biprod (stackPadding F n) (stackRankLine F n)))
      a b (stackFiniteLocallyFree_pullbackMap p i)
      (stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_biprod_fst _ _))
      (stackFiniteLocallyFree_pullbackMap p (stackFiniteLocallyFree_biprod_snd _ _))
      (stackFiniteLocallyFree_pullbackMap p s)
      ((stackPullbackMap_comp p _ _).symm.trans
        ((congrArg _ h1).trans (stackPullbackMap_id p _)))
      ((stackPullbackMap_comp p _ _).symm.trans
        ((congrArg _ h2).trans (stackPullbackMap_id p _)))
      ((stackPullbackMap_comp p _ _).symm.trans
        ((congrArg _ h3).trans (stackPullbackMap_zero p _ _)))
      ((stackPullbackMap_comp p _ _).symm.trans
        ((congrArg _ h3').trans (stackPullbackMap_zero p _ _)))
      ((congrArg₂ (· + ·) (stackPullbackMap_comp p _ _).symm (stackPullbackMap_comp p _ _).symm).trans
        ((stackPullbackMap_add p _ _).symm.trans
          ((congrArg _ h4).trans (stackPullbackMap_id p _))))

end Pullback

open Classical in
/-- A chosen bound for the ranks of `F`, when the ranks are bounded. -/
@[blueprint "stack_rank_bound"]
def stackRankBound (F : StackFiniteLocallyFreeModule Z) : ℕ :=
  if h : ∃ R : ℕ, ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t ≤ R then Nat.find h else 0

/-- The chosen bound bounds the ranks. -/
@[blueprint "stack_rank_bound_spec"]
theorem le_stackRankBound (F : StackFiniteLocallyFreeModule Z)
    (h : ∃ R : ℕ, ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t ≤ R)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    (F.pullback x).rank t ≤ stackRankBound F := by
  classical
  unfold stackRankBound
  rw [dite_eq_left h]
  exact Nat.find_spec h x t

end HodgeAtoms.Stack
