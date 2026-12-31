module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.weight_zero_monomial_subalgebra_fg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.symmetric_weight_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj TensorProduct DirectSum

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- Over an affine open on which the sections of a quasi-coherent sheaf form a finite module,
the sections of each of its symmetric powers form a finite module. -/
@[blueprint "symmetric_power_sections_finite"]
theorem finite_sections_symmetricPower {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (W : X.affineOpens) (hE : Module.Finite Γ(X, W.1) Γ(E, W.1)) (n : ℕ) :
    Module.Finite Γ(X, W.1)
      ((Scheme.Modules.sectionsFunctor W.1).obj
        ((SheafOfModules.symmetricPower X.sheaf n).obj E)) := by
  set N := PresheafOfModulesOfCommRing.obj (R := X.presheaf) E.val (op W.1) with hN
  haveI : Module.Finite Γ(X, W.1) N := hE
  have h1 : (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.1) N n).FG := by
    refine Submodule.FG.pow ?_ n
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  haveI : Module.Finite Γ(X, W.1) (N.symmetricPower n) := Module.Finite.iff_fg.mpr h1
  exact Module.Finite.equiv
    (Scheme.Modules.symmetricPowerSectionsIso E W.2 n).toLinearEquiv

/-- Every section of a linearized quasi-coherent sheaf over an affine open is the sum of its
images under finitely many weight projections. -/
private theorem exists_sum_weight_projection {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite)
    (s0 : Γ(E, W.toOpens)) :
    ∃ t : Finset ℤ, s0 = ∑ b ∈ t, Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
      (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens s0) := by
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, hκ4⟩ := Wd.on_affines
  letI : X.Over (S[R]) := ⟨p⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U ↦
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  letI : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ)))
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
    ρ ⟨W.toOpens, W.property⟩
  obtain ⟨t, -, ht⟩ := comodule_eq_sum_weightProj_rankOne (R := R)
    ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
      ⟨W.toOpens, W.property⟩)
    (s0 : (fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
      ⟨W.toOpens, W.property⟩)
  refine ⟨t, ht.trans ?_⟩
  apply Finset.sum_congr rfl
  intro b _
  exact (hκ4 b ⟨W.toOpens, W.property⟩
    (s0 : (fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
      ⟨W.toOpens, W.property⟩)).symm

/-- Over an affine open on which the sections of a linearized quasi-coherent sheaf are a
finite module, the sections of the symmetric algebra of degree `d` and weight `d * r`, over
all `d`, generate a finitely generated algebra. -/
@[blueprint "symmetric_coordinate_weight_subalgebra_fg"]
theorem fg_adjoin_symmetricCoordinateWeight {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite)
    (hfin : Module.Finite Γ(X, W.toOpens) Γ(E, W.toOpens)) (r : ℤ) :
    (Algebra.adjoin Γ(X, W.toOpens)
      {z : ⨁ n, Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens) |
        ∃ d : ℕ, ∃ s ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.toOpens d
            (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r)),
          z = DirectSum.of (fun n =>
            Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens))
              d s}).FG := by
  classical
  haveI := hfin
  -- finitely many weight vectors generate the sections
  set G : Set Γ(E, W.toOpens) := {v | ∃ a : ℤ, ∃ s : Γ((Wd.summand a).toSheafOfModules,
    W.toOpens), Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s = v} with hGdef
  have hGtop : Submodule.span Γ(X, W.toOpens) G = ⊤ := by
    refine eq_top_iff.mpr (fun m _ => ?_)
    obtain ⟨t, ht⟩ := exists_sum_weight_projection p E L haq Wd W m
    rw [ht]
    exact Submodule.sum_mem _ (fun a _ => Submodule.subset_span ⟨a, _, rfl⟩)
  have hGfg : (Submodule.span Γ(X, W.toOpens) G).FG := by
    rw [hGtop]
    exact Module.Finite.fg_top
  obtain ⟨F, hFG, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset G).mp hGfg
  have hFtop : Submodule.span Γ(X, W.toOpens)
      (Set.range (fun v : F => (v : Γ(E, W.toOpens)))) = ⊤ := by
    have h1 : Set.range (fun v : F => (v : Γ(E, W.toOpens))) = (F : Set Γ(E, W.toOpens)) :=
      Subtype.range_coe
    rw [h1, ← hF, hGtop]
  have hmem : ∀ v : F, (v : Γ(E, W.toOpens)) ∈ G := fun v => hFG v.2
  choose wt g hg using hmem
  -- the weight projections
  have happ : ∀ {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (y : Γ(M, W.toOpens)),
      Scheme.Modules.Hom.app (φ ≫ ψ) W.toOpens y =
        Scheme.Modules.Hom.app ψ W.toOpens (Scheme.Modules.Hom.app φ W.toOpens y) := by
    intro M N K φ ψ y
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  let P : ℤ → (Γ(E, W.toOpens) →ₗ[Γ(X, W.toOpens)] Γ(E, W.toOpens)) := fun a =>
    { toFun := fun m => Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens
        (Scheme.Modules.Hom.app (Wd.projection a) W.toOpens m)
      map_add' := fun m n => by simp only [map_add]
      map_smul' := fun c m =>
        (congrArg (Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens)
          (Scheme.Modules.Hom.app_smul (Wd.projection a) c m)).trans
          (Scheme.Modules.Hom.app_smul (Wd.summand a).ι c _) }
  have hP : ∀ (a b : ℤ) (s : Γ((Wd.summand a).toSheafOfModules, W.toOpens)),
      P b (Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s) =
        if a = b then Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s else 0 := by
    intro a b s
    show Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
      (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens
        (Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s)) = _
    split_ifs with hab
    · subst hab
      have h : Scheme.Modules.Hom.app (Wd.projection a) W.toOpens
          (Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s) = s :=
        (happ _ _ s).symm.trans (congrArg (fun f => Scheme.Modules.Hom.app f W.toOpens s)
          (Wd.inclusion_projection a))
      rw [h]
    · have h : Scheme.Modules.Hom.app (Wd.projection b) W.toOpens
          (Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s) = 0 :=
        (happ _ _ s).symm.trans (congrArg (fun f => Scheme.Modules.Hom.app f W.toOpens s)
          (Wd.orthogonal a b hab))
      rw [h, map_zero]
  have hPv : ∀ (a : ℤ) (v : F), P a (v : Γ(E, W.toOpens)) =
      if wt v = a then (v : Γ(E, W.toOpens)) else 0 := by
    intro a v
    rw [← hg v]
    exact hP (wt v) a (g v)
  let gen : F → SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) := fun v =>
    SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) v
  let w' : F → ℤ := fun v => wt v - r
  -- weight vectors are linear forms of the same weight in the generators
  have hq : ∀ (a : ℤ) (s : Γ((Wd.summand a).toSheafOfModules, W.toOpens)),
      ∃ q : MvPolynomial F Γ(X, W.toOpens),
        MvPolynomial.IsWeightedHomogeneous w' q (a - r) ∧
          MvPolynomial.aeval gen q = SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
            (Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s) := by
    intro a s
    set m := Scheme.Modules.Hom.app (Wd.summand a).ι W.toOpens s with hm
    have hm' : m ∈ Submodule.span Γ(X, W.toOpens)
        (Set.range (fun v : F => (v : Γ(E, W.toOpens)))) := by
      rw [hFtop]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X, W.toOpens)).mp hm'
    have hPm : P a m = m := by
      rw [hm]
      exact (hP a a s).trans (if_pos rfl)
    have hsum : ∑ v ∈ Finset.univ.filter (fun v : F => wt v = a),
        c v • (v : Γ(E, W.toOpens)) = m := by
      refine Eq.trans ?_ hPm
      rw [← hc, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [_root_.map_smul, hPv]
      split_ifs
      · rfl
      · rw [smul_zero]
    refine ⟨∑ v ∈ Finset.univ.filter (fun v : F => wt v = a),
      MvPolynomial.C (c v) * MvPolynomial.X v, ?_, ?_⟩
    · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun v hv => ?_)
      have hva : wt v = a := (Finset.mem_filter.mp hv).2
      have h := (MvPolynomial.isWeightedHomogeneous_C w' (c v)).mul
        (MvPolynomial.isWeightedHomogeneous_X Γ(X, W.toOpens) w' v)
      rw [zero_add] at h
      have hw : w' v = a - r := by simp only [w', hva]
      rwa [hw] at h
    · rw [← hsum, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, _root_.map_smul, Algebra.smul_def]
  have hlist : ∀ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      ∃ q : MvPolynomial F Γ(X, W.toOpens),
        MvPolynomial.IsWeightedHomogeneous w' q
            ((l.map Sigma.fst).sum - (l.length : ℤ) * r) ∧
          MvPolynomial.aeval gen q = (l.map fun a ↦
            SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
              (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)).prod := by
    intro l
    induction l with
    | nil =>
      refine ⟨1, ?_, by simp⟩
      simpa using MvPolynomial.isWeightedHomogeneous_one Γ(X, W.toOpens) w'
    | cons a l ih =>
      obtain ⟨q1, h1, e1⟩ := hq a.1 a.2
      obtain ⟨q2, h2, e2⟩ := ih
      refine ⟨q1 * q2, ?_, ?_⟩
      · have h := h1.mul h2
        have hw : (a.1 - r) + ((l.map Sigma.fst).sum - (l.length : ℤ) * r) =
            (((a :: l).map Sigma.fst).sum - ((a :: l).length : ℤ) * r) := by
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          push_cast
          ring
        rwa [hw] at h
      · rw [map_mul, e1, e2, List.map_cons, List.prod_cons]
  have hwsum : ∀ e : F →₀ ℕ, Finsupp.weight w' e = ∑ v, (e v : ℤ) * w' v := by
    intro e
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · exact Finset.sum_congr rfl (fun v _ => nsmul_eq_mul _ _)
    · exact fun v => zero_nsmul _
  set mono : Set (MvPolynomial F Γ(X, W.toOpens)) :=
    {y | ∃ e : F →₀ ℕ, (∑ v, (e v : ℤ) * w' v = 0) ∧ y = MvPolynomial.monomial e 1}
    with hmono
  have hzero : ∀ q : MvPolynomial F Γ(X, W.toOpens),
      MvPolynomial.IsWeightedHomogeneous w' q 0 →
        q ∈ Algebra.adjoin Γ(X, W.toOpens) mono := by
    intro q hq0
    rw [q.as_sum]
    refine Subalgebra.sum_mem _ (fun e he => ?_)
    have h1 : MvPolynomial.monomial e (q.coeff e) =
        q.coeff e • MvPolynomial.monomial e (1 : Γ(X, W.toOpens)) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h1]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin
      (show MvPolynomial.monomial e (1 : Γ(X, W.toOpens)) ∈ mono from ⟨e, ?_, rfl⟩)) _
    rw [← hwsum]
    exact hq0 (MvPolynomial.mem_support_iff.mp he)
  set φ := gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property with hφ
  let ψ : MvPolynomial F Γ(X, W.toOpens) →ₐ[Γ(X, W.toOpens)]
      (⨁ n, Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens)) :=
    φ.toAlgHom.comp (MvPolynomial.aeval gen)
  have hWle : ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens ≤
      ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) ⁻¹ᵁ W.toOpens := by
    rw [haq]
  set Q : (⨁ n, Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens)) →
      ℕ → ℤ → Prop := fun z d b =>
    ∃ s ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.toOpens d
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b),
      z = DirectSum.of (fun n =>
        Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens)) d s
    with hQ
  have Qone : Q 1 0 0 :=
    ⟨_, symmetricCoordinateWeight_one_mem_rankOne p ⟨E, inferInstance⟩ L W.toOpens hWle, rfl⟩
  have Qmul : ∀ z z' d d' b b', Q z d b → Q z' d' b' → Q (z * z') (d + d') (b + b') := by
    rintro z z' d d' b b' ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨_, symmetricCoordinateWeight_mul_mem_rankOne p ⟨E, inferInstance⟩ L W.toOpens
      W.property hs ht, DirectSum.of_mul_of _ _⟩
  have Qgen : ∀ v : F, Q (ψ (MvPolynomial.X v)) 1 (wt v) := by
    intro v
    refine ⟨_, summand_mem_symmetricCoordinateWeight_one p E L haq Wd W (wt v) (g v), ?_⟩
    have h1 := Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one ⟨E, inferInstance⟩
      ⟨W.toOpens, W.property⟩ (Scheme.Modules.Hom.app (Wd.summand (wt v)).ι W.toOpens (g v))
    have h2 := (AlgEquiv.symm_apply_eq _).mp h1
    refine Eq.trans ?_ h2.symm
    have h3 : ψ (MvPolynomial.X v) =
        φ (SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) v) :=
      congrArg φ (MvPolynomial.aeval_X gen v)
    rw [h3, ← hg v]
    rfl
  have Qpow : ∀ z d b (n : ℕ), Q z d b → Q (z ^ n) (n * d) ((n : ℤ) * b) := by
    intro z d b n h
    induction n with
    | zero => simpa using Qone
    | succ n ih =>
      have h' := Qmul _ _ _ _ _ _ ih h
      rw [pow_succ]
      have e1 : n * d + d = (n + 1) * d := by ring
      have e2 : (n : ℤ) * b + b = ((n + 1 : ℕ) : ℤ) * b := by
        push_cast
        ring
      rwa [e1, e2] at h'
  have Qprod : ∀ (e : F → ℕ) (t : Finset F),
      Q (∏ v ∈ t, ψ (MvPolynomial.X v) ^ e v) (∑ v ∈ t, e v)
        (∑ v ∈ t, (e v : ℤ) * wt v) := by
    intro e t
    induction t using Finset.induction with
    | empty => simpa using Qone
    | insert v t hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, Finset.sum_insert hv]
      have h := Qpow _ _ _ (e v) (Qgen v)
      rw [mul_one] at h
      exact Qmul _ _ _ _ _ _ h ih
  have heq : Algebra.adjoin Γ(X, W.toOpens)
      {z : ⨁ n, Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens) |
        ∃ d : ℕ, ∃ s ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.toOpens d
            (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r)),
          z = DirectSum.of (fun n =>
            Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.toOpens))
              d s} = (Algebra.adjoin Γ(X, W.toOpens) mono).map ψ := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro z ⟨d, s, hs, rfl⟩
      have hT := symmetricCoordinateWeight_mem_weightMonomialSpan p E L haq Wd W d
        ((d : ℤ) * r) s hs
      rw [weightMonomialSpan_eq_span] at hT
      have hle : Submodule.span Γ(X, W.toOpens)
          {x | ∃ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
            l.length = d ∧ (l.map Sigma.fst).sum = (d : ℤ) * r ∧
            (l.map fun a ↦ SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
              (Scheme.Modules.Hom.app (Wd.summand a.1).ι W.toOpens a.2)).prod = x} ≤
          Subalgebra.toSubmodule
            ((Algebra.adjoin Γ(X, W.toOpens) mono).map (MvPolynomial.aeval gen)) := by
        refine Submodule.span_le.mpr ?_
        rintro x ⟨l, hl1, hl2, rfl⟩
        obtain ⟨q, hqh, hqe⟩ := hlist l
        rw [hl1, hl2, sub_self] at hqh
        exact ⟨q, hzero q hqh, hqe⟩
      obtain ⟨q, hq1, hq2⟩ := hle hT
      refine ⟨q, hq1, ?_⟩
      exact (congrArg φ hq2).trans (AlgEquiv.apply_symm_apply _ _)
    · rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro z ⟨y, ⟨e, he, rfl⟩, rfl⟩
      refine Algebra.subset_adjoin ?_
      have h1 : ψ (MvPolynomial.monomial e 1) = ∏ v, ψ (MvPolynomial.X v) ^ e v := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        simp only [map_pow]
      have h2 : ∑ v, (e v : ℤ) * wt v = ((∑ v, e v : ℕ) : ℤ) * r := by
        have h3 : ∑ v, (e v : ℤ) * wt v - ∑ v, (e v : ℤ) * r = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Eq.trans (Finset.sum_congr rfl (fun v _ => ?_)) he
          exact (mul_sub _ _ _).symm
        rw [Nat.cast_sum, Finset.sum_mul]
        exact sub_eq_zero.mp h3
      have h4 := Qprod (fun v => e v) Finset.univ
      rw [h2, ← h1] at h4
      exact ⟨_, h4⟩
  rw [heq]
  obtain ⟨Fs, -, hFs⟩ := weightZeroMonomialSubalgebra_fg (R := Γ(X, W.toOpens)) w'
  rw [hmono, ← hFs]
  exact (Subalgebra.fg_adjoin_finset Fs).map ψ

end HodgeAtoms
