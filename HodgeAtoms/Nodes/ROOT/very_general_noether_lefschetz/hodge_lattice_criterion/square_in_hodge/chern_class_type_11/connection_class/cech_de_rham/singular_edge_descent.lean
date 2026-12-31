module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.integral_descent
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.edge_descent

public section

open CategoryTheory Limits TopologicalSpace Opposite
open scoped Topology

namespace HodgeAtoms

/-- Step 1 of assessment 558 for `cech_de_rham_total`, specialized to small
singular edges: from an open cover `U` and a Čech 2-cycle `z` for the constant
integer sheaf, there are overlap vertex values `B` and edge values `A` on
small singular 1-simplices (continuous maps from the standard 1-simplex whose
whole image lies in some `U i`) with `∂B = -z` at stalks, `∂A = dB` on edges
inside two cover sets, and independence of the local index on triangles. -/
@[blueprint "cech_de_rham_singular_edge_descent"]
theorem cechDeRham_singularEdgeDescent {Y : Type} [TopologicalSpace Y] {κ : Type}
    (U : κ → Opens Y) (hU : IsOpenCover U)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2) :
    ∃ B : κ → κ → Y → ℤ,
    ∃ A : κ → C(Convexity.StdSimplex ℝ (Fin 2), Y) → ℤ,
      (∀ s : Fin 3 → κ, ∀ (x : Y), ∀ hx : x ∈ ∏ᶜ (U ∘ s),
        B (s 1) (s 2) x - B (s 0) (s 2) x + B (s 0) (s 1) x =
          -((TopCat.Sheaf.constantSheafStalkIso (X := TopCat.of Y) (AddCommGrpCat.of ℤ) x).inv
            (TopCat.Presheaf.germ
              (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj
              (∏ᶜ (U ∘ s)) x hx
              (Limits.Pi.π
                (fun a : Fin 3 → κ ↦
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj.obj
                    (op (∏ᶜ (U ∘ a)))) s
                (((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z))))) ∧
      (∀ j k (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
        (∃ i, Set.range σ ⊆ (U i : Set Y)) →
        (∀ v, σ v ∈ U j) → (∀ v, σ v ∈ U k) →
        A k σ - A j σ =
          B j k (σ (Convexity.StdSimplex.single (1 : Fin 2))) -
            B j k (σ (Convexity.StdSimplex.single (0 : Fin 2)))) ∧
      (∀ j k (σ₁ σ₂ σ₃ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
        (∃ i, Set.range σ₁ ⊆ (U i : Set Y)) →
        (∃ i, Set.range σ₂ ⊆ (U i : Set Y)) →
        (∃ i, Set.range σ₃ ⊆ (U i : Set Y)) →
        σ₂ (Convexity.StdSimplex.single (0 : Fin 2)) =
          σ₁ (Convexity.StdSimplex.single (1 : Fin 2)) →
        σ₃ (Convexity.StdSimplex.single (0 : Fin 2)) =
          σ₁ (Convexity.StdSimplex.single (0 : Fin 2)) →
        σ₃ (Convexity.StdSimplex.single (1 : Fin 2)) =
          σ₂ (Convexity.StdSimplex.single (1 : Fin 2)) →
        (∀ v, σ₁ v ∈ U j) → (∀ v, σ₁ v ∈ U k) →
        (∀ v, σ₂ v ∈ U j) → (∀ v, σ₂ v ∈ U k) →
        (∀ v, σ₃ v ∈ U j) → (∀ v, σ₃ v ∈ U k) →
        A k σ₁ + A k σ₂ - A k σ₃ = A j σ₁ + A j σ₂ - A j σ₃) := by
  let X : TopCat := TopCat.of Y
  let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
  obtain ⟨hloc, halt⟩ := HodgeAtoms.cechDeRham_integralDescent U z
  have hmem : ∀ {ι : Type} [Finite ι] (s : ι → κ) (y : Y),
      (y ∈ ∏ᶜ (U ∘ s)) ↔ ∀ i, y ∈ U (s i) := by
    intro ι _ s y
    constructor
    · intro h i
      exact leOfHom (Limits.Pi.π (fun j => U (s j)) i) h
    · intro hy
      have hyW : y ∈ ⨅ i, U (s i) := by
        rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
        exact Set.mem_iInter.mpr fun i => hy i
      have hle : (⨅ i, U (s i)) ≤ ∏ᶜ (U ∘ s) :=
        leOfHom (Limits.Pi.lift (fun i => homOfLE (iInf_le (fun j => U (s j)) i)))
      exact hle hyW
  set sVal : ∀ (s : Fin 3 → κ) (x : Y), x ∈ ∏ᶜ (U ∘ s) → ℤ := fun s x hx =>
    (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) x).inv
      (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) x hx
        (Limits.Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
          (((cechComplexFunctor U).obj F.obj).iCycles 2 z))) with hsVal
  classical
  set zval : κ → κ → κ → Y → ℤ := fun a b c x =>
    if hx : x ∈ ∏ᶜ (U ∘ ![a, b, c]) then sVal ![a, b, c] x hx else 0 with hzval
  have hzval_eq : ∀ (a b c : κ) (x : Y) (hx : x ∈ ∏ᶜ (U ∘ ![a, b, c])),
      zval a b c x = sVal ![a, b, c] x hx := by
    intro a b c x hx
    rw [hzval]
    dsimp only
    split
    next h => rfl
    next h => exact (h hx).elim
  have htriple : ∀ (a b c : κ) (x : Y),
      (x ∈ ∏ᶜ (U ∘ ![a, b, c])) ↔ x ∈ U a ∧ x ∈ U b ∧ x ∈ U c := by
    intro a b c x
    rw [hmem]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨ha, hb, hc⟩ i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
  have hquad : ∀ (a b c d : κ) (x : Y), x ∈ U a → x ∈ U b → x ∈ U c → x ∈ U d →
      zval b c d x - zval a c d x + zval a b d x - zval a b c x = 0 := by
    intro a b c d x ha hb hc hd
    have hx4 : x ∈ ∏ᶜ (U ∘ ![a, b, c, d]) := by
      rw [hmem]
      intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have hsum := halt ![a, b, c, d] x hx4
    rw [Fin.sum_univ_four] at hsum
    have hf0 : (![a, b, c, d] ∘ (0 : Fin 4).succAbove) = ![b, c, d] := by
      funext i
      fin_cases i <;> rfl
    have hf1 : (![a, b, c, d] ∘ (1 : Fin 4).succAbove) = ![a, c, d] := by
      funext i
      fin_cases i <;> rfl
    have hf2 : (![a, b, c, d] ∘ (2 : Fin 4).succAbove) = ![a, b, d] := by
      funext i
      fin_cases i <;> rfl
    have hf3 : (![a, b, c, d] ∘ (3 : Fin 4).succAbove) = ![a, b, c] := by
      funext i
      fin_cases i <;> rfl
    set sval' : (Fin 3 → κ) → Y → ℤ := fun s x =>
      if hx : x ∈ ∏ᶜ (U ∘ s) then sVal s x hx else 0 with hsval'
    have hsval'_eq : ∀ (s : Fin 3 → κ) (x : Y) (hx : x ∈ ∏ᶜ (U ∘ s)),
        sval' s x = sVal s x hx := by
      intro s x hx
      rw [hsval']
      dsimp only
      split
      next h => rfl
      next h => exact (h hx).elim
    have hzface : ∀ (a b c : κ) (x : Y), zval a b c x = sval' ![a, b, c] x := by
      intro a b c x
      rw [hzval, hsval']
    have hsum2 : (-1 : ℤ) ^ (0 : ℕ) • sval' (![a, b, c, d] ∘ (0 : Fin 4).succAbove) x +
        (-1 : ℤ) ^ (1 : ℕ) • sval' (![a, b, c, d] ∘ (1 : Fin 4).succAbove) x +
        (-1 : ℤ) ^ (2 : ℕ) • sval' (![a, b, c, d] ∘ (2 : Fin 4).succAbove) x +
        (-1 : ℤ) ^ (3 : ℕ) • sval' (![a, b, c, d] ∘ (3 : Fin 4).succAbove) x = 0 := by
      rw [hsval'_eq (![a, b, c, d] ∘ (0 : Fin 4).succAbove) _
          (leOfHom (Limits.Pi.lift (fun i => Limits.Pi.π
            (fun j => U (![a, b, c, d] j)) ((0 : Fin 4).succAbove i))) hx4),
        hsval'_eq (![a, b, c, d] ∘ (1 : Fin 4).succAbove) _
          (leOfHom (Limits.Pi.lift (fun i => Limits.Pi.π
            (fun j => U (![a, b, c, d] j)) ((1 : Fin 4).succAbove i))) hx4),
        hsval'_eq (![a, b, c, d] ∘ (2 : Fin 4).succAbove) _
          (leOfHom (Limits.Pi.lift (fun i => Limits.Pi.π
            (fun j => U (![a, b, c, d] j)) ((2 : Fin 4).succAbove i))) hx4),
        hsval'_eq (![a, b, c, d] ∘ (3 : Fin 4).succAbove) _
          (leOfHom (Limits.Pi.lift (fun i => Limits.Pi.π
            (fun j => U (![a, b, c, d] j)) ((3 : Fin 4).succAbove i))) hx4)]
      exact hsum
    rw [hf0, hf1, hf2, hf3] at hsum2
    rw [← hzface b c d x, ← hzface a c d x, ← hzface a b d x, ← hzface a b c x] at hsum2
    have e0 : (-1 : ℤ) ^ (0 : ℕ) = 1 := rfl
    have e1 : (-1 : ℤ) ^ (1 : ℕ) = -1 := rfl
    have e2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
    have e3 : (-1 : ℤ) ^ (3 : ℕ) = -1 := by norm_num
    rw [e0, e1, e2, e3] at hsum2
    simp only [one_zsmul, neg_one_zsmul] at hsum2
    omega
  have hcover : ∀ x : Y, ∃ i, x ∈ U i := by
    intro x
    have hU' : iSup U = ⊤ := hU
    have hx : x ∈ iSup U := by simp [hU']
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  choose ptIdx hpt using hcover
  set E : Type := {σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 1)) //
      σ ∈ (X.smallSingularSubcomplex (fun i => (U i : Set Y))).obj
        (Opposite.op (SimplexCategory.mk 1))} with hEdef
  set σmap : E → C(Convexity.StdSimplex ℝ (Fin 2), Y) := fun e =>
    X.toSSetObjEquiv _ e.1 with hσmap
  set src : E → Y := fun e => σmap e (Convexity.StdSimplex.single (0 : Fin 2)) with hsrc
  set dst : E → Y := fun e => σmap e (Convexity.StdSimplex.single (1 : Fin 2)) with hdst
  set inside : E → κ → Prop := fun e i => Set.range (σmap e) ⊆ (U i : Set Y) with hinside_def
  have hinside : ∀ (e : E) (i : κ), inside e i → src e ∈ U i ∧ dst e ∈ U i := by
    intro e i hi
    constructor
    · exact hi (Set.mem_range_self _)
    · exact hi (Set.mem_range_self _)
  have hedge_ex : ∀ e : E, ∃ i, inside e i := fun e =>
    (TopCat.mem_smallSingularSubcomplex_iff X (fun i => (U i : Set Y)) e.1).mp e.2
  choose edgeIdx hedge using hedge_ex
  have hconst : ∀ (a b c : κ) (e : E), inside e a → inside e b → inside e c →
      zval a b c (src e) = zval a b c (dst e) := by
    intro a b c e ha hb hc
    have hmem_e : ∀ v, σmap e v ∈ ∏ᶜ (U ∘ ![a, b, c]) := by
      intro v
      rw [htriple]
      exact ⟨ha ⟨v, rfl⟩, hb ⟨v, rfl⟩, hc ⟨v, rfl⟩⟩
    have hloc_g : IsLocallyConstant (fun v => zval a b c (σmap e v)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro v
      obtain ⟨V, hVle, hvV, hVconst⟩ := hloc ![a, b, c] (σmap e v) (hmem_e v)
      have hnbhd : ∀ᶠ w in 𝓝 v, σmap e w ∈ V :=
        Filter.Tendsto.eventually (σmap e).continuous.continuousAt (V.isOpen.mem_nhds hvV)
      filter_upwards [hnbhd] with w hw
      show zval a b c (σmap e w) = zval a b c (σmap e v)
      have hwtriple : σmap e w ∈ ∏ᶜ (U ∘ ![a, b, c]) := hVle hw
      rw [hzval_eq a b c _ hwtriple, hzval_eq a b c _ (hmem_e v)]
      exact hVconst _ hw
    have h01 := hloc_g.apply_eq_of_preconnectedSpace
      (Convexity.StdSimplex.single (0 : Fin 2)) (Convexity.StdSimplex.single (1 : Fin 2))
    exact h01
  obtain ⟨B, A', hB, hA, htri⟩ := HodgeAtoms.cechDeRham_edgeDescent
    (fun i => (U i : Set Y)) src dst inside hinside ptIdx hpt edgeIdx hedge zval hquad hconst
  set A : κ → C(Convexity.StdSimplex ℝ (Fin 2), Y) → ℤ := fun j σ =>
    if h : ∃ i, Set.range σ ⊆ (U i : Set Y) then
      A' j ⟨(X.toSSetObjEquiv _).symm σ, by
        rw [TopCat.mem_smallSingularSubcomplex_iff]
        obtain ⟨i, hi⟩ := h
        exact ⟨i, by rwa [Equiv.apply_symm_apply]⟩⟩
    else 0 with hAdef
  have hAeq : ∀ (j : κ) (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y))
      (hσ : ∃ i, Set.range σ ⊆ (U i : Set Y)) (e : E),
      X.toSSetObjEquiv _ e.1 = σ → A j σ = A' j e := by
    intro j σ hσ e he
    have hval : e.1 = (X.toSSetObjEquiv _).symm σ := by
      rw [← he, Equiv.symm_apply_apply]
    have h1 : A j σ = A' j ⟨(X.toSSetObjEquiv _).symm σ, by
        rw [TopCat.mem_smallSingularSubcomplex_iff]
        obtain ⟨i, hi⟩ := hσ
        exact ⟨i, by rwa [Equiv.apply_symm_apply]⟩⟩ := by
      rw [hAdef]
      dsimp only
      split
      next h => rfl
      next h => exact (h hσ).elim
    rw [h1]
    congr 1
    exact Subtype.ext hval.symm
  have hmk : ∀ (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      (∃ i, Set.range σ ⊆ (U i : Set Y)) →
      ∃ e : E, X.toSSetObjEquiv _ e.1 = σ := by
    intro σ hσ
    refine ⟨⟨(X.toSSetObjEquiv _).symm σ, ?_⟩, Equiv.apply_symm_apply _ _⟩
    rw [TopCat.mem_smallSingularSubcomplex_iff]
    obtain ⟨i, hi⟩ := hσ
    exact ⟨i, by rwa [Equiv.apply_symm_apply]⟩
  have hinside_of : ∀ (e : E) (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)) (i : κ),
      X.toSSetObjEquiv _ e.1 = σ → (∀ v, σ v ∈ U i) → inside e i := by
    intro e σ i he hi
    show Set.range (σmap e) ⊆ (U i : Set Y)
    simp only [hσmap, he]
    rintro y ⟨v, rfl⟩
    exact hi v
  have hsrc_of : ∀ (e : E) (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      X.toSSetObjEquiv _ e.1 = σ →
      src e = σ (Convexity.StdSimplex.single (0 : Fin 2)) := by
    intro e σ he
    simp only [hsrc, hσmap, he]
  have hdst_of : ∀ (e : E) (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      X.toSSetObjEquiv _ e.1 = σ →
      dst e = σ (Convexity.StdSimplex.single (1 : Fin 2)) := by
    intro e σ he
    simp only [hdst, hσmap, he]
  have hP1 : ∀ s : Fin 3 → κ, ∀ (x : Y), ∀ hx : x ∈ ∏ᶜ (U ∘ s),
      B (s 1) (s 2) x - B (s 0) (s 2) x + B (s 0) (s 1) x = -sVal s x hx := by
    intro s x hx
    have hx012 : x ∈ U (s 0) ∧ x ∈ U (s 1) ∧ x ∈ U (s 2) := by
      have h := (hmem s x).mp hx
      exact ⟨h 0, h 1, h 2⟩
    have hmem' : x ∈ ∏ᶜ (U ∘ ![s 0, s 1, s 2]) := by
      rw [hmem]
      intro i
      fin_cases i
      · exact hx012.1
      · exact hx012.2.1
      · exact hx012.2.2
    have hvec : ![s 0, s 1, s 2] = s := by
      funext i
      fin_cases i <;> rfl
    have hzz : zval (s 0) (s 1) (s 2) x = sVal s x hx := by
      rw [hzval_eq _ _ _ x hmem']
      simp only [hvec]
    have hBeq := hB (s 0) (s 1) (s 2) x hx012.1 hx012.2.1 hx012.2.2
    rw [hzz] at hBeq
    exact hBeq
  have hP2 : ∀ j k (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      (∃ i, Set.range σ ⊆ (U i : Set Y)) →
      (∀ v, σ v ∈ U j) → (∀ v, σ v ∈ U k) →
      A k σ - A j σ =
        B j k (σ (Convexity.StdSimplex.single (1 : Fin 2))) -
          B j k (σ (Convexity.StdSimplex.single (0 : Fin 2))) := by
    intro j k σ hσ hj hk
    obtain ⟨e, he⟩ := hmk σ hσ
    rw [hAeq k σ hσ e he, hAeq j σ hσ e he]
    have hAe := hA j k e (hinside_of e σ j he hj) (hinside_of e σ k he hk)
    rw [hsrc_of e σ he, hdst_of e σ he] at hAe
    exact hAe
  have hP3 : ∀ j k (σ₁ σ₂ σ₃ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
      (∃ i, Set.range σ₁ ⊆ (U i : Set Y)) →
      (∃ i, Set.range σ₂ ⊆ (U i : Set Y)) →
      (∃ i, Set.range σ₃ ⊆ (U i : Set Y)) →
      σ₂ (Convexity.StdSimplex.single (0 : Fin 2)) =
        σ₁ (Convexity.StdSimplex.single (1 : Fin 2)) →
      σ₃ (Convexity.StdSimplex.single (0 : Fin 2)) =
        σ₁ (Convexity.StdSimplex.single (0 : Fin 2)) →
      σ₃ (Convexity.StdSimplex.single (1 : Fin 2)) =
        σ₂ (Convexity.StdSimplex.single (1 : Fin 2)) →
      (∀ v, σ₁ v ∈ U j) → (∀ v, σ₁ v ∈ U k) →
      (∀ v, σ₂ v ∈ U j) → (∀ v, σ₂ v ∈ U k) →
      (∀ v, σ₃ v ∈ U j) → (∀ v, σ₃ v ∈ U k) →
      A k σ₁ + A k σ₂ - A k σ₃ = A j σ₁ + A j σ₂ - A j σ₃ := by
    intro j k σ₁ σ₂ σ₃ h₁ h₂ h₃ hm12 hm13 hm23 hj1 hk1 hj2 hk2 hj3 hk3
    obtain ⟨e₁, he₁⟩ := hmk σ₁ h₁
    obtain ⟨e₂, he₂⟩ := hmk σ₂ h₂
    obtain ⟨e₃, he₃⟩ := hmk σ₃ h₃
    rw [hAeq k σ₁ h₁ e₁ he₁, hAeq j σ₁ h₁ e₁ he₁,
      hAeq k σ₂ h₂ e₂ he₂, hAeq j σ₂ h₂ e₂ he₂,
      hAeq k σ₃ h₃ e₃ he₃, hAeq j σ₃ h₃ e₃ he₃]
    have hmatching12 : src e₂ = dst e₁ := by
      rw [hsrc_of e₂ σ₂ he₂, hdst_of e₁ σ₁ he₁]
      exact hm12
    have hmatching13 : src e₃ = src e₁ := by
      rw [hsrc_of e₃ σ₃ he₃, hsrc_of e₁ σ₁ he₁]
      exact hm13
    have hmatching23 : dst e₃ = dst e₂ := by
      rw [hdst_of e₃ σ₃ he₃, hdst_of e₂ σ₂ he₂]
      exact hm23
    exact htri j k e₁ e₂ e₃ hmatching12 hmatching13 hmatching23
      (hinside_of e₁ σ₁ j he₁ hj1) (hinside_of e₁ σ₁ k he₁ hk1)
      (hinside_of e₂ σ₂ j he₂ hj2) (hinside_of e₂ σ₂ k he₂ hk2)
      (hinside_of e₃ σ₃ j he₃ hj3) (hinside_of e₃ σ₃ k he₃ hk3)
  exact ⟨B, A, hP1, hP2, hP3⟩

end HodgeAtoms
