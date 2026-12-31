module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1

public import Mathlib.LinearAlgebra.Dimension.Finrank

import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular
open scoped BigOperators DirectSum

namespace HodgeAtoms

private lemma finite_of_finite_dual {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ (Module.Dual ℚ V)] : Module.Finite ℚ V := by
  have : Module.Finite ℚ (Module.Dual ℚ (Module.Dual ℚ V)) := inferInstance
  refine Module.Finite.of_injective (Module.Dual.eval ℚ V) ?_
  intro x y hxy
  let b := Module.Basis.ofVectorSpace ℚ V
  apply b.repr.injective
  ext i
  exact LinearMap.congr_fun hxy (b.coord i)

/-- A finite open trivializing cover and a basis of restricted powers on each fiber
give the degreewise Leray–Hirsch isomorphism. -/
@[blueprint "local_trivialization_power_basis"]
theorem local_trivialization_power_basis
    {TZ TD : TopCat.{0}} (πTop : TD ⟶ TZ) (p : Cohomology ℚ TD 2)
    (r : ℕ) (hr : 2 ≤ r) (F : TopCat.{0}) (m : ℕ) (U : Fin m → Set TZ)
    (hConnected : ConnectedSpace F)
    (hFinite : ∀ d, Module.Finite ℚ (Cohomology ℚ F d))
    (hDim : ∀ d, Module.finrank ℚ (Cohomology ℚ F d) =
        if ∃ a : Fin r, d = 2 * a.val then 1 else 0)
    (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = Set.univ)
    (hTrivial : ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F),
        ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val)
    (hPow :
      let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
        fun t => Nat.rec
          (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
          p
          (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
          t
      ∀ z : TZ, ∀ l : Fin (r - 1),
        cohomologyMap ℚ (2 * (l.val + 1))
          (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
          (pPow l.val) ≠ 0) :
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
        t
    ∀ deg : ℕ,
        let qterm (l : Fin (r - 1))
            (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) : Cohomology ℚ TD deg :=
          if h : 2 * l.val + 2 ≤ deg then
            let d := deg - 2 * l.val - 2
            let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
            let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (by dsimp [d]; omega : 2 * (l.val + 1) + d = deg))
              (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) d (pPow l.val) βD)
          else
            0
        Function.Bijective (fun c : (Cohomology ℚ TZ deg : Type) ×
            (Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) =>
          cohomologyMap ℚ deg πTop c.1 + ∑ l : Fin (r - 1), qterm l c.2) := by
  classical
  intro pPow deg qterm
  let c := Classical.choose (betti_hc_cochain_comparison ℚ)
  have hc := Classical.choose_spec (betti_hc_cochain_comparison ℚ)
  let eComp (T : TopCat.{0}) (j : ℕ) :
      T.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) j ≃ₗ[ℚ]
        Cohomology ℚ T j :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
        (c T))).toLinearEquiv
  have hNat : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (j : ℕ)
      (a : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) j),
      cohomologyMap ℚ j f (eComp Y j a) =
        eComp X j (TopCat.singularCohomologyMap f j a) := by
    intro X Y f j a
    exact LinearMap.congr_fun ((hc.2.2.2.2 j).1 f) a
  have hNatSymm : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (j : ℕ) (a : Cohomology ℚ Y j),
      TopCat.singularCohomologyMap f j ((eComp Y j).symm a) =
        (eComp X j).symm (cohomologyMap ℚ j f a) := by
    intro X Y f j a
    apply (eComp X j).injective
    rw [← hNat f j, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hFne : Nonempty F := hConnected.toNonempty
  have hTZ_of_TD : IsEmpty TD → IsEmpty TZ := fun hTD => ⟨fun z => by
    have hz : z ∈ ⋃ i, U i := by rw [hCover]; trivial
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.1 hz
    obtain ⟨e, _⟩ := hTrivial i
    exact hTD.false (e.inv (⟨z, hzi⟩, Classical.choice hFne)).val⟩
  let f₀ : F := Classical.choice hFne
  -- Build `Bundle.Trivialization F πTop` from each `hTrivial i`.
  let triv (i : Fin m) : Bundle.Trivialization F πTop :=
    let e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F) :=
      Classical.choose (hTrivial i)
    have he : ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val :=
      Classical.choose_spec (hTrivial i)
    { toFun := fun x =>
        if hx : x ∈ πTop.hom ⁻¹' U i then
          (((e.hom ⟨x, hx⟩).1 : TZ), (e.hom ⟨x, hx⟩).2)
        else (πTop.hom x, f₀)
      invFun := fun q =>
        if hq : q.1 ∈ U i then (e.inv (⟨q.1, hq⟩, q.2)).val
        else if hne : Nonempty TD then Classical.choice hne
        else False.elim ((hTZ_of_TD (not_nonempty_iff.1 hne)).false q.1)
      source := πTop.hom ⁻¹' U i
      target := U i ×ˢ Set.univ
      map_source' := fun x hx => by
        simp only [dite_eq_left hx, Set.mem_prod, Set.mem_univ, and_true]
        exact (e.hom ⟨x, hx⟩).1.property
      map_target' := fun q hq => by
        simp only [Set.mem_prod, Set.mem_univ, and_true] at hq
        simp only [dite_eq_left hq]
        exact (e.inv (⟨q.1, hq⟩, q.2)).property
      left_inv' := fun x hx => by
        have hx' : ((e.hom ⟨x, hx⟩).1 : TZ) ∈ U i := (e.hom ⟨x, hx⟩).1.property
        simp only [dite_eq_left hx, dite_eq_left hx']
        have hpair : (⟨((e.hom ⟨x, hx⟩).1 : TZ), hx'⟩, (e.hom ⟨x, hx⟩).2) = e.hom ⟨x, hx⟩ := by
          ext <;> rfl
        rw [hpair]
        exact congrArg Subtype.val (ConcreteCategory.congr_hom e.hom_inv_id ⟨x, hx⟩)
      right_inv' := fun q hq => by
        simp only [Set.mem_prod, Set.mem_univ, and_true] at hq
        have hmem : (e.inv (⟨q.1, hq⟩, q.2)).val ∈ πTop.hom ⁻¹' U i :=
          (e.inv (⟨q.1, hq⟩, q.2)).property
        simp only [dite_eq_left hq, dite_eq_left hmem]
        have hsub : (⟨(e.inv (⟨q.1, hq⟩, q.2)).val, hmem⟩ : πTop.hom ⁻¹' U i) =
            e.inv (⟨q.1, hq⟩, q.2) := rfl
        rw [hsub]
        have h2 : e.hom (e.inv (⟨q.1, hq⟩, q.2)) = (⟨q.1, hq⟩, q.2) :=
          ConcreteCategory.congr_hom e.inv_hom_id (⟨q.1, hq⟩, q.2)
        rw [h2]
      open_source := (hOpen i).preimage πTop.hom.continuous
      open_target := (hOpen i).prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcont : Continuous ((fun y : U i × F => ((y.1 : TZ), y.2)) ∘ e.hom) :=
          ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).comp
            e.hom.hom.continuous
        exact hcont.congr fun x => by simp [Set.domRestrict]
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcont : Continuous (Subtype.val ∘ e.inv ∘
            (fun q : ↥(U i ×ˢ (Set.univ : Set F)) => (⟨q.1.1, q.2.1⟩, q.1.2))) :=
          continuous_subtypeVal.comp (e.inv.hom.continuous.comp
            (((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
              (continuous_snd.comp continuous_subtypeVal)))
        exact hcont.congr fun q => by simp [Set.domRestrict, dite_eq_left q.property.left]
      baseSet := U i
      open_baseSet := hOpen i
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x hx => by
        change (if hx' : x ∈ πTop.hom ⁻¹' U i then
          (((e.hom ⟨x, hx'⟩).1 : TZ), (e.hom ⟨x, hx'⟩).2) else (πTop.hom x, f₀)).1 = πTop.hom x
        rw [dite_eq_left hx]
        exact he ⟨x, hx⟩ }
  -- Projectivity and finiteness of `H_d(F; ℚ)`.
  have : ∀ d, Projective (((singularHomologyFunctor (ModuleCat.{0} ℚ) d).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj F) := fun _ =>
    ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ _)
  have hFfin : ∀ d ≤ deg, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) d).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj F) := fun d _ => by
    have : Module.Finite ℚ (Cohomology ℚ F d) := hFinite d
    have : Module.Finite ℚ (Module.Dual ℚ (Homology ℚ F d)) :=
      Module.Finite.equiv (cohomologyEquivDualHomology ℚ F d)
    exact finite_of_finite_dual
  -- Index family and global classes in Tau Ceti cohomology.
  let ι : ℕ → Type := fun d => {a : Fin r // d = 2 * a.val}
  let cls (d : ℕ) (idx : ι d) :
      TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d :=
    if h0 : idx.1.val = 0 then
      Eq.mp (congrArg (fun j => (TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) j : Type)) (by have := idx.2; omega : 0 = d))
        (TD.singularCohomologyZeroOne (k := ℚ))
    else
      Eq.mp (congrArg (fun j => (TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) j : Type)) (by have := idx.2; omega : 2 * ((idx.1.val - 1) + 1) = d))
        ((eComp TD (2 * ((idx.1.val - 1) + 1))).symm (pPow (idx.1.val - 1)))
  -- Verify fiberwise basis hypothesis for `TopCat.lerayHirsch_bijective_of_trivializations`.
  have hcover' : (⋃ i ∈ (Finset.univ : Finset (Fin m)), (triv i).baseSet) = Set.univ := by
    simpa [triv] using hCover
  have hfib : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ x (hx : x ∈ (triv i).baseSet),
      ∀ d ≤ deg,
        LinearIndependent ℚ (fun idx : ι d => TopCat.singularCohomologyMap
          ((triv i).fiberInclusion hx) d (cls d idx)) ∧
        ⊤ ≤ Submodule.span ℚ (Set.range fun idx : ι d =>
          TopCat.singularCohomologyMap ((triv i).fiberInclusion hx) d (cls d idx)) := by
    intro i _ x hx d _
    have : Module.Finite ℚ
        (F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) :=
      Module.Finite.equiv (eComp F d).symm
    have hfr : Module.finrank ℚ
        (F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) =
        if ∃ a : Fin r, d = 2 * a.val then 1 else 0 := by
      rw [(eComp F d).finrank_eq, hDim d]
    by_cases hex : ∃ a : Fin r, d = 2 * a.val
    · rw [ite_eq_left hex] at hfr
      obtain ⟨a, ha⟩ := hex
      let _ : Unique (ι d) :=
        { default := ⟨a, ha⟩
          uniq := fun ⟨b, hb⟩ => by
            apply Subtype.ext
            apply Fin.ext
            dsimp only
            omega }
      have hne : TopCat.singularCohomologyMap ((triv i).fiberInclusion hx) d
          (cls d ⟨a, ha⟩) ≠ 0 := by
        by_cases h0 : a.val = 0
        · subst ha
          have hd0 : 2 * a.val = 0 := by omega
          have hcls : cls (2 * a.val) ⟨a, rfl⟩ =
              Eq.mp (congrArg (fun j => (TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
                (𝟙_ (ModuleCat.{0} ℚ)) j : Type)) hd0.symm)
                (TD.singularCohomologyZeroOne (k := ℚ)) := by
            simp [cls, h0]
          rw [hcls]
          have hgen : ∀ (k : ℕ) (hk : 0 = k),
              TopCat.singularCohomologyMap ((triv i).fiberInclusion hx) k
                (Eq.mp (congrArg (fun j => (TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
                  (𝟙_ (ModuleCat.{0} ℚ)) j : Type)) hk)
                  (TD.singularCohomologyZeroOne (k := ℚ))) ≠ 0 := by
            rintro k rfl
            simp only [eq_mp_eq_cast, cast_eq]
            rw [TauCeti.singularCohomologyMap_singularCohomologyZeroOne]
            intro hzero
            have hev := congrArg (TauCeti.singularCohomologyZeroEval f₀) hzero
            rw [TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne, map_zero] at hev
            exact one_ne_zero hev
          exact hgen (2 * a.val) hd0.symm
        · let l : Fin (r - 1) := ⟨a.val - 1, by omega⟩
          have hl : d = 2 * (l.val + 1) := by dsimp [l]; omega
          have hcls : cls d ⟨a, ha⟩ =
              Eq.mp (congrArg (fun j => (TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
                (𝟙_ (ModuleCat.{0} ℚ)) j : Type)) hl.symm)
                ((eComp TD (2 * (l.val + 1))).symm (pPow l.val)) := by
            simp [cls, h0, l]
          rw [hcls]
          have hgen : ∀ (k : ℕ) (hk : 2 * (l.val + 1) = k),
              TopCat.singularCohomologyMap ((triv i).fiberInclusion hx) k
                (Eq.mp (congrArg (fun j => (TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ
                  (𝟙_ (ModuleCat.{0} ℚ)) j : Type)) hk)
                  ((eComp TD (2 * (l.val + 1))).symm (pPow l.val))) ≠ 0 := by
            rintro k rfl
            simp only [eq_mp_eq_cast, cast_eq]
            rw [hNatSymm]
            intro hzero
            have hhc : cohomologyMap ℚ (2 * (l.val + 1)) ((triv i).fiberInclusion hx)
                (pPow l.val) = 0 := (eComp F _).symm.injective (hzero.trans (map_zero _).symm)
            -- Factor `fiberInclusion hx` as `(F ≃ₜ πTop⁻¹({x})) ≫ subtypeVal`.
            let hIso : TopCat.of {y : TD | πTop.hom y = x} ≅ F :=
              TopCat.isoOfHomeo ((triv i).preimageSingletonHomeomorph hx)
            have hfac : hIso.inv ≫
                TopCat.ofHom (ContinuousMap.subtypeVal {y : TD | πTop.hom y = x}) =
                (triv i).fiberInclusion hx := by
              ext f
              rw [ConcreteCategory.comp_apply, Bundle.Trivialization.fiberInclusion_apply]
              exact congrArg Subtype.val ((triv i).preimageSingletonHomeomorph_symm_apply hx f)
            rw [← hfac, cohomologyMap_comp] at hhc
            have hinj : Function.Injective (cohomologyMap ℚ (2 * (l.val + 1)) hIso.inv) := by
              intro u v huv
              have h1 := congrArg (cohomologyMap ℚ (2 * (l.val + 1)) hIso.hom) huv
              rw [← LinearMap.comp_apply, ← cohomologyMap_comp, hIso.hom_inv_id,
                cohomologyMap_id, LinearMap.id_apply, ← LinearMap.comp_apply,
                ← cohomologyMap_comp, hIso.hom_inv_id, cohomologyMap_id,
                LinearMap.id_apply] at h1
              exact h1
            have h0' : cohomologyMap ℚ (2 * (l.val + 1))
                (TopCat.ofHom (ContinuousMap.subtypeVal {y : TD | πTop.hom y = x}))
                (pPow l.val) = 0 := hinj (hhc.trans (map_zero _).symm)
            exact hPow x l h0'
          exact hgen d hl.symm
      have hli : LinearIndependent ℚ (fun idx : ι d => TopCat.singularCohomologyMap
          ((triv i).fiberInclusion hx) d (cls d idx)) := by
        rw [linearIndependent_unique_iff]
        exact hne
      have hsp : ⊤ ≤ Submodule.span ℚ (Set.range fun idx : ι d =>
          TopCat.singularCohomologyMap ((triv i).fiberInclusion hx) d (cls d idx)) := by
        intro w _
        obtain ⟨s, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hfr w
        exact Submodule.smul_mem _ s (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      exact ⟨hli, hsp⟩
    · rw [ite_eq_right hex] at hfr
      have : IsEmpty (ι d) := ⟨fun ⟨a, ha⟩ => hex ⟨a, ha⟩⟩
      have : Subsingleton
          (F.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d) :=
        Module.finrank_zero_iff.1 hfr
      exact ⟨linearIndependent_empty_type, fun w _ => by
        rw [Subsingleton.elim w 0]; exact Submodule.zero_mem _⟩
  have hLH : Function.Bijective (TopCat.lerayHirsch (k := ℚ) πTop deg cls) :=
    TopCat.lerayHirsch_bijective_of_trivializations cls Finset.univ triv hcover' deg hFfin hfib
      deg le_rfl
  -- Identify the domain of `TopCat.lerayHirsch` with the product type in the theorem statement.
  let J := Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1
  let B (j : J) : Type :=
    TZ.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) j.1.val.2
  have hJ_ext : ∀ {j₁ j₂ : J}, j₁.1.val.1 = j₂.1.val.1 → j₁ = j₂ := by
    rintro ⟨⟨⟨d₁, q₁⟩, h₁⟩, ⟨a₁, ha₁⟩⟩ ⟨⟨⟨d₂, q₂⟩, h₂⟩, ⟨a₂, ha₂⟩⟩ hd
    dsimp only at hd h₁ h₂ ha₁ ha₂
    subst hd
    have hq : q₁ = q₂ := by omega
    subst hq
    have ha : a₁ = a₂ := Fin.ext (by omega)
    subst ha
    rfl
  let j0 : J := ⟨⟨(0, deg), zero_add deg⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
  let jl (l : Fin (r - 1)) (h : 2 * l.val + 2 ≤ deg) : J :=
    ⟨⟨(2 * (l.val + 1), deg - 2 * l.val - 2), by omega⟩, ⟨⟨l.val + 1, by omega⟩, rfl⟩⟩
  have hj0_ne_jl : ∀ (l : Fin (r - 1)) (h : 2 * l.val + 2 ≤ deg), j0 ≠ jl l h := by
    intro l h heq
    have h1 := congrArg (fun j : J => j.1.val.1) heq
    dsimp [j0, jl] at h1
    omega
  have hjl_inj : ∀ (l₁ l₂ : Fin (r - 1)) (h₁ : 2 * l₁.val + 2 ≤ deg)
      (h₂ : 2 * l₂.val + 2 ≤ deg), jl l₁ h₁ = jl l₂ h₂ → l₁ = l₂ := by
    intro l₁ l₂ h₁ h₂ heq
    have h1 := congrArg (fun j : J => j.1.val.1) heq
    dsimp [jl] at h1
    apply Fin.ext
    omega
  have hJ_cases : ∀ j : J, j = j0 ∨ ∃ (l : Fin (r - 1)) (h : 2 * l.val + 2 ≤ deg), j = jl l h := by
    rintro ⟨⟨⟨d, q⟩, hsum⟩, ⟨a, ha⟩⟩
    dsimp only at hsum ha
    by_cases h0 : a.val = 0
    · left
      exact hJ_ext (by dsimp [j0]; omega)
    · right
      let l : Fin (r - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
      have hl : 2 * l.val + 2 ≤ deg := by dsimp [l]; omega
      exact ⟨l, hl, hJ_ext (by dsimp [jl, l]; omega)⟩
  let Dom := (Cohomology ℚ TZ deg : Type) ×
    (Π l : Fin (r - 1),
      if _h : 2 * l.val + 2 ≤ deg then
        (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
      else
        PUnit)
  let eDomTo (c : Dom) : ⨁ j : J, B j :=
    DirectSum.of B j0 ((eComp TZ deg).symm c.1) +
      ∑ l : Fin (r - 1),
        if h : 2 * l.val + 2 ≤ deg then
          DirectSum.of B (jl l h)
            ((eComp TZ (deg - 2 * l.val - 2)).symm (Eq.mp (dite_eq_left h) (c.2 l)))
        else 0
  let eDomInv (x : ⨁ j : J, B j) : Dom :=
    (eComp TZ deg (x j0),
      fun l =>
        if h : 2 * l.val + 2 ≤ deg then
          Eq.mpr (dite_eq_left h) (eComp TZ (deg - 2 * l.val - 2) (x (jl l h)))
        else
          Eq.mpr (dite_eq_right h) PUnit.unit)
  have hsum_apply : ∀ (s : Finset (Fin (r - 1))) (f : Fin (r - 1) → ⨁ j : J, B j) (j : J),
      (∑ l ∈ s, f l) j = ∑ l ∈ s, f l j := fun s f j =>
    map_sum (DFinsupp.evalAddMonoidHom j) f s
  have heDomLeft : Function.LeftInverse eDomInv eDomTo := by
    intro c
    apply Prod.ext
    · dsimp [eDomInv, eDomTo]
      rw [DirectSum.of_eq_same, map_add,
        LinearEquiv.apply_symm_apply]
      have hsum0 : (∑ l : Fin (r - 1),
          (if h : 2 * l.val + 2 ≤ deg then
            DirectSum.of B (jl l h)
              ((eComp TZ (deg - 2 * l.val - 2)).symm (Eq.mp (dite_eq_left h) (c.2 l)))
          else 0)) j0 = 0 := by
        rw [hsum_apply]
        apply Finset.sum_eq_zero
        intro l _
        split_ifs with h
        · exact DirectSum.of_eq_of_ne (jl l h) j0 _ (hj0_ne_jl l h)
        · rfl
      simp only [eq_mp_eq_cast] at hsum0
      rw [hsum0, map_zero, add_zero]
    · funext l
      dsimp [eDomInv, eDomTo]
      split_ifs with h
      · rw [DirectSum.of_eq_of_ne j0 (jl l h) _ (hj0_ne_jl l h).symm, zero_add, hsum_apply]
        rw [Finset.sum_eq_single l]
        · rw [dite_eq_left h, DirectSum.of_eq_same, LinearEquiv.apply_symm_apply, cast_cast, cast_eq]
        · intro l' _ hne
          split_ifs with h'
          · exact DirectSum.of_eq_of_ne (jl l' h') (jl l h) _
              (fun heq => hne (hjl_inj l' l h' h heq.symm))
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ l) hmem
      · have hsub : Subsingleton (if _h : 2 * l.val + 2 ≤ deg then
            (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type) else PUnit) := by
          rw [dite_eq_right h]; infer_instance
        exact @Subsingleton.elim _ hsub _ _
  have heDomRight : Function.RightInverse eDomInv eDomTo := by
    intro x
    apply DirectSum.ext
    intro j
    rcases hJ_cases j with rfl | ⟨l, h, rfl⟩
    · dsimp [eDomTo, eDomInv]
      rw [DirectSum.of_eq_same, LinearEquiv.symm_apply_apply, hsum_apply]
      rw [Finset.sum_eq_zero, add_zero]
      intro l _
      split_ifs with h
      · exact DirectSum.of_eq_of_ne (jl l h) j0 _ (hj0_ne_jl l h)
      · rfl
    · dsimp [eDomTo, eDomInv]
      rw [DirectSum.of_eq_of_ne j0 (jl l h) _ (hj0_ne_jl l h).symm, zero_add, hsum_apply]
      rw [Finset.sum_eq_single l]
      · simp only [dite_eq_left h, DirectSum.of_eq_same, cast_cast, cast_eq,
          LinearEquiv.symm_apply_apply]
      · intro l' _ hne
        split_ifs with h'
        · exact DirectSum.of_eq_of_ne (jl l' h') (jl l h) _
            (fun heq => hne (hjl_inj l' l h' h heq.symm))
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ l) hmem
  have heDomBij : Function.Bijective eDomTo :=
    ⟨heDomLeft.injective, heDomRight.surjective⟩
  -- Show the target map equals `eComp TD deg ∘ lerayHirsch πTop deg cls ∘ eDomTo`.
  have hcomm : ∀ c : Dom,
      eComp TD deg (TopCat.lerayHirsch (k := ℚ) πTop deg cls (eDomTo c)) =
        cohomologyMap ℚ deg πTop c.1 + ∑ l : Fin (r - 1), qterm l c.2 := by
    intro c
    dsimp [eDomTo]
    rw [map_add, map_add, map_sum, map_sum]
    congr 1
    · -- `a = 0` summand: `πTop^* c.1 ⌣ 1 = πTop^* c.1`.
      have h0 := TopCat.lerayHirsch_lof (k := ℚ) πTop deg cls 0 deg (zero_add deg)
        ⟨⟨0, by omega⟩, rfl⟩ ((eComp TZ deg).symm c.1)
      change eComp TD deg (TopCat.lerayHirsch (k := ℚ) πTop deg cls
        (DirectSum.lof ℚ J B j0 ((eComp TZ deg).symm c.1))) = _
      rw [h0]
      have hcls0 : cls 0 ⟨⟨0, by omega⟩, rfl⟩ = TD.singularCohomologyZeroOne (k := ℚ) := by
        simp [cls]
      rw [hcls0, TopCat.singularCup_singularCohomologyZeroOne_right, ← hNat πTop deg,
        LinearEquiv.apply_symm_apply]
    · -- `l : Fin (r - 1)` summands: `πTop^* β ⌣ pPow l = pPow l ⌣ πTop^* β`.
      apply Finset.sum_congr rfl
      intro l _
      dsimp [qterm]
      split_ifs with h
      · set d := deg - 2 * l.val - 2
        set β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (c.2 l)
        have hlof := TopCat.lerayHirsch_lof (k := ℚ) πTop deg cls
          (2 * (l.val + 1)) d (by omega) ⟨⟨l.val + 1, by omega⟩, rfl⟩
          ((eComp TZ d).symm β)
        change eComp TD deg (TopCat.lerayHirsch (k := ℚ) πTop deg cls
          (DirectSum.lof ℚ J B (jl l h) ((eComp TZ d).symm β))) = _
        rw [hlof]
        have hclsl : cls (2 * (l.val + 1)) ⟨⟨l.val + 1, by omega⟩, rfl⟩ =
            (eComp TD (2 * (l.val + 1))).symm (pPow l.val) := by
          simp [cls]
        rw [hclsl]
        -- Graded commutativity: `2 * (l.val + 1)` is even, so the sign is `1`.
        have hmu : (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
          rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp]
        have hgc := TopCat.singularCup_gradedComm_tensorUnit TD ℚ hmu
          (p := 2 * (l.val + 1)) (q := d) (n := deg) (by omega)
          ((eComp TD (2 * (l.val + 1))).symm (pPow l.val))
          (TopCat.singularCohomologyMap πTop d ((eComp TZ d).symm β))
        have heven : Even ((2 * (l.val + 1)) * d) := ⟨(l.val + 1) * d, by ring⟩
        rw [heven.neg_one_pow, one_zsmul] at hgc
        rw [hgc, hNatSymm πTop d β]
        -- Match `eComp TD deg (singularCup ...)` with `Eq.mp ... (rationalCohomologyCupOnHC ...)`.
        have hsum : 2 * (l.val + 1) + d = deg := by omega
        have hcast : ∀ (n : ℕ) (hn : 2 * (l.val + 1) + d = n),
            eComp TD n (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) d n hn
              ((eComp TD (2 * (l.val + 1))).symm (pPow l.val))
              ((eComp TD d).symm (cohomologyMap ℚ d πTop β))) =
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) hn)
              (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) d (pPow l.val)
                (cohomologyMap ℚ d πTop β)) := by
          rintro n rfl
          rfl
        exact hcast deg hsum
      · simp
  have hfun : (fun c : Dom =>
        cohomologyMap ℚ deg πTop c.1 + ∑ l : Fin (r - 1), qterm l c.2) =
      (eComp TD deg) ∘ (TopCat.lerayHirsch (k := ℚ) πTop deg cls) ∘ eDomTo := by
    funext c
    exact (hcomm c).symm
  rw [hfun]
  exact (eComp TD deg).bijective.comp (hLH.comp heDomBij)

end HodgeAtoms
