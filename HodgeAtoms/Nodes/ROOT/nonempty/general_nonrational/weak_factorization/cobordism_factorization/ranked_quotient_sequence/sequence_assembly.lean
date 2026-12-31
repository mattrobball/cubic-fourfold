module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sequence_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_descriptions

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Assembly of a chain of geometric quotients: the two end quotients, one term for each
character twist, and the descriptions of the semistable loci give the terms, the step maps and
all the identifications of a quotient sequence. -/
theorem exists_quotientSequence_of_terms
    {V X X₂ : Scheme.{0}} (v : V ⟶ 𝐒) [AlgebraicGeometry.IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z)) [ModObj 𝐆 (Over.mk v)]
    (x₂ : X₂ ⟶ 𝐒) [IsSeparated x₂] (jB : V ⟶ X) [IsOpenImmersion jB] (p : X ⟶ X₂)
    (n : ℕ) (hn : 0 < n) (a : Fin n → ℤ) (tw : Set ℤ)
    (hp : ∀ j, a j + 1 ∈ tw) (hm : ∀ j, a j - 1 ∈ tw)
    (S : (r : ℤ) → r ∈ tw → X.Opens)
    (CT : (r : ℤ) → r ∈ tw → (Σ P : V.Opens, Σ W : Over X₂, (Over.mk (P.ι ≫ jB ≫ p) ⟶ W)))
    (hCT1 : ∀ r hr, (CT r hr).1 = jB ⁻¹ᵁ S r hr)
    (hCT : ∀ r hr (W : V.Opens) (b : Bool), (W : Set V).Nonempty → S r hr = jB.opensFunctor.obj W →
      (∀ s t : closedPoints V, s.val ∈ W → t.val ∈ W → ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 b s t) →
      letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (CT r hr).1 → (t • x).val ∈ (CT r hr).1)
        (h : (CT r hr).2.2.left ≫ (CT r hr).2.1.hom ≫ x₂ = (CT r hr).1.ι ≫ v),
        (quotients v normal).2.2.1 (CT r hr).1 stable ((CT r hr).2.1.hom ≫ x₂)
          (Over.homMk (CT r hr).2.2.left h))
    (src tgt : V.Opens) (term₀ termₘ : (Σ P : V.Opens, Σ W : Over X₂, (Over.mk (P.ι ≫ jB ≫ p) ⟶ W))) (h0 : term₀.1 = src) (h1 : termₘ.1 = tgt)
    (g0 : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (term₀).1 → (t • x).val ∈ (term₀).1)
        (h : (term₀).2.2.left ≫ (term₀).2.1.hom ≫ x₂ = (term₀).1.ι ≫ v),
        (quotients v normal).2.2.1 (term₀).1 stable ((term₀).2.1.hom ≫ x₂)
          (Over.homMk (term₀).2.2.left h))
    (g1 : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (termₘ).1 → (t • x).val ∈ (termₘ).1)
        (h : (termₘ).2.2.left ≫ (termₘ).2.1.hom ≫ x₂ = (termₘ).1.ι ≫ v),
        (quotients v normal).2.2.1 (termₘ).1 stable ((termₘ).2.1.hom ≫ x₂)
          (Over.homMk (termₘ).2.2.left h))
    (hsrc : ∀ x : closedPoints V, x.val ∈ src ↔ ¬∃ y : closedPoints V, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y)
    (htgt : ∀ x : closedPoints V, x.val ∈ tgt ↔ ¬∃ y : closedPoints V, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y)
    (hsne : (src : Set V).Nonempty) (htne : (tgt : Set V).Nonempty)
    (P : Fin n → V.Opens) (rank : Fin n → Option ℤ)
    (hcommon : ∀ j, ∃ y : closedPoints V, y.val ∈ src ∧ y.val ∈ tgt ∧ y.val ∈ P j)
    (hrank : ∀ j r, rank j = some r → r = a j)
    (hnone : ∀ j, rank j = none → n = 1 ∧ P j = ⊤)
    (hplus : ∀ j : Fin n, j.val + 1 < n → ∃ W : V.Opens,
      (∀ x : closedPoints V, x.val ∈ W ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y) ∧
        S (a j + 1) (hp j) = jB.opensFunctor.obj W)
    (hminus : ∀ j : Fin n, 0 < j.val → ∃ W : V.Opens,
      (∀ x : closedPoints V, x.val ∈ W ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y) ∧
        S (a j - 1) (hm j) = jB.opensFunctor.obj W)
    (hwall : n = 1 → ∀ j, rank j ≠ none →
      S (a j - 1) (hm j) = jB.opensFunctor.obj src ∧ S (a j + 1) (hp j) = jB.opensFunctor.obj tgt)
    (hmem : ∀ U : Fin (n + 1) → V.Opens, U 0 = src → U (Fin.last n) = tgt →
      (∀ j : Fin n, j.val + 1 < n → ∀ x : closedPoints V,
        x.val ∈ U j.succ ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y) →
      ∀ (j : Fin n) (x : closedPoints V),
        (x.val ∈ U j.castSucc ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y) ∧
          (x.val ∈ U j.succ ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y)) :
    ∃ (terms : Fin (n + 1) → (Σ P : V.Opens, Σ W : Over X₂, (Over.mk (P.ι ≫ jB ≫ p) ⟶ W)))
      (maps : ∀ j : Fin n, (terms j.castSucc).2.1.left.PartialIso (terms j.succ).2.1.left),
      terms = (fun k => if hk₀ : k = 0 then term₀
        else if hkₘ : k = Fin.last n then termₘ
        else CT (a ⟨k.val - 1, by
            have h := k.isLt
            have hk : k.val ≠ n := fun he => hkₘ (Fin.ext he)
            omega⟩ + 1) (hp _)) ∧
      (∀ j : Fin n,
        (rank j = none → n = 1 ∧ P j = ⊤) ∧
        (∀ r : ℤ, rank j = some r → r = a j) ∧
        (∀ x : closedPoints V,
          (x.val ∈ (terms j.castSucc).1 ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y) ∧
          (x.val ∈ (terms j.succ).1 ↔ x.val ∈ P j ∧ ¬∃ y : closedPoints V, y.val ∈ P j ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y)) ∧
        (n = 1 → rank j ≠ none →
          S (a j - 1) (hm j) = jB.opensFunctor.obj src ∧
          S (a j + 1) (hp j) = jB.opensFunctor.obj tgt ∧
          (∃ (h : (CT (a j - 1) (hm j)).1 = (term₀).1) (e : (CT (a j - 1) (hm j)).2.1 ≅ (term₀).2.1),
          (CT (a j - 1) (hm j)).2.2.left ≫ e.hom.left = (V.isoOfEq h).hom ≫ (term₀).2.2.left) ∧
          (∃ (h : (CT (a j + 1) (hp j)).1 = (termₘ).1) (e : (CT (a j + 1) (hp j)).2.1 ≅ (termₘ).2.1),
          (CT (a j + 1) (hp j)).2.2.left ≫ e.hom.left = (V.isoOfEq h).hom ≫ (termₘ).2.2.left))) ∧
      (∀ k : Fin (n + 1),
        letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (terms k).1 → (t • x).val ∈ (terms k).1)
        (h : (terms k).2.2.left ≫ (terms k).2.1.hom ≫ x₂ = (terms k).1.ι ≫ v),
        (quotients v normal).2.2.1 (terms k).1 stable ((terms k).2.1.hom ≫ x₂)
          (Over.homMk (terms k).2.2.left h)) ∧
      (∀ j : Fin n, j.val + 1 < n →
        S (a j + 1) (hp j) = jB.opensFunctor.obj (terms j.succ).1) ∧
      (∀ j : Fin n, 0 < j.val →
        S (a j - 1) (hm j) = jB.opensFunctor.obj (terms j.castSucc).1 ∧
        (∃ (h : (CT (a j - 1) (hm j)).1 = (terms j.castSucc).1) (e : (CT (a j - 1) (hm j)).2.1 ≅ (terms j.castSucc).2.1),
          (CT (a j - 1) (hm j)).2.2.left ≫ e.hom.left = (V.isoOfEq h).hom ≫ (terms j.castSucc).2.2.left)) ∧
      ∀ j : Fin n,
        ∃ (h : Set.range (V.homOfLE (show (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤
              (terms j.castSucc).1 from inf_le_left) ≫ (terms j.castSucc).2.2.left) =
            Set.range (maps j).source.ι),
          Set.range (V.homOfLE (show (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤
              (terms j.succ).1 from inf_le_right) ≫ (terms j.succ).2.2.left) =
              Set.range (maps j).target.ι ∧
          IsOpenImmersion.lift (maps j).source.ι (V.homOfLE (show (terms j.castSucc).1 ⊓
              (terms j.succ).1 ≤ (terms j.castSucc).1 from inf_le_left) ≫
              (terms j.castSucc).2.2.left) (le_of_eq h) ≫ (maps j).iso.hom ≫ (maps j).target.ι =
            V.homOfLE (show (terms j.castSucc).1 ⊓ (terms j.succ).1 ≤ (terms j.succ).1
              from inf_le_right) ≫ (terms j.succ).2.2.left := by
  let term : Fin (n + 1) → (Σ P : V.Opens, Σ W : Over X₂, (Over.mk (P.ι ≫ jB ≫ p) ⟶ W)) := fun k => if hk₀ : k = 0 then term₀
    else if hkₘ : k = Fin.last n then termₘ
    else CT (a ⟨k.val - 1, by
        have h := k.isLt
        have hk : k.val ≠ n := fun he => hkₘ (Fin.ext he)
        omega⟩ + 1) (hp _)
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hopens := opens_eq_of_closedPoints v
  have hpre : ∀ r hr (W : V.Opens), S r hr = jB.opensFunctor.obj W → (CT r hr).1 = W :=
    fun r hr W h => (hCT1 r hr).trans (by rw [h]; exact jB.preimage_image_eq W)
  have hterm : ∀ (j : Fin n), j.val + 1 < n → term j.succ = CT (a j + 1) (hp j) := by
    intro j hl
    have hkm : j.succ ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_last] at this
      omega
    exact (dif_neg (Fin.succ_ne_zero j)).trans (dif_neg hkm)
  have htlast : term (Fin.last n) = termₘ := by
    have h2 : (Fin.last n : Fin (n + 1)) ≠ 0 := fun h => by
      have h3 : n = 0 := congrArg Fin.val h
      omega
    exact (dif_neg h2).trans (dif_pos rfl)
  have hdesc := hmem (fun k => (term k).1) ((congrArg Sigma.fst (show term 0 = term₀ from dif_pos rfl)).trans h0)
    ((congrArg Sigma.fst htlast).trans h1)
    (fun j hj x => by
      obtain ⟨W, hW, hS⟩ := hplus j hj
      change x.val ∈ (term j.succ).1 ↔ _
      rw [hterm j hj, hpre _ _ W hS, hW x])
  have geom : ∀ k : Fin (n + 1),
      letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (term k).1 → (t • x).val ∈ (term k).1)
        (h : (term k).2.2.left ≫ (term k).2.1.hom ≫ x₂ = (term k).1.ι ≫ v),
        (quotients v normal).2.2.1 (term k).1 stable ((term k).2.1.hom ≫ x₂)
          (Over.homMk (term k).2.2.left h) := by
    intro k
    by_cases hk0 : k = 0
    · have h2 : term k = term₀ := dif_pos hk0
      rw [h2]
      exact g0
    by_cases hkm : k = Fin.last n
    · have h2 : term k = termₘ := (dif_neg hk0).trans (dif_pos hkm)
      rw [h2]
      exact g1
    have hk1 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have hk2 : k.val ≠ n := fun h => hkm (Fin.ext h)
    have hk3 := k.isLt
    let j : Fin n := ⟨k.val - 1, by omega⟩
    have h2 : term k = CT (a j + 1) (hp j) := (dif_neg hk0).trans (dif_neg hkm)
    rw [h2]
    have hj : j.val + 1 < n := show k.val - 1 + 1 < n by omega
    obtain ⟨W, hW, hS⟩ := hplus j hj
    obtain ⟨y, -, hyt, hyp⟩ := hcommon j
    refine hCT _ (hp j) W true ⟨y.val, (hW y).2 ⟨hyp, ?_⟩⟩ hS ?_
    · rintro ⟨z, -, hz⟩
      exact (htgt y).1 hyt ⟨z, hz⟩
    · intro s t hs ht hL
      exact ((hW s).1 hs).2 ⟨t, ((hW t).1 ht).1, hL⟩
  have hmaps := exists_step_maps_of_geometric v normal x₂ (jB ≫ p) term geom
  choose maps _ hstep using hmaps
  refine ⟨term, maps, rfl, fun j => ?_, geom, fun j hj => ?_, fun j hj => ?_, hstep⟩
  · refine ⟨hnone j, hrank j, fun x => hdesc j x, fun hn1 hne => ?_⟩
    obtain ⟨hs, ht⟩ := hwall hn1 j hne
    have hj0 : j.val = 0 := by
      have := j.isLt
      omega
    have hmin : (CT (a j - 1) (hm j)).1 = term₀.1 := (hpre _ _ src hs).trans h0.symm
    have hpl : (CT (a j + 1) (hp j)).1 = termₘ.1 := (hpre _ _ tgt ht).trans h1.symm
    have gm : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (CT (a j - 1) (hm j)).1 → (t • x).val ∈ (CT (a j - 1) (hm j)).1)
        (h : (CT (a j - 1) (hm j)).2.2.left ≫ (CT (a j - 1) (hm j)).2.1.hom ≫ x₂ = (CT (a j - 1) (hm j)).1.ι ≫ v),
        (quotients v normal).2.2.1 (CT (a j - 1) (hm j)).1 stable ((CT (a j - 1) (hm j)).2.1.hom ≫ x₂)
          (Over.homMk (CT (a j - 1) (hm j)).2.2.left h) :=
      hCT _ (hm j) src false hsne hs (fun s t hs' _ hL => (hsrc s).1 hs' ⟨t, hL⟩)
    have gp : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ (CT (a j + 1) (hp j)).1 → (t • x).val ∈ (CT (a j + 1) (hp j)).1)
        (h : (CT (a j + 1) (hp j)).2.2.left ≫ (CT (a j + 1) (hp j)).2.1.hom ≫ x₂ = (CT (a j + 1) (hp j)).1.ι ≫ v),
        (quotients v normal).2.2.1 (CT (a j + 1) (hp j)).1 stable ((CT (a j + 1) (hp j)).2.1.hom ≫ x₂)
          (Over.homMk (CT (a j + 1) (hp j)).2.2.left h) :=
      hCT _ (hp j) tgt true htne ht (fun s t hs' _ hL => (htgt s).1 hs' ⟨t, hL⟩)
    exact ⟨hs, ht, ⟨hmin, exists_iso_of_geometric_terms v normal x₂ (jB ≫ p) _ term₀ hmin gm g0⟩,
      ⟨hpl, exists_iso_of_geometric_terms v normal x₂ (jB ≫ p) _ termₘ hpl gp g1⟩⟩
  · obtain ⟨W, hW, hS⟩ := hplus j hj
    refine hS.trans (congrArg jB.opensFunctor.obj (hopens W (term j.succ).1 fun x => ?_))
    rw [hW x, (hdesc j x).2]
  · obtain ⟨W, hW, hS⟩ := hminus j hj
    have hWc : W = (term j.castSucc).1 := hopens _ _ fun x => by rw [hW x, (hdesc j x).1]
    have hW1 : (CT (a j - 1) (hm j)).1 = (term j.castSucc).1 := (hpre _ _ W hS).trans hWc
    refine ⟨hS.trans (congrArg jB.opensFunctor.obj hWc), hW1, ?_⟩
    obtain ⟨y, hys, -, hyp⟩ := hcommon j
    have hno : ∀ s t : closedPoints V, s.val ∈ W → t.val ∈ W → ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 false s t :=
      fun s t hs ht hL => ((hW s).1 hs).2 ⟨t, ((hW t).1 ht).1, hL⟩
    have hne : (W : Set V).Nonempty := ⟨y.val, (hW y).2 ⟨hyp, fun ⟨z, _, hz⟩ =>
      (hsrc y).1 hys ⟨z, hz⟩⟩⟩
    exact exists_iso_of_geometric_terms v normal x₂ (jB ≫ p) (CT (a j - 1) (hm j))
      (term j.castSucc) hW1 (hCT _ (hm j) W false hne hS hno) (geom j.castSucc)

end HodgeAtoms
