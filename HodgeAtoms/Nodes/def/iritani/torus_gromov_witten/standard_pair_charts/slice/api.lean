module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open MonoidalCategory CartesianMonoidalCategory HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1)))

set_option backward.isDefEq.respectTransparency false in
theorem mkStandardStablePair_rankOne_scale_range (v d : ℤ) (s : ℕ)
    (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    letI := a.pair.action
    let I := ULift.{0} (Fin a.pair.dimension)
    let V : Over S := Over.mk (AffineSpace I S ↘ S)
    (∀ (R : Type) [CommRing R] [Algebra ℂ R]
        (g : (Spec (CommRingCat.of R)).asOver S ⟶ G)
        (x : (Spec (CommRingCat.of R)).asOver S ⟶ V) (k : I),
      (lift g x ≫ γ[G, V]).left.appTop (AffineSpace.coord S k) =
        (show Γ(((Spec (CommRingCat.of R)).asOver S).left, ⊤) from
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv
            (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := R) g ⟨0⟩ : Rˣ).val) *
            x.left.appTop (AffineSpace.coord S k)) ∧
    ∀ p : AffineSpace I S, p ∈ Set.range a.pair.openTorsor.eps.left ↔
      ∃ k : I, p ∈ (AffineSpace I S).basicOpen (AffineSpace.coord S k) := by
  let h := edidinGrahamStandardPair_geometry (K := ℂ) 1 (max (s + 1) 1) (by omega)
  let a₀ := Classical.choose h
  let _ := a₀.action
  obtain ⟨_, e, _, hact, hrange, _, _⟩ := (Classical.choose_spec (Classical.choose_spec h)).2
  have he (k : ULift.{0} (Fin a₀.dimension)) : e.symm (⟨0⟩, (e k).2) = k := by
    have hh : (⟨0⟩, (e k).2) = e k := Prod.ext (Subsingleton.elim _ _) rfl
    exact (congrArg e.symm hh).trans (e.symm_apply_apply k)
  constructor
  · intro R _ _ g x k
    have hh := hact R g x ⟨0⟩ (e k).2
    dsimp only at hh
    rw [he] at hh
    exact hh
  · intro p
    refine (hrange p).trans ⟨fun hp => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hp ⟨0⟩
      exact ⟨_, hj⟩
    · rintro ⟨k, hk⟩ i
      obtain rfl := Subsingleton.elim i (⟨0⟩ : ULift.{0} (Fin 1))
      exact ⟨(e k).2, by rw [he]; exact hk⟩

set_option backward.isDefEq.respectTransparency false in
theorem mkStandardStablePair_rankOne_slice (v d : ℤ) (s : ℕ)
    (hc : d - v < ((s + 1 : ℕ) : ℤ)) (i : Fin (s + 1)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    let A : Over S := Over.mk (complexAffineSpace (Fin s) ↘ S)
    ∀ labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)),
    ∃ σ : A ⟶ U, ∀ j : Fin (s + 1),
      (σ ≫ a.pair.openTorsor.eps).left.appTop
        (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) =
        i.insertNth (α := fun _ => Γ(A.left, ⊤)) (1 : Γ(A.left, ⊤)) (AffineSpace.coord S) j := by
  intro a U
  let _ := a.pair.action
  intro A labels
  let I := ULift.{0} (Fin a.pair.dimension)
  let W : Over S := Over.mk (AffineSpace I S ↘ S)
  let ε : U ⟶ W := a.pair.openTorsor.eps
  have : IsOpenImmersion ε.left := a.pair.isOpen
  let r : Fin (s + 1) → Γ(A.left, ⊤) := i.insertNth (α := fun _ => Γ(A.left, ⊤)) 1 (AffineSpace.coord S)
  let u : A.left ⟶ W.left := AffineSpace.homOfVector A.hom (fun k : I => r (labels k).2.down)
  have hu (j : Fin (s + 1)) :
      u.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) = r j := by
    refine (AffineSpace.homOfVector_appTop_coord A.hom (fun k : I => r (labels k).2.down)
      (labels.symm (⟨0⟩, ⟨j⟩))).trans ?_
    rw [labels.apply_symm_apply]
  have hr : Set.range u ⊆ Set.range ε.left := by
    rintro _ ⟨p, rfl⟩
    refine ((mkStandardStablePair_rankOne_scale_range v d s hc).2 _).mpr
      ⟨labels.symm (⟨0⟩, ⟨i⟩), ?_⟩
    change p ∈ u ⁻¹ᵁ W.left.basicOpen (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨i⟩)))
    rw [Scheme.preimage_basicOpen_top, hu, show r i = 1 by simp [r], Scheme.basicOpen_one]
    exact trivial
  let σ := IsOpenImmersion.lift ε.left u hr
  have hσ : σ ≫ ε.left = u := IsOpenImmersion.lift_fac _ _ _
  have hw : σ ≫ U.hom = A.hom := by
    rw [← ε.w, ← Category.assoc, hσ]
    exact AffineSpace.homOfVector_over _ _
  refine ⟨Over.homMk σ hw, fun j => ?_⟩
  change (σ ≫ ε.left).appTop _ = r j
  rw [hσ, hu]

end HodgeAtoms
