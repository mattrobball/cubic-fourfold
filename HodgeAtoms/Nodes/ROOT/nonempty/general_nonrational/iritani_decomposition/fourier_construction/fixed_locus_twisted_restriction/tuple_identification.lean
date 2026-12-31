module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_degree
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Comparison of ordered arm fibres determines the component labels
even before the degrees or numbers of markings have been identified. -/
theorem bigJFixed_tuple_identification (Y : SmoothProjectiveComplexVariety) :
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let M := fun k : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    ∀ (A : ℕ → D → Type) (tag : ∀ k d, A k d → M k → Prop),
    (∀ k d a x, tag k d a x → ∃ j : ↥(representedStableMapNumericalFiber Y d),
      (degreeStableMapProperty Y (k+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x) →
    (∀ k d a b x y, tag k d a x → tag k d b y → (x ≅ y) → a = b) →
    ∀ {n : ℕ} (k : Fin n → ℕ) (d : Fin n → D)
      (t z : ∀ j, A (k j) (d j)) (P R : ∀ j, M (k j)),
    (∀ j, ∃ x, tag _ _ (t j) x ∧ Nonempty (P j ≅ x)) →
    (∀ j, ∃ y, tag _ _ (z j) y ∧ Nonempty (R j ≅ y)) →
    ∀ π : Equiv.Perm (Fin n),
    (∀ j, ∃ h : k (π j) = k j, Nonempty (P j ⟶ (h ▸ R (π j) : M (k j)))) →
    (∀ j, d (π j) = d j) ∧ ∀ j, HEq (t j) (z (π j)) := by
  intro D M A tag deg uniq n k d t z P R hp hr π iso
  have aux {l l' : ℕ} {e e' : D} (a : A l e) (b : A l' e')
      (p : M l) (r : M l') (x : M l) (y : M l')
      (hx : tag l e a x) (hy : tag l' e' b y) (i : p ≅ x) (j : r ≅ y)
      (h : l' = l) (f : p ⟶ (h ▸ r : M l)) : e' = e ∧ HEq a b := by
    subst l'
    have g : x ≅ y := i.symm ≪≫ asIso f ≪≫ j
    obtain ⟨u,hu⟩ := deg _ _ _ _ hx
    obtain ⟨v,hv⟩ := deg _ _ _ _ hy
    have eq := (bigJFixed_arm_degree Y u v hu hv g).1
    subst e'
    exact ⟨rfl,heq_of_eq (uniq _ _ _ _ _ _ hx hy g)⟩
  have both (j) : d (π j) = d j ∧ HEq (t j) (z (π j)) := by
    obtain ⟨x,hx,⟨i⟩⟩ := hp j
    obtain ⟨y,hy,⟨l⟩⟩ := hr (π j)
    obtain ⟨h,⟨f⟩⟩ := iso j
    exact aux _ _ _ _ _ _ hx hy i l h f
  exact ⟨fun j => (both j).1,fun j => (both j).2⟩
end HodgeAtoms
