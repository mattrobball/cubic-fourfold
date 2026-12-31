module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.presentation_heq
public section
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "sm(" f ")" => ofPresheafHom (yoneda.map f)

/-- Identifying the endpoints of an isomorphism gives heterogeneous equality. -/
theorem bigJFixed_ground_heq {C : Type*} [Bicategory C] {a b c : C}
    (f : a ⟶ b) {x : a ⟶ c} {u v : b ⟶ c} (N : x ≅ f ≫ u)
    (q : u = v) (L : x ≅ f ≫ v) (h : L = N ≪≫ (f ◁ᵢ eqToIso q)) : HEq L N := by
  subst v
  rw [h]
  apply heq_of_eq
  apply Iso.ext
  simp

/-- The two pasted source comparisons have the same scheme map and the same cell. -/
theorem bigJFixed_source_alignment {W V T D B : Scheme.{0}} {X Y : StackInGroupoids.{0}}
    (v : W ⟶ V) (p : V ⟶ T) (u : T ⟶ D) (m : W ⟶ T)
    (k : W ⟶ B) (l : B ⟶ D) (r r' : W ⟶ D)
    (a : St[schemeStack V] ⟶ St[Y]) (b : St[schemeStack T] ⟶ St[X])
    (j : St[schemeStack D] ⟶ St[X]) (z : St[schemeStack B] ⟶ St[Y])
    (τ : St[Y] ⟶ St[X])
    (P : sm(p) ≫ b ≅ a ≫ τ) (U : sm(u) ≫ j ≅ b ≫ 𝟙 _) (A : sm(l) ≫ j ≅ z ≫ τ)
    (x : sm(k) ≫ z ≅ sm(v) ≫ a) (y : sm(k) ≫ sm(l) ≅ sm(v) ≫ sm(p) ≫ sm(u))
    (d : sm(m) ≅ sm(v) ≫ sm(p)) (s : sm(r) ≅ sm(m) ≫ sm(u)) (t : sm(r') ≅ sm(k) ≫ sm(l))
    (h : (α_ (sm(k)) (sm(l)) j) ≪≫ (sm(k) ◁ᵢ A) ≪≫ (α_ (sm(k)) z τ).symm ≪≫ (x ▷ᵢ τ) =
      (y ▷ᵢ j) ≪≫ (α_ (sm(v)) (sm(p) ≫ sm(u)) j) ≪≫
      (sm(v) ◁ᵢ ((α_ (sm(p)) (sm(u)) j) ≪≫ (sm(p) ◁ᵢ (U ≪≫ (ρ_ b))) ≪≫ P)) ≪≫ (α_ (sm(v)) a τ).symm) :
    let R := (d ▷ᵢ b) ≪≫ (α_ (sm(v)) (sm(p)) b) ≪≫ (sm(v) ◁ᵢ P) ≪≫ (α_ (sm(v)) a τ).symm
    let L := (s ▷ᵢ j) ≪≫ (α_ (sm(m)) (sm(u)) j) ≪≫ (sm(m) ◁ᵢ U) ≪≫ (α_ (sm(m)) b (𝟙 _)).symm ≪≫
      (R ▷ᵢ 𝟙 _) ≪≫ (α_ (sm(v) ≫ a) τ (𝟙 _))
    let N := (t ▷ᵢ j) ≪≫ (α_ (sm(k)) (sm(l)) j) ≪≫ (sm(k) ◁ᵢ A) ≪≫ (α_ (sm(k)) z τ).symm ≪≫
      ((x ≪≫ (ρ_ (sm(v) ≫ a)).symm) ▷ᵢ τ) ≪≫ (α_ (sm(v) ≫ a) (𝟙 _) τ)
    r = r' ∧ HEq L N := by
  have eq : r = r' := by
    let o := (s ≪≫ (d ▷ᵢ sm(u)) ≪≫ (α_ (sm(v)) (sm(p)) (sm(u)))) ≪≫ (t ≪≫ y).symm
    have q : 𝟙 W ≫ r = 𝟙 W ≫ r' := Discrete.eq_of_hom
      (X := ⟨𝟙 W ≫ r⟩) (Y := ⟨𝟙 W ≫ r'⟩)
      ((o.hom.as.app ⟨Opposite.op W⟩).toNatTrans.app ⟨⟨𝟙 W⟩⟩)
    simpa using q
  subst r'
  intro R L N
  have hs := bigJFixed_scheme_iso_eq (S := D) (Y := schemeStack W)
    (s ≪≫ (d ▷ᵢ sm(u)) ≪≫ (α_ (sm(v)) (sm(p)) (sm(u)))) (t ≪≫ y)
  have q : (𝟙 St[Y]) ≫ τ = τ ≫ 𝟙 St[X] :=
    (Category.id_comp (obj := StackInGroupoids.{0}) τ).trans
      (Category.comp_id (obj := StackInGroupoids.{0}) τ).symm
  have hh : L = N ≪≫ ((sm(v) ≫ a) ◁ᵢ ((λ_ τ) ≪≫ (ρ_ τ).symm)) :=
    bigJFixed_ground_paste _ _ _ _ _ _ _ _ _ _ _ _ P U A x y d s t hs h
  rw [unitors_eqToIso τ q] at hh
  exact ⟨rfl,bigJFixed_ground_heq _ N q L hh⟩
end HodgeAtoms.Stack
