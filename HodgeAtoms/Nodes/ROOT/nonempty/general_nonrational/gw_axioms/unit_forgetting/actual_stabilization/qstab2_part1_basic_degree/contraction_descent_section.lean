module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.sections_descend_common_stage
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- A section over `Spec A` of a scheme over a finite-type stage `Spec A₀` descends to a
section over some finitely generated `R`-subalgebra of `A` containing `A₀`, compatible with the
original section after base change back to `A`. -/
theorem descendSection
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (Y : Scheme.{u}) (πY : Y ⟶ Spec (.of A₀))
    [CompactSpace Y] [QuasiSeparatedSpace Y] [LocallyOfFinitePresentation πY]
    (p : Spec (.of A) ⟶ Y)
    (hp : p ≫ πY = Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) :
    ∃ (A₁ : Subalgebra R A), ∃ (hA₁ : A₁.FG), ∃ (hle : A₀ ≤ A₁),
      let φ₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
      let φA₁ : Spec (.of A) ⟶ Spec (.of A₁) :=
        Spec.map (CommRingCat.ofHom A₁.val.toRingHom)
      ∃ x : Spec (.of A₁) ⟶ pullback πY φ₁,
        x ≫ pullback.snd πY φ₁ = 𝟙 (Spec (.of A₁)) ∧
        φA₁ ≫ (x ≫ pullback.fst πY φ₁) = p := by
  classical
  haveI : IsDirectedOrder {B : Subalgebra R A // B.FG} :=
    ⟨fun B C => ⟨⟨B.1 ⊔ C.1, Subalgebra.FG.sup B.2 C.2⟩,
      (le_sup_left : B.1 ≤ B.1 ⊔ C.1), (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩⟩
  haveI : Nonempty {B : Subalgebra R A // B.FG} :=
    ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  let D : {B : Subalgebra R A // B.FG}ᵒᵖ ⥤ Scheme.{u} :=
    { obj := fun B => Spec (.of B.unop.1)
      map := fun f => Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (show _ ≤ _ from leOfHom f.unop)).toRingHom)
      map_id := fun B => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id _)
      map_comp := fun f g => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _) }
  let c : Cone D :=
    { pt := Spec (.of A)
      π :=
        { app := fun B => Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom)
          naturality := fun B C f => by
            dsimp
            rw [Category.id_comp, ← Spec.map_comp]
            rfl } }
  have hc : IsLimit c := (Stack.spec_isLimit_fg_subalgebras R A).some
  haveI : ∀ {i j : {B : Subalgebra R A // B.FG}ᵒᵖ} (f : i ⟶ j), IsAffineHom (D.map f) :=
    fun {i j} f => inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (leOfHom f.unop)).toRingHom)))
  haveI : ∀ i : {B : Subalgebra R A // B.FG}ᵒᵖ, CompactSpace (D.obj i) :=
    fun i => inferInstanceAs (CompactSpace (Spec (.of i.unop.1)))
  haveI : ∀ i : {B : Subalgebra R A // B.FG}ᵒᵖ, QuasiSeparatedSpace (D.obj i) :=
    fun i => inferInstanceAs (QuasiSeparatedSpace (Spec (.of i.unop.1)))
  obtain ⟨j, hij, σ, x₀, hx₀_snd, hx₀_fst⟩ :=
    Stack.sections_descend_common_stage (D := D) (c := c) hc (i := (⟨A₀, hA₀⟩ : {B : Subalgebra R A // B.FG}))
      (p := πY) 1 (fun _ => p) (fun _ => hp)
  refine ⟨j.1, j.2, hij, ?_⟩
  dsimp only
  refine ⟨x₀ 0, ?_, ?_⟩
  · simpa [D] using hx₀_snd 0
  · simpa [D, c] using hx₀_fst 0

end HodgeAtoms
