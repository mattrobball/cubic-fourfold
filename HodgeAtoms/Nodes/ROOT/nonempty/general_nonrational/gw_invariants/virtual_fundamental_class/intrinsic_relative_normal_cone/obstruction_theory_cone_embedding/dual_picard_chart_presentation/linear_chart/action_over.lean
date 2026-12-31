module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.CategoryTheory.EpiMono

public section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms HodgeAtoms.Stack

namespace HodgeAtoms.Cones

section

universe v u

variable {R : Type*} [MonoidWithZero R]
  {D₁ D₂ E E' : Type*} [Category D₁] [Category D₂] [Category E] [Category E'] {u : E ⥤ E'}
  {π₁ : D₁ ⥤ E} {π₂ : D₂ ⥤ E'} {φ : D₁ ⥤ D₂} (ov : φ ⋙ π₂ ≅ π₁ ⋙ u)
  {m₁ : R → D₁ ⥤ D₁} {m₂ : R → D₂ ⥤ D₂}
  {e₁ : E ⥤ D₁} {e₂ : E' ⥤ D₂}
  (O₁ : ∀ s, m₁ s ⋙ π₁ ≅ π₁) (O₂ : ∀ s, m₂ s ⋙ π₂ ≅ π₂)
  (ζ₁ : e₁ ⋙ π₁ ≅ 𝟭 E) (ζ₂ : e₂ ⋙ π₂ ≅ 𝟭 E')
  (a₁ : ∀ s t, m₁ (s * t) ≅ m₁ t ⋙ m₁ s) (a₂ : ∀ s t, m₂ (s * t) ≅ m₂ t ⋙ m₂ s)
  (z₁ : m₁ 0 ≅ π₁ ⋙ e₁) (z₂ : m₂ 0 ≅ π₂ ⋙ e₂)
  (hO₁ : ∀ s t z, π₁.map ((a₁ s t).hom.app z) ≫ (O₁ s).hom.app ((m₁ t).obj z) ≫ (O₁ t).hom.app z
    = (O₁ (s * t)).hom.app z)
  (hO₂ : ∀ s t z, π₂.map ((a₂ s t).hom.app z) ≫ (O₂ s).hom.app ((m₂ t).obj z) ≫ (O₂ t).hom.app z
    = (O₂ (s * t)).hom.app z)
  (hz₁ : ∀ z, π₁.map (z₁.hom.app z) ≫ ζ₁.hom.app (π₁.obj z) = (O₁ 0).hom.app z)
  (hz₂ : ∀ z, π₂.map (z₂.hom.app z) ≫ ζ₂.hom.app (π₂.obj z) = (O₂ 0).hom.app z)
  (act : ∀ s, m₁ s ⋙ φ ≅ φ ⋙ m₂ s) (zm : e₁ ⋙ φ ≅ u ⋙ e₂)
  (hassoc : ∀ s t z, (act (s * t)).hom.app z ≫ (a₂ s t).hom.app (φ.obj z) =
    φ.map ((a₁ s t).hom.app z) ≫ (act s).hom.app ((m₁ t).obj z) ≫ (m₂ s).map ((act t).hom.app z))
  (hzero : ∀ z, φ.map (z₁.hom.app z) ≫ zm.hom.app (π₁.obj z) =
    (act 0).hom.app z ≫ z₂.hom.app (φ.obj z) ≫ e₂.map (ov.hom.app z))

include hO₁ hO₂ hz₁ hz₂ hassoc hzero in
/-- For a map over a functor of bases, compatibility with zero and
multiplication forces both comparison cells to preserve the base.
This extends the same-base cancellation in EquivariantMorphism.zeroMod_actMod_over. -/
theorem actionComparisonsOverBase :
    (∀ x, π₂.map (zm.hom.app x) ≫ ζ₂.hom.app (u.obj x) = ov.hom.app (e₁.obj x) ≫ u.map (ζ₁.hom.app x)) ∧
    (∀ s z, π₂.map ((act s).hom.app z) ≫ (O₂ s).hom.app (φ.obj z) ≫ ov.hom.app z =
      ov.hom.app ((m₁ s).obj z) ≫ u.map ((O₁ s).hom.app z)) := by
  -- second route over X
  obtain ⟨P, hPdef⟩ : ∃ P : ∀ s z, u.obj (π₁.obj ((m₁ s).obj z)) ⟶ u.obj (π₁.obj z), ∀ s z, P s z =
    ov.inv.app ((m₁ s).obj z) ≫ π₂.map ((act s).hom.app z) ≫ (O₂ s).hom.app (φ.obj z) ≫
      ov.hom.app z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ∀ x : E, u.obj x ⟶ u.obj x, ∀ x, ε x =
    u.map (ζ₁.inv.app x) ≫ ov.inv.app (e₁.obj x) ≫ π₂.map (zm.hom.app x) ≫ ζ₂.hom.app (u.obj x) :=
    ⟨_, fun _ => rfl⟩
  have isoε : ∀ x, IsIso (ε x) := fun x => by rw [hε]; infer_instance
  have natO₂ : ∀ s {x y} (f : x ⟶ y), π₂.map ((m₂ s).map f) ≫ (O₂ s).hom.app y =
      (O₂ s).hom.app x ≫ π₂.map f := fun s x y f => (O₂ s).hom.naturality f
  have natov : ∀ {x y} (f : x ⟶ y), π₂.map (φ.map f) ≫ ov.hom.app y = ov.hom.app x ≫ u.map (π₁.map f) :=
    fun f => ov.hom.naturality f
  have natov' : ∀ {x y} (f : x ⟶ y), u.map (π₁.map f) ≫ ov.inv.app y = ov.inv.app x ≫ π₂.map (φ.map f) :=
    fun f => ov.inv.naturality f
  have natζ₂ : ∀ {x y} (f : x ⟶ y), π₂.map (e₂.map f) ≫ ζ₂.hom.app y = ζ₂.hom.app x ≫ f :=
    fun f => ζ₂.hom.naturality f
  have hP : ∀ s t z, P (s * t) z = u.map (π₁.map ((a₁ s t).hom.app z)) ≫ P s ((m₁ t).obj z) ≫ P t z := by
    intro s t z
    have h := congrArg π₂.map (hassoc s t z)
    simp only [Functor.map_comp] at h
    rw [hPdef, hPdef, hPdef, ← hO₂ s t (φ.obj z)]
    simp only [Category.assoc]
    rw [reassoc_of% h, reassoc_of% (natO₂ s ((act t).hom.app z)),
      reassoc_of% (natov' ((a₁ s t).hom.app z))]
    erw [Iso.hom_inv_id_app_assoc]
  have hP0 : ∀ z, P 0 z = u.map ((O₁ 0).hom.app z) ≫ ε (π₁.obj z) := by
    intro z
    have h := congrArg π₂.map (hzero z)
    simp only [Functor.map_comp] at h
    rw [hPdef, hε, ← hz₂ (φ.obj z), ← hz₁ z, u.map_comp]
    have n := natζ₂ (ov.hom.app z)
    simp only [Category.assoc]
    erw [← n, ← reassoc_of% h]
    rw [← Category.assoc (u.map (ζ₁.hom.app _)), ← u.map_comp, Iso.hom_inv_id_app, u.map_id, Category.id_comp]
    erw [reassoc_of% (natov' (z₁.hom.app z))]
    rfl
  have natε : ∀ {x y} (f : x ⟶ y), ε x ≫ u.map f = u.map f ≫ ε y := by
    intro x y f
    have n1 := congrArg u.map (ζ₁.inv.naturality f)
    have n2 := ov.inv.naturality (e₁.map f)
    have n3 := congrArg π₂.map (zm.hom.naturality f)
    have n4 := ζ₂.hom.naturality (u.map f)
    simp only [Functor.map_comp] at n1 n3
    dsimp at n1 n2 n3 n4
    rw [hε, hε]
    simp only [Category.assoc]
    erw [← n4, ← reassoc_of% n3, ← reassoc_of% n2, reassoc_of% n1]
  have cong0 : ∀ r z, r = 0 → P r z = u.map ((O₁ r).hom.app z) ≫ ε (π₁.obj z) := by
    rintro _ z rfl; exact hP0 z
  have ε1 : ∀ z, ε (π₁.obj ((m₁ 0).obj z)) = 𝟙 _ := by
    intro z
    have h := hP 0 0 z
    rw [cong0 _ z (mul_zero 0), ← hO₁, u.map_comp, u.map_comp, hP0, hP0] at h
    simp only [Category.assoc] at h
    have h2 := (cancel_epi _).mp ((cancel_epi _).mp h)
    have := isoε (π₁.obj z)
    have h3 : 𝟙 _ ≫ (u.map ((O₁ 0).hom.app z) ≫ ε (π₁.obj z)) =
      ε (π₁.obj ((m₁ 0).obj z)) ≫ (u.map ((O₁ 0).hom.app z) ≫ ε (π₁.obj z)) := (Category.id_comp _).trans h2
    exact ((cancel_mono _).mp h3).symm
  have ε2 : ∀ x, ε x = 𝟙 (u.obj x) := by
    intro x
    have h6 := natε ((O₁ 0).hom.app (e₁.obj x) ≫ ζ₁.hom.app x)
    erw [ε1, Category.id_comp] at h6
    have h7 : u.map ((O₁ 0).hom.app (e₁.obj x) ≫ ζ₁.hom.app x) ≫ 𝟙 _ =
      u.map ((O₁ 0).hom.app (e₁.obj x) ≫ ζ₁.hom.app x) ≫ ε x := (Category.comp_id _).trans h6
    exact ((cancel_epi _).mp h7).symm
  have hPall : ∀ s z, P s z = u.map ((O₁ s).hom.app z) := by
    intro s z
    have h := hP 0 s z
    rw [cong0 _ z (zero_mul s), ε2, Category.comp_id, ← hO₁, u.map_comp, u.map_comp, hP0, ε2, Category.comp_id] at h
    exact ((cancel_epi _).mp ((cancel_epi _).mp h)).symm
  refine ⟨fun x => ?_, fun s z => ?_⟩
  · have h := ε2 x
    rw [hε] at h
    have h' := congrArg (fun k => ov.hom.app (e₁.obj x) ≫ u.map (ζ₁.hom.app x) ≫ k) h
    simpa using h'
  · have h := congrArg (fun k => ov.hom.app ((m₁ s).obj z) ≫ k) (hPall s z)
    rw [hPdef] at h
    simpa using h

end

end HodgeAtoms.Cones
