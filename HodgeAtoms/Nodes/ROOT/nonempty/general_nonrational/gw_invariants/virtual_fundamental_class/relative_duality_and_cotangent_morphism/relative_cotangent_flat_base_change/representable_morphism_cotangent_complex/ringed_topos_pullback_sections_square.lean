module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- A commutative square of ring sheaves along a geometric morphism gives, at each
evaluation point, a commutative square of the evaluated section ring maps. -/
@[blueprint "ringed_topos_pullback_sections_square"]
theorem cotangentPulledBackRingSections_square {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K)
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A') (b : (Sheaf.ringedInverseImage g).obj B ⟶ B')
    (comm : (Sheaf.ringedInverseImage g).map φ ≫ b = a ≫ φ') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    (φ'.hom.app (op U)).hom.comp (cotangentPulledBackRingSections g a p) =
      (cotangentPulledBackRingSections g b p).comp (φ.hom.app (op V)).hom := by
  have hspec_a : ∀ x, (cotangentPulledBackRingSections g a p) x =
      evaluateDirectImageSection (F :=
        (sheafCompose K (forget CommRingCat)).obj A') g p
        (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a).hom.app
          (op V) x) := by
    exact Classical.choose_spec (cotangentPulledBackRingSections_exists g a p)
  have hspec_b : ∀ x, (cotangentPulledBackRingSections g b p) x =
      evaluateDirectImageSection (F :=
        (sheafCompose K (forget CommRingCat)).obj B') g p
        (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ b).hom.app
          (op V) x) := by
    exact Classical.choose_spec (cotangentPulledBackRingSections_exists g b p)
  have htrans :
      φ ≫ ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ b) =
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a) ≫
          (Sheaf.ringedDirectImage g).map φ' := by
    exact (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv_naturality_left_square
      φ b a φ' comm
  have hpoint : ∀ x,
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ b).hom.app
          (op V) ((φ.hom.app (op V)) x)) =
        (((Sheaf.ringedDirectImage g).map φ').hom.app (op V)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a).hom.app
            (op V)) x)) := by
    intro x
    have h2 := congrArg (fun m => m.hom.app (op V)) htrans
    have h3 := ConcreteCategory.congr_hom h2 x
    simpa using h3
  have hprobe : ∀ y,
      (((Sheaf.ringedDirectImage g).map φ').hom.app (op V) y) =
        ((g.R.map ((sheafCompose K (forget CommRingCat)).map φ')).hom.app (op V) y) := by
    intro y
    rfl
  have hprobeU : ∀ z,
      (((sheafCompose K (forget CommRingCat)).map φ').hom.app (op U) z) =
        (φ'.hom.app (op U)) z := by
    intro z
    rfl
  have heval : ∀ y,
      evaluateDirectImageSection (F :=
        (sheafCompose K (forget CommRingCat)).obj B') g p
        (((Sheaf.ringedDirectImage g).map φ').hom.app (op V) y) =
        (φ'.hom.app (op U))
          (evaluateDirectImageSection (F :=
            (sheafCompose K (forget CommRingCat)).obj A') g p y) := by
    intro y
    let Y := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    let lv : ∀ {X : Sheaf J (Type w)}, X.obj.obj (op V) → (Y ⟶ X) := fun z =>
      ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm z)
    have N : ∀ {X X' : Sheaf J (Type w)} (φ : X ⟶ X') (z : X.obj.obj (op V)),
        lv (φ.hom.app (op V) z) = lv z ≫ φ := by
      intro X X' φ z
      simp only [lv]
      rw [← yonedaEquiv_symm_naturality_right]
      exact (sheafificationAdjunction J _).homEquiv_naturality_right_symm _ _
    let ev : ∀ {X' : Sheaf K (Type w)}, (Y ⟶ g.R.obj X') → (g.L.obj Y ⟶ X') := fun f =>
      (g.adj.homEquiv _ _).symm f
    have E : ∀ (f : Y ⟶ g.R.obj ((sheafCompose K (forget CommRingCat)).obj A'))
        (ψ : (sheafCompose K (forget CommRingCat)).obj A' ⟶
          (sheafCompose K (forget CommRingCat)).obj B'),
        ev (f ≫ g.R.map ψ) = ev f ≫ ψ := by
      intro f ψ
      simp only [ev]
      exact g.adj.homEquiv_naturality_right_symm f ψ
    rw [hprobe y, ← hprobeU]
    change (ev (lv ((g.R.map ((sheafCompose K (forget CommRingCat)).map φ')).hom.app (op V) y))).hom.app
        (op U) p =
      (((sheafCompose K (forget CommRingCat)).map φ').hom.app (op U))
        ((ev (lv y)).hom.app (op U) p)
    erw [N, E]
    rfl
  apply RingHom.ext
  intro x
  show ((φ'.hom.app (op U)) ((cotangentPulledBackRingSections g a p) x)) =
    (cotangentPulledBackRingSections g b p) ((φ.hom.app (op V)) x)
  rw [hspec_a x, hspec_b ((φ.hom.app (op V)) x), hpoint x, heval _]

end HodgeAtoms.Stack
