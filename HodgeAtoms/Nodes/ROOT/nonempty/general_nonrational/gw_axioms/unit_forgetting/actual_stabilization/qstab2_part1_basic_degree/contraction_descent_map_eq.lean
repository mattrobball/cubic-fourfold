module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- Two morphisms over a stage `Spec A₁` into a target scheme over `Spec A₁` which agree after
base change to `Spec A` agree after base change to some finitely generated `R`-subalgebra
`A₂` of `A` containing `A₁`. -/
theorem descendMapEq
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (A₁ : Subalgebra R A) (hA₁ : A₁.FG)
    (C T : Scheme.{u})
    (πC : C ⟶ Spec (.of A₁)) (πT : T ⟶ Spec (.of A₁))
    [QuasiCompact πC] [LocallyOfFiniteType πT]
    (u v : C ⟶ T)
    (hu : u ≫ πT = πC) (hv : v ≫ πT = πC)
    (huv : (Over.pullback (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))).map
        ((Over.homMk u hu : Over.mk πC ⟶ Over.mk πT)) =
      (Over.pullback (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))).map
        ((Over.homMk v hv : Over.mk πC ⟶ Over.mk πT))) :
    ∃ (A₂ : Subalgebra R A), ∃ (hA₂ : A₂.FG), ∃ (hle : A₁ ≤ A₂),
      let φ : Spec (.of A₂) ⟶ Spec (.of A₁) :=
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
      (Over.pullback φ).map ((Over.homMk u hu : Over.mk πC ⟶ Over.mk πT)) = (Over.pullback φ).map ((Over.homMk v hv : Over.mk πC ⟶ Over.mk πT)) := by
  classical
  haveI : IsDirectedOrder {B : Subalgebra R A // B.FG} :=
    ⟨fun B C => ⟨⟨B.1 ⊔ C.1, Subalgebra.FG.sup B.2 C.2⟩,
      (le_sup_left : B.1 ≤ B.1 ⊔ C.1), (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩⟩
  haveI : Nonempty ({B : Subalgebra R A // B.FG}ᵒᵖ) :=
    ⟨Opposite.op ⟨⊥, Subalgebra.fg_bot⟩⟩
  haveI : IsCofiltered ({B : Subalgebra R A // B.FG}ᵒᵖ) :=
    { cone_objs := fun X Y => by
        obtain ⟨Z, hZ1, hZ2⟩ := exists_ge_ge X.unop Y.unop
        exact ⟨Opposite.op Z, Quiver.Hom.op (homOfLE hZ1),
          Quiver.Hom.op (homOfLE hZ2), trivial⟩
      cone_maps := fun {X Y} f g => ⟨X, 𝟙 X, by subsingleton⟩ }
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
  let j : {B : Subalgebra R A // B.FG}ᵒᵖ := Opposite.op ⟨A₁, hA₁⟩
  let AOver : Over (D.obj j) := Over.mk πC
  let BOver : Over (D.obj j) := Over.mk πT
  haveI : QuasiCompact AOver.hom := inferInstanceAs (QuasiCompact πC)
  haveI : LocallyOfFiniteType BOver.hom := inferInstanceAs (LocallyOfFiniteType πT)
  have huv' : (Over.pullback (c.π.app j)).map ((Over.homMk u hu : Over.mk πC ⟶ Over.mk πT)) =
      (Over.pullback (c.π.app j)).map ((Over.homMk v hv : Over.mk πC ⟶ Over.mk πT)) := by
    simpa [j, c, D] using huv
  obtain ⟨k, g, heq⟩ := hc.exists_overPullback_map_eq_map (D := D) (j := j)
    (A := AOver) (B := BOver) ((Over.homMk u hu : Over.mk πC ⟶ Over.mk πT)) ((Over.homMk v hv : Over.mk πC ⟶ Over.mk πT)) huv'
  refine ⟨k.unop.1, k.unop.2, leOfHom g.unop, ?_⟩
  simpa [D] using heq

end HodgeAtoms
