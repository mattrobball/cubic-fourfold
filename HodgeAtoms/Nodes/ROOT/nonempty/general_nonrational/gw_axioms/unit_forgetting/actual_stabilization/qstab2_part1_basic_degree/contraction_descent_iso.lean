module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- On an open subscheme `U` of a scheme `Y` over a finite-type stage `Spec A₁`, if a morphism
`r : X ⟶ Y` is an isomorphism over `U` after base change to `Spec A`, then after base change to
some finitely generated `R`-subalgebra `A₂` of `A` containing `A₁` its base change over `U` is
again an isomorphism. -/
theorem descendIsoPullbackMap
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (A₁ : Subalgebra R A) (hA₁ : A₁.FG)
    (X Y : Scheme.{u}) (πX : X ⟶ Spec (.of A₁)) (πY : Y ⟶ Spec (.of A₁))
    (r : X ⟶ Y) (hr : r ≫ πY = πX)
    (U : Y.Opens)
    [CompactSpace ↥(pullback r U.ι)] [CompactSpace ↥U.toScheme]
    [QuasiSeparatedSpace ↥U.toScheme]
    [LocallyOfFinitePresentation (pullback.snd r U.ι)]
    (hIso : IsIso (pullback.map (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))
      (pullback.fst r U.ι ≫ πX)
      (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))
      (U.ι ≫ πY)
      (𝟙 (Spec (.of A)))
      (pullback.snd r U.ι)
      (𝟙 (Spec (.of A₁)))
      (by rw [Category.comp_id, Category.id_comp])
      (by
        calc (pullback.fst r U.ι ≫ πX) ≫ 𝟙 (Spec (.of A₁))
            = pullback.fst r U.ι ≫ πX := Category.comp_id _
          _ = pullback.fst r U.ι ≫ (r ≫ πY) := by rw [hr]
          _ = (pullback.fst r U.ι ≫ r) ≫ πY := (Category.assoc _ _ _).symm
          _ = (pullback.snd r U.ι ≫ U.ι) ≫ πY := by
              rw [pullback.condition (f := r) (g := U.ι)]
          _ = pullback.snd r U.ι ≫ (U.ι ≫ πY) := Category.assoc _ _ _))) :
    ∃ (A₂ : Subalgebra R A), ∃ (hA₂ : A₂.FG), ∃ (hle : A₁ ≤ A₂),
      let φ : Spec (.of A₂) ⟶ Spec (.of A₁) :=
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
      IsIso (pullback.map φ (pullback.fst r U.ι ≫ πX) φ (U.ι ≫ πY)
        (𝟙 (Spec (.of A₂))) (pullback.snd r U.ι) (𝟙 (Spec (.of A₁)))
        (by rw [Category.comp_id, Category.id_comp])
        (by
          calc (pullback.fst r U.ι ≫ πX) ≫ 𝟙 (Spec (.of A₁))
              = pullback.fst r U.ι ≫ πX := Category.comp_id _
            _ = pullback.fst r U.ι ≫ (r ≫ πY) := by rw [hr]
            _ = (pullback.fst r U.ι ≫ r) ≫ πY := (Category.assoc _ _ _).symm
            _ = (pullback.snd r U.ι ≫ U.ι) ≫ πY := by
                rw [pullback.condition (f := r) (g := U.ι)]
            _ = pullback.snd r U.ι ≫ (U.ι ≫ πY) := Category.assoc _ _ _)) := by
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
  haveI : IsIso (pullback.map (c.π.app j)
      (pullback.fst r U.ι ≫ πX) (c.π.app j) (U.ι ≫ πY)
      (𝟙 (((Functor.const {B : Subalgebra R A // B.FG}ᵒᵖ).obj c.pt).obj j))
      (pullback.snd r U.ι) (𝟙 (D.obj j))
      (by
        calc c.π.app j ≫ 𝟙 (D.obj j)
            = c.π.app j := Category.comp_id _
          _ = 𝟙 (((Functor.const {B : Subalgebra R A // B.FG}ᵒᵖ).obj c.pt).obj j) ≫
              c.π.app j := (Category.id_comp _).symm)
      (by
        calc (pullback.fst r U.ι ≫ πX) ≫ 𝟙 (Spec (.of A₁))
            = pullback.fst r U.ι ≫ πX := Category.comp_id _
          _ = pullback.fst r U.ι ≫ (r ≫ πY) := by rw [hr]
          _ = (pullback.fst r U.ι ≫ r) ≫ πY := (Category.assoc _ _ _).symm
          _ = (pullback.snd r U.ι ≫ U.ι) ≫ πY := by
              rw [pullback.condition (f := r) (g := U.ι)]
          _ = pullback.snd r U.ι ≫ (U.ι ≫ πY) := Category.assoc _ _ _)) := by
    simpa [j, c, D] using hIso
  obtain ⟨k, garrow, hiso⟩ :=
    hc.exists_isIso_pullbackMap (D := D) (i := j)
      (X := pullback r U.ι) (Y := U.toScheme)
      (p := pullback.fst r U.ι ≫ πX) (q := U.ι ≫ πY)
      (g := pullback.snd r U.ι)
      (by
        calc pullback.snd r U.ι ≫ (U.ι ≫ πY)
            = (pullback.snd r U.ι ≫ U.ι) ≫ πY := (Category.assoc _ _ _).symm
          _ = (pullback.fst r U.ι ≫ r) ≫ πY := by
              rw [← pullback.condition (f := r) (g := U.ι)]
          _ = pullback.fst r U.ι ≫ (r ≫ πY) := Category.assoc _ _ _
          _ = pullback.fst r U.ι ≫ πX := by rw [hr])
  refine ⟨k.unop.1, k.unop.2, leOfHom garrow.unop, ?_⟩
  simpa [D] using hiso

end HodgeAtoms
