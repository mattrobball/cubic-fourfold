module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅

section Reflect

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {B : Type u₃} [Category.{v₃} B] [MonoidalCategory B]

/-- A natural transformation is monoidal when its image under a faithful monoidal functor is. -/
theorem isMonoidal_of_whiskerRight {K K' : X ⥤ A} [K.LaxMonoidal] [K'.LaxMonoidal]
    (τ : K ⟶ K') (F : A ⥤ B) [F.Monoidal] [F.Faithful]
    (hτ : NatTrans.IsMonoidal (Functor.whiskerRight τ F)) : NatTrans.IsMonoidal τ where
  unit := by
    apply F.map_injective
    have h := NatTrans.IsMonoidal.unit (τ := Functor.whiskerRight τ F)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.whiskerRight_app, Category.assoc] at h
    rw [F.map_comp]
    exact (cancel_epi (ε F)).mp h
  tensor x y := by
    apply F.map_injective
    have h := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight τ F) x y
    simp only [Functor.LaxMonoidal.comp_μ, Functor.whiskerRight_app, Category.assoc] at h
    rw [Functor.LaxMonoidal.μ_natural_assoc] at h
    rw [F.map_comp, F.map_comp]
    exact (cancel_epi (μ F _ _)).mp h

end Reflect

section Comparison

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] (F : A ⥤ B)

/-- The comparison between an endofunctor conjugated by `F` and the original one is monoidal. -/
theorem isMonoidal_scalarComparison [F.LaxMonoidal] (T : B ⥤ B) [T.LaxMonoidal] (H : B ⥤ A)
    [H.LaxMonoidal] (u : H ⋙ F ≅ 𝟭 B) [NatTrans.IsMonoidal u.hom] :
    NatTrans.IsMonoidal (Functor.associator (F ⋙ T) H F ≪≫
      Functor.isoWhiskerLeft (F ⋙ T) u ≪≫ Functor.rightUnitor (F ⋙ T)).hom := by
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- A monoidal comparison of endofunctors respects the counits of the tensor unit. -/
theorem unit_comparison [F.Monoidal] {S : A ⥤ A} {T : B ⥤ B} [S.Monoidal] [T.Monoidal]
    (α : S ⋙ F ≅ F ⋙ T) [NatTrans.IsMonoidal α.hom] :
    α.hom.app (𝟙_ A) ≫ T.map (η F) ≫ η T = F.map (η S) ≫ η F := by
  have h := NatTrans.IsMonoidal.unit (τ := α.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
  have e : α.hom.app (𝟙_ A) = F.map (η S) ≫ η F ≫ ε T ≫ T.map (ε F) := by
    rw [← h]
    simp only [Functor.Monoidal.η_ε_assoc, ← Functor.map_comp_assoc, Functor.Monoidal.η_ε,
      Functor.map_id, Category.id_comp]
  rw [e]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Functor.Monoidal.ε_η, Functor.map_id,
    Category.id_comp, Category.comp_id]

end Comparison

section Fibre

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  (F : A ⥤ B) [F.Full] [F.Faithful]

/-- Transport of a composition comparison of endofunctors along a fully faithful functor. -/
def transportMul {S₁ S₂ S₃ : A ⥤ A} {T₁ T₂ T₃ : B ⥤ B} (α₁ : S₁ ⋙ F ≅ F ⋙ T₁)
    (α₂ : S₂ ⋙ F ≅ F ⋙ T₂) (α₃ : S₃ ⋙ F ≅ F ⋙ T₃) (m : T₃ ≅ T₂ ⋙ T₁) :
    S₃ ≅ S₂ ⋙ S₁ :=
  Functor.fullyFaithfulCancelRight F
    (α₃ ≪≫ Functor.isoWhiskerLeft F m ≪≫ (Functor.associator F T₂ T₁).symm ≪≫
      Functor.isoWhiskerRight α₂.symm T₁ ≪≫ Functor.associator S₂ F T₁ ≪≫
      Functor.isoWhiskerLeft S₂ α₁.symm ≪≫ (Functor.associator S₂ S₁ F).symm)

/-- The image of `transportMul` under the functor. -/
theorem transportMul_map {S₁ S₂ S₃ : A ⥤ A} {T₁ T₂ T₃ : B ⥤ B} (α₁ : S₁ ⋙ F ≅ F ⋙ T₁)
    (α₂ : S₂ ⋙ F ≅ F ⋙ T₂) (α₃ : S₃ ⋙ F ≅ F ⋙ T₃) (m : T₃ ≅ T₂ ⋙ T₁) (x : A) :
    F.map ((transportMul F α₁ α₂ α₃ m).hom.app x) =
      α₃.hom.app x ≫ m.hom.app (F.obj x) ≫ T₁.map (α₂.inv.app x) ≫ α₁.inv.app (S₂.obj x) := by
  simp [transportMul]

/-- `transportMul` of monoidal comparisons is monoidal. -/
theorem transportMul_isMonoidal [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    {S₁ S₂ S₃ : A ⥤ A} {T₁ T₂ T₃ : B ⥤ B}
    [S₁.Monoidal] [S₂.Monoidal] [S₃.Monoidal] [T₁.Monoidal] [T₂.Monoidal] [T₃.Monoidal]
    (α₁ : S₁ ⋙ F ≅ F ⋙ T₁) (α₂ : S₂ ⋙ F ≅ F ⋙ T₂) (α₃ : S₃ ⋙ F ≅ F ⋙ T₃)
    (m : T₃ ≅ T₂ ⋙ T₁)
    [NatTrans.IsMonoidal α₁.hom] [NatTrans.IsMonoidal α₂.hom] [NatTrans.IsMonoidal α₃.hom]
    [NatTrans.IsMonoidal m.hom] :
    NatTrans.IsMonoidal (transportMul F α₁ α₂ α₃ m).hom := by
  have h : Functor.whiskerRight (transportMul F α₁ α₂ α₃ m).hom F =
      (α₃ ≪≫ Functor.isoWhiskerLeft F m ≪≫ (Functor.associator F T₂ T₁).symm ≪≫
        Functor.isoWhiskerRight α₂.symm T₁ ≪≫ Functor.associator S₂ F T₁ ≪≫
        Functor.isoWhiskerLeft S₂ α₁.symm ≪≫ (Functor.associator S₂ S₁ F).symm).hom := by
    ext x
    simp [transportMul]
  have : NatTrans.IsMonoidal (Functor.whiskerRight (transportMul F α₁ α₂ α₃ m).hom F) := by
    rw [h]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  exact isMonoidal_of_whiskerRight _ F this

/-- Transport of a unit comparison of an endofunctor along a fully faithful functor. -/
def transportOne {S : A ⥤ A} {T : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T) (o : T ≅ 𝟭 B) : S ≅ 𝟭 A :=
  Functor.fullyFaithfulCancelRight F
    (α ≪≫ Functor.isoWhiskerLeft F o ≪≫ F.rightUnitor ≪≫ F.leftUnitor.symm)

/-- The image of `transportOne` under the functor. -/
theorem transportOne_map {S : A ⥤ A} {T : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T) (o : T ≅ 𝟭 B) (x : A) :
    F.map ((transportOne F α o).hom.app x) = α.hom.app x ≫ o.hom.app (F.obj x) := by
  simp [transportOne]

/-- `transportOne` of monoidal comparisons is monoidal. -/
theorem transportOne_isMonoidal [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    {S : A ⥤ A} {T : B ⥤ B} [S.Monoidal] [T.Monoidal] (α : S ⋙ F ≅ F ⋙ T) (o : T ≅ 𝟭 B)
    [NatTrans.IsMonoidal α.hom] [NatTrans.IsMonoidal o.hom] :
    NatTrans.IsMonoidal (transportOne F α o).hom := by
  have h : Functor.whiskerRight (transportOne F α o).hom F =
      (α ≪≫ Functor.isoWhiskerLeft F o ≪≫ F.rightUnitor ≪≫ F.leftUnitor.symm).hom := by
    ext x
    simp [transportOne]
  have : NatTrans.IsMonoidal (Functor.whiskerRight (transportOne F α o).hom F) := by
    rw [h]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  exact isMonoidal_of_whiskerRight _ F this

/-- Transport of a zero comparison of an endofunctor along a fully faithful monoidal functor. -/
def transportZero [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    {S : A ⥤ A} {T : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T) (z : T ≅ 𝟙_ (B ⥤ B)) : S ≅ 𝟙_ (A ⥤ A) :=
  NatIso.ofComponents
    (fun x => F.preimageIso (α.app x ≪≫ z.app (F.obj x) ≪≫ Functor.Monoidal.εIso F))
    (fun {x y} f => F.map_injective (by
      have h1 : F.map (S.map f) ≫ α.hom.app y = α.hom.app x ≫ T.map (F.map f) :=
        α.hom.naturality f
      have h2 : T.map (F.map f) ≫ z.hom.app (F.obj y) = z.hom.app (F.obj x) ≫ 𝟙 (𝟙_ B) :=
        z.hom.naturality (F.map f)
      change F.map (S.map f ≫ F.preimage (α.hom.app y ≫ z.hom.app (F.obj y) ≫ ε F)) =
        F.map (F.preimage (α.hom.app x ≫ z.hom.app (F.obj x) ≫ ε F) ≫ 𝟙 (𝟙_ A))
      rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage, F.map_id, Category.comp_id,
        reassoc_of% h1, reassoc_of% h2]
      exact congrArg _ (congrArg _ (Category.id_comp _))))

/-- The image of `transportZero` under the functor. -/
theorem transportZero_map [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    {S : A ⥤ A} {T : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T) (z : T ≅ 𝟙_ (B ⥤ B)) (x : A) :
    F.map ((transportZero F α z).hom.app x) = α.hom.app x ≫ z.hom.app (F.obj x) ≫ ε F :=
  F.map_preimage _

/-- Transport of an addition comparison of endofunctors along a fully faithful monoidal
functor. -/
def transportAdd [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    {S S₁ S₂ : A ⥤ A} {T T₁ T₂ : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T) (α₁ : S₁ ⋙ F ≅ F ⋙ T₁)
    (α₂ : S₂ ⋙ F ≅ F ⋙ T₂) (a : T ≅ T₁ ⊗ T₂) : S ≅ S₁ ⊗ S₂ :=
  NatIso.ofComponents
    (fun x => F.preimageIso (α.app x ≪≫ a.app (F.obj x) ≪≫
      (tensorIso (α₁.app x) (α₂.app x)).symm ≪≫ Functor.Monoidal.μIso F (S₁.obj x) (S₂.obj x)))
    (fun {x y} f => F.map_injective (by
      have h0 : F.map (S.map f) ≫ α.hom.app y = α.hom.app x ≫ T.map (F.map f) :=
        α.hom.naturality f
      have h1 : T₁.map (F.map f) ≫ α₁.inv.app y = α₁.inv.app x ≫ F.map (S₁.map f) :=
        α₁.inv.naturality f
      have h2 : T₂.map (F.map f) ≫ α₂.inv.app y = α₂.inv.app x ≫ F.map (S₂.map f) :=
        α₂.inv.naturality f
      have ha : T.map (F.map f) ≫ a.hom.app (F.obj y) =
          a.hom.app (F.obj x) ≫ (T₁.map (F.map f) ⊗ₘ T₂.map (F.map f)) := by
        have := a.hom.naturality (F.map f)
        rwa [Monoidal.tensorObj_map] at this
      have hS : (S₁ ⊗ S₂ : A ⥤ A).map f = S₁.map f ⊗ₘ S₂.map f := Monoidal.tensorObj_map ..
      change F.map (S.map f ≫ F.preimage (α.hom.app y ≫ a.hom.app (F.obj y) ≫
            (α₁.inv.app y ⊗ₘ α₂.inv.app y) ≫ μ F (S₁.obj y) (S₂.obj y))) =
        F.map (F.preimage (α.hom.app x ≫ a.hom.app (F.obj x) ≫
            (α₁.inv.app x ⊗ₘ α₂.inv.app x) ≫ μ F (S₁.obj x) (S₂.obj x)) ≫
          (S₁ ⊗ S₂ : A ⥤ A).map f)
      rw [hS, F.map_comp, F.map_comp, F.map_preimage, F.map_preimage]
      simp only [Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural, reassoc_of% h0, reassoc_of% ha,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h1, h2]))

/-- The image of `transportAdd` under the functor. -/
theorem transportAdd_map [MonoidalCategory A] [MonoidalCategory B] [F.Monoidal]
    {S S₁ S₂ : A ⥤ A} {T T₁ T₂ : B ⥤ B} (α : S ⋙ F ≅ F ⋙ T) (α₁ : S₁ ⋙ F ≅ F ⋙ T₁)
    (α₂ : S₂ ⋙ F ≅ F ⋙ T₂) (a : T ≅ T₁ ⊗ T₂) (x : A) :
    F.map ((transportAdd F α α₁ α₂ a).hom.app x) =
      α.hom.app x ≫ a.hom.app (F.obj x) ≫ (α₁.inv.app x ⊗ₘ α₂.inv.app x) ≫
        μ F (S₁.obj x) (S₂.obj x) :=
  F.map_preimage _

end Fibre

section Restriction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A₂ : Type u₃} [Category.{v₃} A₂] {B₂ : Type u₄} [Category.{v₄} B₂]
  (F : A ⥤ B) (F₂ : A₂ ⥤ B₂) [F₂.Full] [F₂.Faithful]
  {R : A ⥤ A₂} {R' : B ⥤ B₂} (θ : R ⋙ F₂ ≅ F ⋙ R')

/-- Transport of a restriction comparison of endofunctors along a fully faithful functor. -/
def transportRestriction {S : A ⥤ A} {S₂ : A₂ ⥤ A₂} {T : B ⥤ B} {T₂ : B₂ ⥤ B₂}
    (α : S ⋙ F ≅ F ⋙ T) (α₂ : S₂ ⋙ F₂ ≅ F₂ ⋙ T₂) (ρ : T ⋙ R' ≅ R' ⋙ T₂) :
    S ⋙ R ≅ R ⋙ S₂ :=
  Functor.fullyFaithfulCancelRight F₂
    (Functor.associator S R F₂ ≪≫ Functor.isoWhiskerLeft S θ ≪≫
      (Functor.associator S F R').symm ≪≫ Functor.isoWhiskerRight α R' ≪≫
      Functor.associator F T R' ≪≫ Functor.isoWhiskerLeft F ρ ≪≫
      (Functor.associator F R' T₂).symm ≪≫ Functor.isoWhiskerRight θ.symm T₂ ≪≫
      Functor.associator R F₂ T₂ ≪≫ Functor.isoWhiskerLeft R α₂.symm ≪≫
      (Functor.associator R S₂ F₂).symm)

/-- The defining equation of `transportRestriction`. -/
theorem transportRestriction_map {S : A ⥤ A} {S₂ : A₂ ⥤ A₂} {T : B ⥤ B} {T₂ : B₂ ⥤ B₂}
    (α : S ⋙ F ≅ F ⋙ T) (α₂ : S₂ ⋙ F₂ ≅ F₂ ⋙ T₂) (ρ : T ⋙ R' ≅ R' ⋙ T₂) (x : A) :
    F₂.map ((transportRestriction F F₂ θ α α₂ ρ).hom.app x) =
      θ.hom.app (S.obj x) ≫ R'.map (α.hom.app x) ≫ ρ.hom.app (F.obj x) ≫
        T₂.map (θ.inv.app x) ≫ α₂.inv.app (R.obj x) := by
  simp [transportRestriction]

/-- `transportRestriction` of monoidal comparisons is monoidal. -/
theorem transportRestriction_isMonoidal [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory A₂] [MonoidalCategory B₂] [F.Monoidal] [F₂.Monoidal]
    [R.Monoidal] [R'.Monoidal] {S : A ⥤ A} {S₂ : A₂ ⥤ A₂} {T : B ⥤ B} {T₂ : B₂ ⥤ B₂}
    [S.Monoidal] [S₂.Monoidal] [T.Monoidal] [T₂.Monoidal]
    (α : S ⋙ F ≅ F ⋙ T) (α₂ : S₂ ⋙ F₂ ≅ F₂ ⋙ T₂) (ρ : T ⋙ R' ≅ R' ⋙ T₂)
    [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal α.hom] [NatTrans.IsMonoidal α₂.hom]
    [NatTrans.IsMonoidal ρ.hom] :
    NatTrans.IsMonoidal (transportRestriction F F₂ θ α α₂ ρ).hom := by
  have h : Functor.whiskerRight (transportRestriction F F₂ θ α α₂ ρ).hom F₂ =
      (Functor.associator S R F₂ ≪≫ Functor.isoWhiskerLeft S θ ≪≫
        (Functor.associator S F R').symm ≪≫ Functor.isoWhiskerRight α R' ≪≫
        Functor.associator F T R' ≪≫ Functor.isoWhiskerLeft F ρ ≪≫
        (Functor.associator F R' T₂).symm ≪≫ Functor.isoWhiskerRight θ.symm T₂ ≪≫
        Functor.associator R F₂ T₂ ≪≫ Functor.isoWhiskerLeft R α₂.symm ≪≫
        (Functor.associator R S₂ F₂).symm).hom := by
    ext x
    simp [transportRestriction]
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (transportRestriction F F₂ θ α α₂ ρ).hom F₂) := by
    rw [h]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    have h1 : NatTrans.IsMonoidal θ.inv := inferInstance
    have h2 : NatTrans.IsMonoidal (Functor.whiskerRight θ.inv T₂) := inferInstance
    have h3 : NatTrans.IsMonoidal (Functor.whiskerLeft S θ.hom) := inferInstance
    have h4 : NatTrans.IsMonoidal (Functor.whiskerLeft F ρ.hom) := inferInstance
    have h5 : NatTrans.IsMonoidal (Functor.whiskerRight α.hom R') := inferInstance
    have h6 : NatTrans.IsMonoidal (Functor.whiskerLeft R α₂.inv) := inferInstance
    have h7 : NatTrans.IsMonoidal (Functor.associator S R F₂).hom := inferInstance
    have h8 : NatTrans.IsMonoidal (Functor.associator S F R').inv := inferInstance
    infer_instance
  exact isMonoidal_of_whiskerRight _ F₂ this

/-- A functor whose composite with a monoidal equivalence is isomorphic to a monoidal functor is
monoidal. -/
@[instance_reducible]
def monoidalOfSquare [MonoidalCategory A] [MonoidalCategory A₂] [MonoidalCategory B₂]
    (e : A₂ ≌ B₂) [e.functor.Monoidal] [e.inverse.Monoidal] (R : A ⥤ A₂) {K : A ⥤ B₂}
    [K.Monoidal] (θ : R ⋙ e.functor ≅ K) : R.Monoidal :=
  Functor.Monoidal.transport
    (Functor.isoWhiskerRight θ.symm e.inverse ≪≫ Functor.associator R e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft R e.unitIso.symm ≪≫ R.rightUnitor)

/-- The square defining `monoidalOfSquare` is monoidal. -/
theorem monoidalOfSquare_isMonoidal [MonoidalCategory A] [MonoidalCategory A₂]
    [MonoidalCategory B₂] (e : A₂ ≌ B₂) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] (R : A ⥤ A₂) {K : A ⥤ B₂} [K.Monoidal] (θ : R ⋙ e.functor ≅ K) :
    letI := monoidalOfSquare e R θ
    NatTrans.IsMonoidal θ.hom := by
  letI := monoidalOfSquare e R θ
  let i : K ⋙ e.inverse ≅ R :=
    Functor.isoWhiskerRight θ.symm e.inverse ≪≫ Functor.associator R e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft R e.unitIso.symm ≪≫ R.rightUnitor
  haveI hi : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  have h : θ.hom = (Functor.whiskerRight i.inv e.functor ≫
      (Functor.associator K e.inverse e.functor).hom ≫
      Functor.whiskerLeft K e.counitIso.hom ≫ K.rightUnitor.hom) := by
    ext x
    simp [i]
  rw [h]
  infer_instance

end Restriction

end HodgeAtoms.Stack

end
