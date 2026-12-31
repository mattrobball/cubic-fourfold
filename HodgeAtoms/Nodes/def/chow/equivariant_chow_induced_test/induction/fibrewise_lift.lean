module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public section

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [Category.{u} C]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting along double opposites and back is the identity up to the evident map. -/
private noncomputable def doubleOpUnit (F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) :
    (opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp F) ⟶ F where
  app _ := CategoryStruct.id _
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro a b f g hη
    obtain rfl := LocallyDiscrete.eq_of_hom hη
    obtain rfl := Subsingleton.elim hη (𝟙 _)
    simp only [PrelaxFunctor.map₂_id]
    exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id := by
    intro a
    ext y
    change 𝟙 _ ≫ (F.mapId a).hom.toNatTrans.app y =
      ((((opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp F)).mapId
        a).hom.toNatTrans.app y) ≫ 𝟙 _ ≫ 𝟙 _
    rw [← Pseudofunctor.mapId'_eq_mapId F, ← Pseudofunctor.mapId'_eq_mapId
      ((opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp F))]
    simp only [Pseudofunctor.comp_mapId'_eq_mapId']
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  naturality_comp := by
    intro a b c f g
    ext y
    change 𝟙 _ ≫ (F.mapComp f g).hom.toNatTrans.app y =
      ((((opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp F)).mapComp
        f g).hom.toNatTrans.app y) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (F.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    rw [← Pseudofunctor.mapComp'_eq_mapComp F, ← Pseudofunctor.mapComp'_eq_mapComp
      ((opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp F))]
    simp only [Pseudofunctor.comp_mapComp'_eq_mapComp']
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `doubleOpUnit` is natural in the pseudofunctor. -/
private theorem doubleOpUnit_natural {F G : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} (p : F ⟶ G) :
    Nonempty (doubleOpUnit F ≫ p ≅
      (opOp C).toPseudofunctor.whiskerLeft ((unopUnop C).toPseudofunctor.whiskerLeft p) ≫
        doubleOpUnit G) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => (λ_ (p.app a)) ≪≫ (ρ_ (p.app a)).symm) (fun {a b} f => ?_)⟩
  ext y
  simp [doubleOpUnit]
  exact (Category.id_comp _).symm

/-- A map between restrictions along double opposites comes from a map of the original
pseudofunctors, compatibly with maps out of the target. -/
private theorem exists_descend_doubleOp {E P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    (i : (unopUnop C).toPseudofunctor.comp E ⟶ (unopUnop C).toPseudofunctor.comp P) :
    ∃ j : E ⟶ P, ∀ {A : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} (p : P ⟶ A) (a : E ⟶ A),
      Nonempty (i ≫ (unopUnop C).toPseudofunctor.whiskerLeft p ≅
        (unopUnop C).toPseudofunctor.whiskerLeft a) → Nonempty (j ≫ p ≅ a) := by
  let o := (opOp C).toPseudofunctor
  have : ∀ x, ((doubleOpUnit E).app x).toFunctor.IsEquivalence := fun x =>
    inferInstanceAs (𝟭 (E.obj x)).IsEquivalence
  let d := (doubleOpUnit E).equivalenceOfIsEquivalence
  refine ⟨d.inv ≫ o.whiskerLeft i ≫ doubleOpUnit P, fun {A} p a ⟨e⟩ => ?_⟩
  obtain ⟨n⟩ := doubleOpUnit_natural p
  obtain ⟨m⟩ := doubleOpUnit_natural a
  let w : o.whiskerLeft (i ≫ (unopUnop C).toPseudofunctor.whiskerLeft p) ≅
      o.whiskerLeft ((unopUnop C).toPseudofunctor.whiskerLeft a) :=
    { hom := Pseudofunctor.whiskerLeft₂ o e.hom
      inv := Pseudofunctor.whiskerLeft₂ o e.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, e.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, e.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  let U := (unopUnop C).toPseudofunctor.whiskerLeft p
  let t : (o.whiskerLeft i ≫ doubleOpUnit P) ≫ p ≅ doubleOpUnit E ≫ a :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ n ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso ((o.whiskerLeftComp i U).symm ≪≫ w) _ ≪≫ m.symm
  exact ⟨α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso d.inv t ≪≫ (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso d.counit a ≪≫ λ_ a⟩

/-- The component of an isomorphism of strong transformations. -/
private def appIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{u, u + 1}} {i j : F ⟶ G}
    (e : i ≅ j) (x : B) : i.app x ≅ j.app x where
  hom := e.hom.as.app x
  inv := e.inv.as.app x
  hom_inv_id := congrArg (fun m => m.as.app x) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app x) e.inv_hom_id

/-- Isomorphisms may be tested after restriction along double opposites. -/
private theorem iso_of_doubleOp {E P : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} (i j : E ⟶ P)
    (e : (unopUnop C).toPseudofunctor.whiskerLeft i ≅ (unopUnop C).toPseudofunctor.whiskerLeft j) :
    Nonempty (i ≅ j) :=
  ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => appIso e ((opOp C).toPseudofunctor.obj a))
    (fun f => e.hom.as.naturality ((opOp C).toPseudofunctor.map f))⟩

variable {P A₁ A₂ A₀ : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} (p₁ : P ⟶ A₁) (p₂ : P ⟶ A₂)
  (f : A₁ ⟶ A₀) (g : A₂ ⟶ A₀) (ε : p₁ ≫ f ≅ p₂ ≫ g)

/-- The square `ε` is a 2-pullback of categories on every fibre: arrows of `P` are compatible
pairs of arrows, and every compatible pair of objects comes from `P`. -/
structure IsFibrewisePullback : Prop where
  map_unique : ∀ (b) {x y : P.obj b}
    (n : (p₁.app b).toFunctor.obj x ⟶ (p₁.app b).toFunctor.obj y)
    (m : (p₂.app b).toFunctor.obj x ⟶ (p₂.app b).toFunctor.obj y),
    (f.app b).toFunctor.map n ≫ (ε.hom.as.app b).toNatTrans.app y =
      (ε.hom.as.app b).toNatTrans.app x ≫ (g.app b).toFunctor.map m →
    ∃! h : x ⟶ y, (p₁.app b).toFunctor.map h = n ∧ (p₂.app b).toFunctor.map h = m
  obj_exists : ∀ (b) (y : A₁.obj b) (c : A₂.obj b)
    (ζ : (f.app b).toFunctor.obj y ≅ (g.app b).toFunctor.obj c),
    ∃ (z : P.obj b) (a : y ≅ (p₁.app b).toFunctor.obj z) (d : c ≅ (p₂.app b).toFunctor.obj z),
      (f.app b).toFunctor.map a.hom ≫ (ε.hom.as.app b).toNatTrans.app z =
        ζ.hom ≫ (g.app b).toFunctor.map d.hom

/-- Whiskering an invertible 2-cell of composites. -/
private noncomputable def whiskerSquare {D : Type (u + 1)} [Category.{u} D]
    (K : LocallyDiscrete D ⥤ᵖ LocallyDiscrete C) {E : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    {a : E ⟶ A₁} {b : E ⟶ A₂} (e : a ≫ f ≅ b ≫ g) :
    K.whiskerLeft a ≫ K.whiskerLeft f ≅ K.whiskerLeft b ≫ K.whiskerLeft g :=
  Pseudofunctor.StrongTrans.isoMk (fun x => appIso e (K.obj x))
    (fun l => e.hom.as.naturality (K.map l))

/-- The comparison with the explicit 2-fibre product, after restriction to double opposites. -/
private noncomputable def fibrewiseComparison :
    (unopUnop C).toPseudofunctor.comp P ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u}
      ((unopUnop C).toPseudofunctor.whiskerLeft f) ((unopUnop C).toPseudofunctor.whiskerLeft g) :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} _ _
    ((unopUnop C).toPseudofunctor.whiskerLeft p₁) ((unopUnop C).toPseudofunctor.whiskerLeft p₂)
    (whiskerSquare f g (unopUnop C).toPseudofunctor ε)

variable {p₁ p₂ f g ε}

private theorem square_inv {D : Type*} [Category* D] {a b c d : D} (s : a ≅ b) (t : c ≅ d)
    {v : a ⟶ c} {w : b ⟶ d} (h : s.hom ≫ w = v ≫ t.hom) : s.inv ≫ v = w ≫ t.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, t.hom_inv_id, Category.comp_id]

private theorem fibrewiseComparison_isEquivalence (h : IsFibrewisePullback p₁ p₂ f g ε) (x) :
    ((fibrewiseComparison p₁ p₂ f g ε).app x).toFunctor.IsEquivalence := by
  let b : LocallyDiscrete C := (unopUnop C).toPseudofunctor.obj x
  let m : P.obj b ⥤ CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor :=
    ((fibrewiseComparison p₁ p₂ f g ε).app x).toFunctor
  change m.IsEquivalence
  have hF : m.Faithful := ⟨fun {y z} s t hst => by
    have h1 : (p₁.app b).toFunctor.map s = (p₁.app b).toFunctor.map t :=
      congrArg CategoricalPullback.Hom.fst hst
    have h2 : (p₂.app b).toFunctor.map s = (p₂.app b).toFunctor.map t :=
      congrArg CategoricalPullback.Hom.snd hst
    exact (h.map_unique b ((p₁.app b).toFunctor.map t) ((p₂.app b).toFunctor.map t)
      ((ε.hom.as.app b).toNatTrans.naturality t)).unique ⟨h1, h2⟩ ⟨rfl, rfl⟩⟩
  have hf : m.Full := ⟨fun {y z} s => by
    obtain ⟨t, ⟨h1, h2⟩, -⟩ := h.map_unique b s.fst s.snd s.w
    exact ⟨t, CategoricalPullback.hom_ext h1 h2⟩⟩
  have he : m.EssSurj := ⟨fun y => by
    obtain ⟨z, a, d, w⟩ := h.obj_exists b y.fst y.snd y.iso
    refine ⟨z, ⟨CategoricalPullback.mkIso a.symm d.symm ?_⟩⟩
    exact square_inv ((f.app b).toFunctor.mapIso a) ((g.app b).toFunctor.mapIso d) w⟩
  exact {}

/-- Maps into a fibrewise 2-pullback are given by compatible pairs of maps. -/
theorem IsFibrewisePullback.exists_lift (h : IsFibrewisePullback p₁ p₂ f g ε)
    {E : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} (a : E ⟶ A₁) (b : E ⟶ A₂) (e : a ≫ f ≅ b ≫ g) :
    ∃ i : E ⟶ P, Nonempty (i ≫ p₁ ≅ a) ∧ Nonempty (i ≫ p₂ ≅ b) := by
  let U := (unopUnop C).toPseudofunctor
  let m := fibrewiseComparison p₁ p₂ f g ε
  have : ∀ x, (m.app x).toFunctor.IsEquivalence := fibrewiseComparison_isEquivalence h
  let d := m.equivalenceOfIsEquivalence
  let l := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (U.whiskerLeft f) (U.whiskerLeft g)
    (U.whiskerLeft a) (U.whiskerLeft b) (whiskerSquare f g U e)
  obtain ⟨i, hi⟩ := exists_descend_doubleOp (l ≫ d.inv)
  refine ⟨i, hi p₁ a ⟨?_⟩, hi p₂ b ⟨?_⟩⟩
  · exact α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso d.inv
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso d.counit _ ≪≫ λ_ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _
  · exact α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso d.inv
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso d.counit _ ≪≫ λ_ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _

/-- When the base has at most one arrow between two objects of a fibre, maps into a fibrewise
2-pullback are isomorphic as soon as both components are. -/
theorem IsFibrewisePullback.iso_of_components (h : IsFibrewisePullback p₁ p₂ f g ε)
    (h₀ : ∀ (b) {x y : A₀.obj b} (m n : x ⟶ y), m = n)
    {E : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} (i j : E ⟶ P)
    (e₁ : i ≫ p₁ ≅ j ≫ p₁) (e₂ : i ≫ p₂ ≅ j ≫ p₂) : Nonempty (i ≅ j) := by
  let U := (unopUnop C).toPseudofunctor
  let m := fibrewiseComparison p₁ p₂ f g ε
  have : ∀ x, (m.app x).toFunctor.IsEquivalence := fibrewiseComparison_isEquivalence h
  let d := m.equivalenceOfIsEquivalence
  let c₁ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (U.whiskerLeft f) (U.whiskerLeft g)
    (U.whiskerLeft p₁) (U.whiskerLeft p₂) (whiskerSquare f g U ε)
  let c₂ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (U.whiskerLeft f) (U.whiskerLeft g)
    (U.whiskerLeft p₁) (U.whiskerLeft p₂) (whiskerSquare f g U ε)
  let k₁ : (U.whiskerLeft i ≫ m) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ _ ≅
      (U.whiskerLeft j ≫ m) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ _ :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ c₁ ≪≫ whiskerSquare p₁ p₁ U e₁ ≪≫
      Bicategory.whiskerLeftIso _ c₁.symm ≪≫ (α_ _ _ _).symm
  let k₂ : (U.whiskerLeft i ≫ m) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _ ≅
      (U.whiskerLeft j ≫ m) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _ :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ c₂ ≪≫ whiskerSquare p₂ p₂ U e₂ ≪≫
      Bicategory.whiskerLeftIso _ c₂.symm ≪≫ (α_ _ _ _).symm
  let k : U.whiskerLeft i ≫ m ≅ U.whiskerLeft j ≫ m :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} _ _ k₁ k₂ (by
      ext x y
      exact h₀ _ _ _)
  exact iso_of_doubleOp i j ((ρ_ _).symm ≪≫ Bicategory.whiskerLeftIso _ d.unit ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso k d.inv ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ d.unit.symm ≪≫ ρ_ _)

/-- A fibrewise 2-pullback stays one after restriction along a pseudofunctor. -/
theorem IsFibrewisePullback.restrict (h : IsFibrewisePullback p₁ p₂ f g ε)
    {D : Type (u + 1)} [Category.{u} D] (K : LocallyDiscrete D ⥤ᵖ LocallyDiscrete C) :
    ∃ ε' : K.whiskerLeft p₁ ≫ K.whiskerLeft f ≅ K.whiskerLeft p₂ ≫ K.whiskerLeft g,
      IsFibrewisePullback (K.whiskerLeft p₁) (K.whiskerLeft p₂) (K.whiskerLeft f)
        (K.whiskerLeft g) ε' :=
  ⟨whiskerSquare f g K ε, ⟨fun b => h.map_unique (K.obj b), fun b => h.obj_exists (K.obj b)⟩⟩

end HodgeAtoms.Stack
