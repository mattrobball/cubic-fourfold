module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Unfolding equation for `toBigFppfProj` on objects. -/
theorem toBigFppfProj_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (a : ToBigFppfObj B S hS 𝒳) :
    (toBigFppfProj B S hS 𝒳).obj a = a.base := by
  rfl

/-- Unfolding equation for `toBigFppfProj` on morphisms. -/
theorem toBigFppfProj_map
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    {a b : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b) :
    (toBigFppfProj B S hS 𝒳).map f =
      eqToHom (toBigFppfProj_obj B S hS 𝒳 a) ≫ f.base ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 b).symm := by
  change f.base = 𝟙 _ ≫ f.base ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Any functor between `ToBigFppfObj` categories that preserves `.base` on objects and morphisms
strictly commutes with `toBigFppfProj`. -/
theorem toBigFppfProj_comp_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (F : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴)
    (hobj : ∀ a, (F.obj a).base = a.base)
    (hmap : ∀ {a b : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b),
      (F.map f).base = eqToHom (hobj a) ≫ f.base ≫ eqToHom (hobj b).symm) :
    F ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳 :=
  CategoryTheory.Functor.ext hobj (fun {a b} f => by simpa [toBigFppfProj] using hmap f)

/-- Unfolding equation for the underlying `BasedCategory` of `toCatFiberedInGroupoids`. -/
theorem toCatFiberedInGroupoids_val
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    (toCatFiberedInGroupoids B S hS 𝒳).val =
      { obj := ToBigFppfObj B S hS 𝒳
        p := toBigFppfProj B S hS 𝒳 } := by
  rfl

/-- Construct a 1-morphism between images of `toCatFiberedInGroupoids` from a functor between
their `ToBigFppfObj` total categories commuting strictly with `toBigFppfProj`. -/
noncomputable def toCatFiberedInGroupoids_mkHom
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (F : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴)
    (hw : F ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳) :
    toCatFiberedInGroupoids B S hS 𝒳 ⟶ toCatFiberedInGroupoids B S hS 𝒴 :=
  Bicategory.InducedBicategory.mkHom { toFunctor := F, w := hw }

/-- Congruence for `toCatFiberedInGroupoids_mkHom` in the underlying functor. -/
theorem toCatFiberedInGroupoids_mkHom_congr
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    {F G : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴}
    (hwF : F ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳)
    (hwG : G ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳)
    (h : F = G) :
    toCatFiberedInGroupoids_mkHom B S hS F hwF =
      toCatFiberedInGroupoids_mkHom B S hS G hwG := by
  subst h
  rfl

/-- `toCatFiberedInGroupoids_mkHom` of the identity functor is the identity 1-morphism. -/
theorem toCatFiberedInGroupoids_mkHom_id
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    toCatFiberedInGroupoids_mkHom B S hS (𝟭 (ToBigFppfObj B S hS 𝒳)) rfl =
      𝟙 (toCatFiberedInGroupoids B S hS 𝒳) := by
  rfl

/-- `toCatFiberedInGroupoids_mkHom` of a composite functor is the composite 1-morphism. -/
theorem toCatFiberedInGroupoids_mkHom_comp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S}
    (F : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴)
    (hwF : F ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳)
    (G : ToBigFppfObj B S hS 𝒴 ⥤ ToBigFppfObj B S hS 𝒵)
    (hwG : G ⋙ toBigFppfProj B S hS 𝒵 = toBigFppfProj B S hS 𝒴) :
    toCatFiberedInGroupoids_mkHom B S hS (F ⋙ G)
        (by rw [Functor.assoc, hwG, hwF]) =
      toCatFiberedInGroupoids_mkHom B S hS F hwF ≫
        toCatFiberedInGroupoids_mkHom B S hS G hwG := by
  rfl

/-- An object of `ToBigFppfObj B S hS 𝒳`, viewed as an object of the total category of
`toCatFiberedInGroupoids B S hS 𝒳`. -/
noncomputable def toCatFiberedInGroupoidsObj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (a : ToBigFppfObj B S hS 𝒳) : (toCatFiberedInGroupoids B S hS 𝒳).val.obj :=
  a

/-- The structure functor of `toCatFiberedInGroupoids` sends `toCatFiberedInGroupoidsObj a` to
`a.base`. -/
theorem toCatFiberedInGroupoids_p_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (a : ToBigFppfObj B S hS 𝒳) :
    (toCatFiberedInGroupoids B S hS 𝒳).val.p.obj (toCatFiberedInGroupoidsObj B S hS a) =
      a.base := by
  rfl

/-- The total category of `toCatFiberedInGroupoids B S hS 𝒳` read back as `ToBigFppfObj B S hS 𝒳`
(the identity functor). -/
noncomputable def toCatFiberedInGroupoidsToObj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    (toCatFiberedInGroupoids B S hS 𝒳).val.obj ⥤ ToBigFppfObj B S hS 𝒳 :=
  𝟭 _

/-- `toCatFiberedInGroupoidsToObj` is over `BigFppfOver B S hS`. -/
theorem toCatFiberedInGroupoidsToObj_comp_proj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙ toBigFppfProj B S hS 𝒳 =
      (toCatFiberedInGroupoids B S hS 𝒳).val.p := by
  rfl

/-- `toCatFiberedInGroupoidsToObj` sends `toCatFiberedInGroupoidsObj a` to `a`. -/
theorem toCatFiberedInGroupoidsToObj_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (a : ToBigFppfObj B S hS 𝒳) :
    (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS a) = a := by
  rfl

/-- `toCatFiberedInGroupoidsToObj` is full. -/
instance toCatFiberedInGroupoidsToObj_full
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    (toCatFiberedInGroupoidsToObj B S hS 𝒳).Full :=
  inferInstanceAs (𝟭 (ToBigFppfObj B S hS 𝒳)).Full

/-- `toCatFiberedInGroupoidsToObj` is faithful. -/
instance toCatFiberedInGroupoidsToObj_faithful
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    (toCatFiberedInGroupoidsToObj B S hS 𝒳).Faithful :=
  inferInstanceAs (𝟭 (ToBigFppfObj B S hS 𝒳)).Faithful

/-- `toCatFiberedInGroupoidsToObj` is an equivalence of categories. -/
instance toCatFiberedInGroupoidsToObj_isEquivalence
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    (toCatFiberedInGroupoidsToObj B S hS 𝒳).IsEquivalence :=
  inferInstanceAs (𝟭 (ToBigFppfObj B S hS 𝒳)).IsEquivalence


/-- Construct a 1-morphism from a represented category fibred in groupoids to
`toCatFiberedInGroupoids 𝒳` from a functor from the slice over a site object to
`ToBigFppfObj 𝒳` commuting strictly with the projections. -/
noncomputable def pointHomOfFunctor
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (F : Over U ⥤ ToBigFppfObj B S hS 𝒳)
    (hw : F ⋙ toBigFppfProj B S hS 𝒳 = Over.forget U) :
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
      toCatFiberedInGroupoids B S hS 𝒳 :=
  Bicategory.InducedBicategory.mkHom { toFunctor := F, w := hw }

/-- `pointHomOfFunctor` on objects is `toCatFiberedInGroupoidsObj` of the functor value. -/
theorem pointHomOfFunctor_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (F : Over U ⥤ ToBigFppfObj B S hS 𝒳)
    (hw : F ⋙ toBigFppfProj B S hS 𝒳 = Over.forget U) (a : Over U) :
    (pointHomOfFunctor B S hS F hw).hom.toFunctor.obj a =
      toCatFiberedInGroupoidsObj B S hS (F.obj a) := by
  rfl

/-- The fibre component of an identity morphism in `ToBigFppfObj`. -/
theorem toBigFppfObj_id_fiber
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (a : ToBigFppfObj B S hS 𝒳) :
    Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 a) =
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op a.base.left.obj)))).inv.app
        a.fiber := by
  have h : ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).mapId (.mk (op a.base)) =
      𝒳.X.toSchPseudofunctor.mapId (.mk (op a.base.left.obj)) := by
    apply Iso.ext
    change 𝒳.X.toSchPseudofunctor.map₂ (eqToHom rfl) ≫ _ = _
    simp
    exact Category.id_comp _
  change (((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).mapId
    (.mk (op a.base))).inv.toNatTrans.app a.fiber = _
  rw [h]
  rfl

/-- The fibre component of a composite morphism in `ToBigFppfObj`. -/
theorem toBigFppfObj_comp_fiber
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {a b c : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b) (g : b ⟶ c) :
    Pseudofunctor.CoGrothendieck.Hom.fiber (f ≫ g) =
      f.fiber ≫
        (𝒳.X.toSchPseudofunctor.map f.base.left.hom.op.toLoc).toFunctor.map g.fiber ≫
          (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapComp g.base.left.hom.op.toLoc
              f.base.left.hom.op.toLoc)).inv.app c.fiber := by
  have h : ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).mapComp
        g.base.op.toLoc f.base.op.toLoc =
      𝒳.X.toSchPseudofunctor.mapComp g.base.left.hom.op.toLoc f.base.left.hom.op.toLoc := by
    apply Iso.ext
    change 𝒳.X.toSchPseudofunctor.map₂ (eqToHom rfl) ≫ _ = _
    simp
    exact Category.id_comp _
  change f.fiber ≫
      (𝒳.X.toSchPseudofunctor.map f.base.left.hom.op.toLoc).toFunctor.map g.fiber ≫
        (((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).mapComp
          g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app c.fiber = _
  rw [h]
  rfl

/-- The projection functor on the total category, with its object and arrow actions. -/
theorem toBigFppfProj_def
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    toBigFppfProj B S hS 𝒳 =
      { obj := fun a => a.base
        map := fun f => f.base } := by
  rfl

local notation:max "formula% " h:arg => (fun {a b : _} (_ : a = b) => b) h

/-- Unfolding equation for the fibre component of a composite in `ToBigFppfObj`. -/
theorem toBigFppfHom_comp_fiber
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} {a b c : ToBigFppfObj B S hS 𝒳} (f : ToBigFppfHom a b) (g : ToBigFppfHom b c) :
    (⟨f.base ≫ g.base,
      f.fiber ≫ (𝒳.X.toSchPseudofunctor.map f.base.left.hom.op.toLoc).toFunctor.map g.fiber ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp g.base.left.hom.op.toLoc
          f.base.left.hom.op.toLoc)).inv.app c.fiber⟩ : ToBigFppfHom a c) =
    @CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳)
      (inferInstanceAs (CategoryTheory.CategoryStruct (ToBigFppfObj B S hS 𝒳)))
      a b c f g := by
  refine ToBigFppfHom.ext rfl ?_
  rw [eqToHom_refl, Category.comp_id]
  exact (toBigFppfObj_comp_fiber B S hS (f := f) (g := g)).symm

/-- Unfolding equation for the fibre component of an identity in `ToBigFppfObj`. -/
theorem toBigFppfHom_id_fiber
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} (a : ToBigFppfObj B S hS 𝒳) :
    (𝟙 a : ToBigFppfHom a a).fiber =
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op a.base.left.obj)))).inv.app a.fiber :=
  toBigFppfObj_id_fiber B S hS a

/-- The structure functor of `toCatFiberedInGroupoids` sends an object to its base. -/
theorem toCatFiberedInGroupoids_p_obj_toObj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (z : (toCatFiberedInGroupoids B S hS 𝒳).val.obj) :
    ((toCatFiberedInGroupoids B S hS 𝒳).val.p).obj z =
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj z).base := by
  rfl

/-- Morphisms between `toCatFiberedInGroupoidsObj` objects in the total category are
morphisms in `ToBigFppfObj`. -/
theorem toCatFiberedInGroupoids_hom_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {a b : ToBigFppfObj B S hS 𝒳} :
    (toCatFiberedInGroupoidsObj B S hS a ⟶ toCatFiberedInGroupoidsObj B S hS b) =
      (a ⟶ b) := by
  rfl

/-- `toCatFiberedInGroupoidsObj` of the image under `toCatFiberedInGroupoidsToObj` is the
original object of the total category. -/
theorem toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (z : (toCatFiberedInGroupoids B S hS 𝒳).val.obj) :
    toCatFiberedInGroupoidsObj B S hS
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj z) = z := by
  rfl

/-- For every object `a` of `ToBigFppfObj B S hS 𝒳`, the base of `𝟙 a` is `𝟙 a.base`. -/
theorem toBigFppfObj_id_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (a : ToBigFppfObj B S hS 𝒳) :
    Pseudofunctor.CoGrothendieck.Hom.base (𝟙 a) = 𝟙 a.base := by
  rfl

/-- For composable `f : a ⟶ b` and `g : b ⟶ c` in `ToBigFppfObj B S hS 𝒳`, the base of
`f ≫ g` is `f.base ≫ g.base`. -/
theorem toBigFppfObj_comp_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {a b c : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b) (g : b ⟶ c) :
    Pseudofunctor.CoGrothendieck.Hom.base (f ≫ g) = f.base ≫ g.base := by
  rfl

/-- Every morphism between images under `toCatFiberedInGroupoidsToObj` comes from a morphism
of the total category. -/
theorem toCatFiberedInGroupoids_exists_hom_map_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {z1 z2 : (toCatFiberedInGroupoids B S hS 𝒳).val.obj}
    (f : (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj z1 ⟶
      (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj z2) :
    ∃ θ : z1 ⟶ z2, (toCatFiberedInGroupoidsToObj B S hS 𝒳).map θ = f := by
  exact ⟨f, rfl⟩
/-- The base component of an `eqToHom` morphism in `ToBigFppfObj` is the `eqToHom` of the
congruent base equality. -/
theorem toBigFppfHom_eqToHom_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} {a b : ToBigFppfObj B S hS 𝒳} (h : a = b) :
    Pseudofunctor.CoGrothendieck.Hom.base (eqToHom h) = eqToHom (congrArg (·.base) h) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The base component of the image under `toCatFiberedInGroupoidsToObj` of a morphism
lifting the identity of the base of its domain object is that identity. -/
theorem toCatFiberedInGroupoidsToObj_base_of_isHomLift
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {a b : ToBigFppfObj B S hS 𝒳}
    {θ : toCatFiberedInGroupoidsObj B S hS a ⟶ toCatFiberedInGroupoidsObj B S hS b}
    [hθ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 a.base) θ] :
    ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map θ).base =
      eqToHom (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS a)) ≫
        𝟙 a.base ≫
        eqToHom ((CategoryTheory.IsHomLift.codomain_eq
          ((toCatFiberedInGroupoids B S hS 𝒳).val.p) (𝟙 a.base) θ).symm.trans
          ((toCatFiberedInGroupoids_p_obj B S hS b).trans
            (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS b)).symm)) := by
  apply (cancel_mono (eqToHom ((toBigFppfProj_obj B S hS 𝒳
    ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS b))).symm))).mp
  apply (cancel_epi (eqToHom (toBigFppfProj_obj B S hS 𝒳
    ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS a))))).mp
  calc eqToHom (toBigFppfProj_obj B S hS 𝒳
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS a))) ≫
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map θ).base ≫
        eqToHom ((toBigFppfProj_obj B S hS 𝒳
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS b))).symm)
      = (toBigFppfProj B S hS 𝒳).map ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map θ) :=
        (toBigFppfProj_map B S hS 𝒳 _).symm
    _ = (toCatFiberedInGroupoids B S hS 𝒳).val.p.map θ := rfl
    _ = eqToHom (CategoryTheory.IsHomLift.domain_eq
          ((toCatFiberedInGroupoids B S hS 𝒳).val.p) (𝟙 a.base) θ) ≫ 𝟙 a.base ≫
        eqToHom (CategoryTheory.IsHomLift.codomain_eq
          ((toCatFiberedInGroupoids B S hS 𝒳).val.p) (𝟙 a.base) θ).symm :=
        CategoryTheory.IsHomLift.fac' _ _ θ
    _ = eqToHom (toBigFppfProj_obj B S hS 𝒳
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS a))) ≫
        (eqToHom (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS a)) ≫
          𝟙 a.base ≫
          eqToHom ((CategoryTheory.IsHomLift.codomain_eq
            ((toCatFiberedInGroupoids B S hS 𝒳).val.p) (𝟙 a.base) θ).symm.trans
            ((toCatFiberedInGroupoids_p_obj B S hS b).trans
              (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS b)).symm))) ≫
        eqToHom ((toBigFppfProj_obj B S hS 𝒳
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (toCatFiberedInGroupoidsObj B S hS b))).symm) := by
      simp

/-- The bridge object is the based total category equipped with its groupoid fibration. -/
theorem toCatFiberedInGroupoids_def
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    toCatFiberedInGroupoids B S hS 𝒳 =
      Stacks.CategoryTheory.CatFiberedInGroupoids.mk
        { obj := ToBigFppfObj B S hS 𝒳
          p := formula% (toBigFppfProj_def B S hS 𝒳) }
        (by exact toBigFppfProj_isFiberedInGroupoids B S hS 𝒳) := by
  rfl

/-- Two objects of `toCatFiberedInGroupoids B S hS 𝒳` over the same site object `T`, given by
objects `x`, `y` of the fibre of `𝒳` over the scheme of `T`, are joined by an arrow lying over the
identity of `T` exactly when `x` and `y` are isomorphic in that fibre. -/
theorem toCatFiberedInGroupoids_exists_isHomLift_id_iff
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (x y : 𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T.left.obj)))
    (hx : 𝒳.str x = T.hom.hom) (hy : 𝒳.str y = T.hom.hom) :
    (∃ φ : toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶ toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩,
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 T) φ) ↔
      Nonempty (x ≅ y) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have := hφ
    cases φ with
    | mk b fib =>
      have hb : b = 𝟙 T := by
        have h := IsHomLift.fac' (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T)
          (show toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
            toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ from ⟨b, fib⟩)
        have hd : IsHomLift.domain_eq (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T)
            (show toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
              toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ from ⟨b, fib⟩) = rfl := rfl
        have hc : IsHomLift.codomain_eq (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T)
            (show toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
              toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ from ⟨b, fib⟩) = rfl := rfl
        rw [hd, hc] at h
        simp only [Category.id_comp] at h
        exact h
      subst hb
      have : IsGroupoid
          (𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T.left.obj))) :=
        𝒳.X.isGroupoid T.left.obj
      let θ : x ⟶ y := fib ≫ (Cat.Hom.toNatIso
        (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).hom.app y
      have : IsIso θ := IsGroupoid.all_isIso θ
      exact ⟨asIso θ⟩
  · rintro ⟨i⟩
    refine ⟨show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
      ⟨𝟙 T, i.hom ≫ (Cat.Hom.toNatIso
        (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩, ?_⟩
    refine IsHomLift.of_fac' (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T) _ rfl rfl ?_
    simp only [Category.id_comp]
    rfl

/-- The underlying functor of `toCatFiberedInGroupoids_mkHom` is heterogeneously equal
to the given functor. -/
theorem toCatFiberedInGroupoids_mkHom_hom_toFunctor_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (F : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴)
    (hw : F ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳) :
    HEq (toCatFiberedInGroupoids_mkHom B S hS F hw).hom.toFunctor F :=
  HEq.rfl

/-- Unfolding equation for the structure functor of `toCatFiberedInGroupoids` on a
morphism between objects in the image of `toCatFiberedInGroupoidsObj`: it is the base
component of the morphism (read in `ToBigFppfObj` via
`toCatFiberedInGroupoids_hom_eq`), conjugated by the canonical object equalities. -/
theorem toCatFiberedInGroupoids_val_p_map
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {a b : ToBigFppfObj B S hS 𝒳}
    (θ : toCatFiberedInGroupoidsObj B S hS a ⟶ toCatFiberedInGroupoidsObj B S hS b) :
    ((toCatFiberedInGroupoids B S hS 𝒳).val.p).map θ =
      eqToHom (toCatFiberedInGroupoids_p_obj B S hS a) ≫
        (toCatFiberedInGroupoids_hom_eq B S hS ▸ θ).base ≫
        eqToHom (toCatFiberedInGroupoids_p_obj B S hS b).symm := by
  change (toCatFiberedInGroupoids_hom_eq B S hS ▸ θ).base =
    eqToHom (rfl : a.base = a.base) ≫ (toCatFiberedInGroupoids_hom_eq B S hS ▸ θ).base ≫
      eqToHom (rfl : b.base = b.base)
  simp

/-- Unfolding equation for the base component of the image of a morphism under
`toCatFiberedInGroupoidsToObj`: it is the image of the morphism under the structure
functor, conjugated by the canonical object equalities. -/
theorem toCatFiberedInGroupoidsToObj_map_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {a b : (toCatFiberedInGroupoids B S hS 𝒳).val.obj} (α : a ⟶ b) :
    ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map α).base =
      eqToHom (toCatFiberedInGroupoids_p_obj_toObj B S hS a).symm ≫
        ((toCatFiberedInGroupoids B S hS 𝒳).val.p).map α ≫
        eqToHom (toCatFiberedInGroupoids_p_obj_toObj B S hS b) := by
  change α.base = eqToHom (congrArg (·.base) (rfl : a = a)) ≫ α.base ≫
    eqToHom (congrArg (·.base) (rfl : b = b))
  simp

/-- The fibre component of `toCatFiberedInGroupoidsToObj` at an object in the image of
`toCatFiberedInGroupoidsObj` is heterogeneously equal to the fibre component of the
original object. -/
theorem toCatFiberedInGroupoidsToObj_obj_fiber_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    (a : ToBigFppfObj B S hS 𝒳) :
    HEq ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj
      (toCatFiberedInGroupoidsObj B S hS a)).fiber a.fiber := HEq.rfl

end HodgeAtoms.Stack.StacksBridge
