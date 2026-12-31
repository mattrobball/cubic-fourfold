module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

variable {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
  {P : MorphismProperty AlgSpace.{u}}

/-- The category of charts inherits its identity and composition from the full subcategory. -/
instance instCategory : Category (SimplicialSpaceEtaleSite X P) :=
  ObjectProperty.FullSubcategory.category _

/-- The chart's indexing object, domain and structure map, as an object of the comma category. -/
def obj (U : SimplicialSpaceEtaleSite X P) : Comma (𝟭 AlgSpace.{u}) X :=
  ObjectProperty.FullSubcategory.obj U

/-- Construct a chart from a comma object whose structure map has the specified property. -/
def mk (U : Comma (𝟭 AlgSpace.{u}) X) (h : P U.hom) : SimplicialSpaceEtaleSite X P :=
  ⟨U, h⟩

/-- The structure map of a chart has the specified property. -/
theorem property (U : SimplicialSpaceEtaleSite X P) : P (obj U).hom :=
  ObjectProperty.FullSubcategory.property U

@[simp]
theorem obj_mk (U : Comma (𝟭 AlgSpace.{u}) X) (h : P U.hom) : obj (mk U h) = U := by
  unfold obj mk
  rfl

@[simp]
theorem mk_obj (U : SimplicialSpaceEtaleSite X P) : mk (obj U) (property U) = U := by
  unfold mk obj
  rfl

/-- The commuting square underlying a morphism of charts. -/
def hom {U V : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) : obj U ⟶ obj V :=
  InducedCategory.Hom.hom f

/-- Lift a comma morphism between the underlying comma objects to a chart morphism. -/
def homMk {U V : SimplicialSpaceEtaleSite X P} (f : obj U ⟶ obj V) : U ⟶ V :=
  ObjectProperty.homMk f

@[simp]
theorem hom_homMk {U V : SimplicialSpaceEtaleSite X P} (f : obj U ⟶ obj V) :
    hom (homMk f) = f := by
  unfold hom homMk
  rfl

@[simp]
theorem homMk_hom {U V : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) :
    homMk (hom f) = f := by
  unfold hom homMk
  rfl

/-- The underlying comma morphism of a composite of chart morphisms is the composite
of the underlying comma morphisms. -/
theorem hom_comp {U V W : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) (g : V ⟶ W) :
    hom (f ≫ g) = hom f ≫ hom g := by
  unfold hom
  rfl

/-- The underlying comma object of a chart is its object in the full subcategory. -/
theorem obj_eq (U : SimplicialSpaceEtaleSite X P) :
    obj U = ObjectProperty.FullSubcategory.obj U := by
  rfl

/-- A chart morphism is invertible on the indexing object exactly when its underlying
morphism in the full subcategory of the comma category is. -/
theorem isIso_hom_right_iff {U V : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) :
    IsIso (hom f).right ↔ IsIso f.hom.right :=
  Iff.rfl

/-- The indexing component of a composite of chart morphisms is the composite of the
indexing components. -/
theorem hom_right_comp {U V W : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) (g : V ⟶ W) :
    (hom (f ≫ g)).right = (hom f).right ≫ (hom g).right := by
  rw [hom_comp]
  rfl

/-- The left component of a chart built by `mk` is the left component used to build it. -/
theorem obj_left_mk (U : Comma (𝟭 AlgSpace.{u}) X) (h : P U.hom) :
    (obj (mk U h)).left = U.left := by
  rw [obj_mk]

/-- The domain-map component of a lifted comma morphism, transported along the
identification of the underlying comma objects, is the domain-map component of the
comma morphism. -/
theorem iota_map_homMk_left {U V : SimplicialSpaceEtaleSite X P} (f : obj U ⟶ obj V) :
    ((ObjectProperty.ι _).map (homMk f)).left =
      (eqToHom (obj_eq U).symm ≫ f ≫ eqToHom (obj_eq V)).left := by
  have h : (ObjectProperty.ι _).map (homMk f) =
      eqToHom (obj_eq U).symm ≫ f ≫ eqToHom (obj_eq V) := by
    rw [ObjectProperty.ι_map]
    show hom (homMk f) = _
    rw [hom_homMk, show eqToHom (obj_eq U).symm = 𝟙 (obj U) from eqToHom_refl _ _,
      show eqToHom (obj_eq V) = 𝟙 (obj V) from eqToHom_refl _ _]
    exact (CategoryTheory.Category.id_comp f).symm.trans
      (congrArg (𝟙 (obj U) ≫ ·) (CategoryTheory.Category.comp_id f).symm)
  exact congrArg (fun q => q.left) h

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
