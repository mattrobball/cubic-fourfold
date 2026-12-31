module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

variable {B : Scheme.{u}} {Y : Over B} {n : ℕ}

/-- A map between the source curves of two marked maps that covers a map of bases by a
cartesian square and respects the markings and the maps to the target. -/
@[ext]
structure MarkedCartesianMap {S T : Over B} (a : S ⟶ T) (y : MarkedMapObject Y.hom S.hom n)
    (x : MarkedMapObject Y.hom T.hom n) where
  /-- The map of source curves. -/
  hom : y.of.obj.curve.total ⟶ x.of.obj.curve.total
  /-- The square of curves over bases is cartesian. -/
  square : IsPullback hom y.of.obj.curve.toBase x.of.obj.curve.toBase a.left
  /-- The markings are respected. -/
  marking : ∀ i : Fin n, y.of.obj.curve.marking i ≫ hom = a.left ≫ x.of.obj.curve.marking i
  /-- The maps to the target are respected. -/
  target : hom ≫ (x.of.obj.map ≫ pullback.fst _ _) = y.of.obj.map ≫ pullback.fst _ _

namespace MarkedCartesianMap

/-- The identity of a marked map. -/
def id {S : Over B} (y : MarkedMapObject Y.hom S.hom n) : MarkedCartesianMap (𝟙 S) y y where
  hom := 𝟙 _
  square := IsPullback.id_horiz _
  marking _ := (Category.comp_id _).trans (Category.id_comp _).symm
  target := Category.id_comp _

/-- The curve map of the identity is the identity. -/
theorem id_hom {S : Over B} (y : MarkedMapObject Y.hom S.hom n) : (id y).hom = 𝟙 _ := (rfl)

/-- The composite of two cartesian maps of marked maps. -/
def comp {R S T : Over B} {a₁ : R ⟶ S} {a₂ : S ⟶ T} {z : MarkedMapObject Y.hom R.hom n}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c₁ : MarkedCartesianMap a₁ z y) (c₂ : MarkedCartesianMap a₂ y x) :
    MarkedCartesianMap (a₁ ≫ a₂) z x where
  hom := c₁.hom ≫ c₂.hom
  square := c₁.square.paste_horiz c₂.square
  marking i := by
    rw [← Category.assoc, c₁.marking i, Category.assoc, c₂.marking i]
    exact (Category.assoc _ _ _).symm
  target := by rw [Category.assoc, c₂.target, c₁.target]

/-- The curve map of a composite is the composite of the curve maps. -/
theorem comp_hom {R S T : Over B} {a₁ : R ⟶ S} {a₂ : S ⟶ T} {z : MarkedMapObject Y.hom R.hom n}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c₁ : MarkedCartesianMap a₁ z y) (c₂ : MarkedCartesianMap a₂ y x) :
    (c₁.comp c₂).hom = c₁.hom ≫ c₂.hom := (rfl)

/-- A morphism of marked maps over one base, read backwards on the source curves. -/
def ofHom {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    MarkedCartesianMap (𝟙 T) X' X where
  hom := f.iso.inv.hom.curve.hom
  square := by
    have : IsIso f.iso.inv.hom.curve.hom :=
      ⟨f.iso.hom.hom.curve.hom, MarkedMapPrestack.curve_inv_hom f,
        MarkedMapPrestack.curve_hom_inv f⟩
    exact IsPullback.of_horiz_isIso
      ⟨f.iso.inv.hom.curve.hom_comp_toBase.trans (Category.comp_id _).symm⟩
  marking i := (f.iso.inv.hom.curve.marking_comp_hom i).trans (Category.id_comp _).symm
  target := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pullback.fst _ _) f.iso.inv.hom.hom_comp_map)

/-- The curve map read off from a morphism of marked maps. -/
theorem ofHom_hom {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    (ofHom f).hom = f.iso.inv.hom.curve.hom := (rfl)

end MarkedCartesianMap

variable (Y n)

/-- A module on the base of every marked map to `Y`, with base change maps along cartesian maps
of marked maps that respect identities and composition. -/
structure MarkedModuleSystem where
  /-- The module on the base. -/
  obj : ∀ (S : Over B), MarkedMapObject Y.hom S.hom n → S.left.Modules
  /-- The base change map. -/
  map : ∀ {S T : Over B} {a : S ⟶ T} {y : MarkedMapObject Y.hom S.hom n}
    {x : MarkedMapObject Y.hom T.hom n}, MarkedCartesianMap a y x →
      ((Scheme.Modules.pullback a.left).obj (obj T x) ⟶ obj S y)
  /-- Base change along the identity. -/
  map_id : ∀ {S : Over B} (y : MarkedMapObject Y.hom S.hom n),
    map (MarkedCartesianMap.id y) = (pullbackId S.left).hom.app (obj S y)
  /-- Base change along a composite. -/
  map_comp : ∀ {R S T : Over B} {a₁ : R ⟶ S} {a₂ : S ⟶ T} {z : MarkedMapObject Y.hom R.hom n}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c₁ : MarkedCartesianMap a₁ z y) (c₂ : MarkedCartesianMap a₂ y x),
    map (c₁.comp c₂) = (pullbackComp a₁.left a₂.left).inv.app (obj T x) ≫
      (Scheme.Modules.pullback a₁.left).map (map c₂) ≫ map c₁

variable {Y n}

namespace MarkedModuleSystem
variable (M : MarkedModuleSystem Y n)

/-- Base change maps along equal maps of bases and equal curve maps agree. -/
theorem map_eqToHom {S T : Over B} {a a' : S ⟶ T} (h : a' = a) {y : MarkedMapObject Y.hom S.hom n}
    {x : MarkedMapObject Y.hom T.hom n} (c' : MarkedCartesianMap a' y x)
    (c : MarkedCartesianMap a y x) (hc : c'.hom = c.hom) :
    M.map c' = eqToHom (by rw [h]) ≫ M.map c := by
  subst h
  rw [show c' = c from MarkedCartesianMap.ext hc, eqToHom_refl, Category.id_comp]

/-- The map between the modules of two isomorphic marked maps over one base. -/
def transport {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    M.obj T X ⟶ M.obj T X' :=
  (pullbackId T.left).inv.app (M.obj T X) ≫
    M.map (a := 𝟙 T) (y := X') (x := X) (MarkedCartesianMap.ofHom f)

/-- The transport is base change over the identity of the base. -/
theorem transport_eq {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    M.transport f = (pullbackId T.left).inv.app (M.obj T X) ≫
      M.map (a := 𝟙 T) (y := X') (x := X) (MarkedCartesianMap.ofHom f) := (rfl)

/-- Base change followed by a transport over the source base is base change. -/
theorem map_transport {S T : Over B} {a : T ⟶ S} {w w' : MarkedMapObject Y.hom T.hom n}
    {v : MarkedMapObject Y.hom S.hom n} (f : w ⟶ w') (c : MarkedCartesianMap a w v)
    (c' : MarkedCartesianMap a w' v) (h : c'.hom = f.iso.inv.hom.curve.hom ≫ c.hom) :
    M.map c ≫ M.transport f = M.map c' := by
  have C := M.map_comp (MarkedCartesianMap.ofHom f) c
  rw [M.map_eqToHom (Category.id_comp a) _ c'
    ((MarkedCartesianMap.comp_hom _ _).trans
      ((congrArg (· ≫ c.hom) (MarkedCartesianMap.ofHom_hom f)).trans h.symm))] at C
  have nat := (pullbackId T.left).inv.naturality (M.map c)
  simp only [Functor.id_map] at nat
  rw [transport_eq, ← Category.assoc, nat, Category.assoc]
  have ru := Scheme.Modules.pseudofunctor_right_unitality_app a.left (M.obj S v)
  have ru' : (pullbackId T.left).inv.app ((Scheme.Modules.pullback a.left).obj (M.obj S v)) =
      eqToHom (by simp) ≫ (pullbackComp (𝟙 T.left) a.left).inv.app (M.obj S v) := by
    rw [← cancel_mono ((pullbackId T.left).hom.app
      ((Scheme.Modules.pullback a.left).obj (M.obj S v)))]
    rw [Iso.inv_hom_id_app, Category.assoc]
    erw [ru]
    rfl
  erw [ru']
  rw [Category.assoc]
  erw [← C]
  have cancel : ∀ {P Q R : T.left.Modules} (e : P = Q) (e' : Q = P) (m : P ⟶ R),
      eqToHom e ≫ eqToHom e' ≫ m = m := by
    rintro P Q R rfl _ m
    simp
  exact cancel _ (congrArg (fun k : T ⟶ S => (Scheme.Modules.pullback k.left).obj (M.obj S v))
    (Category.id_comp a).symm) _

/-- The pullback of a transport over the target base followed by base change is base change. -/
theorem transport_map {S T : Over B} {a : T ⟶ S} {z : MarkedMapObject Y.hom T.hom n}
    {v v' : MarkedMapObject Y.hom S.hom n} (g : v ⟶ v') (c' : MarkedCartesianMap a z v')
    (c : MarkedCartesianMap a z v) (h : c.hom = c'.hom ≫ g.iso.inv.hom.curve.hom) :
    (Scheme.Modules.pullback a.left).map (M.transport g) ≫ M.map c' = M.map c := by
  have C := M.map_comp c' (MarkedCartesianMap.ofHom g)
  rw [M.map_eqToHom (Category.comp_id a) _ c
    ((MarkedCartesianMap.comp_hom _ _).trans
      ((congrArg (c'.hom ≫ ·) (MarkedCartesianMap.ofHom_hom g)).trans h.symm))] at C
  have lu := Scheme.Modules.pseudofunctor_left_unitality_app a.left (M.obj S v)
  have lu' : (pullbackComp a.left (𝟙 S.left)).inv.app (M.obj S v) =
      eqToHom (by simp) ≫ (Scheme.Modules.pullback a.left).map
        ((pullbackId S.left).inv.app (M.obj S v)) := by
    rw [← cancel_mono ((Scheme.Modules.pullback a.left).map
      ((pullbackId S.left).hom.app (M.obj S v)))]
    erw [lu]
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  erw [lu'] at C
  rw [Category.assoc] at C
  have C' := (cancel_epi (eqToHom _)).1 C
  rw [transport_eq, Functor.map_comp, Category.assoc]
  exact C'.symm

/-- The transport along the identity is the identity. -/
theorem transport_id {T : Over B} (X : MarkedMapObject Y.hom T.hom n) :
    M.transport (𝟙 X) = 𝟙 _ := by
  have h : MarkedCartesianMap.ofHom (𝟙 X) = MarkedCartesianMap.id X := MarkedCartesianMap.ext
    ((MarkedCartesianMap.ofHom_hom _).trans (MarkedCartesianMap.id_hom X).symm)
  rw [transport_eq, h, M.map_id]
  exact Iso.inv_hom_id_app _ _

/-- The transport respects composition. -/
theorem transport_comp {T : Over B} {X X' X'' : MarkedMapObject Y.hom T.hom n}
    (f : X ⟶ X') (g : X' ⟶ X'') :
    M.transport (f ≫ g) = M.transport f ≫ M.transport g := by
  have h := M.map_transport g (MarkedCartesianMap.ofHom f) (MarkedCartesianMap.ofHom (f ≫ g))
    (by rw [MarkedCartesianMap.ofHom_hom, MarkedCartesianMap.ofHom_hom]; rfl)
  rw [transport_eq, ← h, ← Category.assoc, ← transport_eq]

/-- The transport as an isomorphism. -/
def transportIso {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    M.obj T X ≅ M.obj T X' where
  hom := M.transport f
  inv := M.transport (Groupoid.inv f)
  hom_inv_id := by rw [← transport_comp, Groupoid.comp_inv, transport_id]
  inv_hom_id := by rw [← transport_comp, Groupoid.inv_comp, transport_id]

/-- The isomorphism underlying a transport. -/
theorem transportIso_hom {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    (M.transportIso f).hom = M.transport f := (rfl)

/-- Base change commutes with transports on the two sides. -/
theorem transport_naturality {S T : Over B} {a : T ⟶ S} {w w' : MarkedMapObject Y.hom T.hom n}
    {v v' : MarkedMapObject Y.hom S.hom n} (g : v ⟶ v') (κ : w ⟶ w')
    (c : MarkedCartesianMap a w v) (c' : MarkedCartesianMap a w' v')
    (h : κ.iso.inv.hom.curve.hom ≫ c.hom = c'.hom ≫ g.iso.inv.hom.curve.hom) :
    (Scheme.Modules.pullback a.left).map (M.transport g) ≫ M.map c' =
      M.map c ≫ M.transport κ := by
  let e := c'.comp (MarkedCartesianMap.ofHom g)
  have he : e.hom = c'.hom ≫ g.iso.inv.hom.curve.hom :=
    (MarkedCartesianMap.comp_hom _ _).trans
      (congrArg (c'.hom ≫ ·) (MarkedCartesianMap.ofHom_hom g))
  let k : MarkedCartesianMap a w' v :=
    ⟨e.hom, by simpa using e.square, by simpa using e.marking, e.target⟩
  exact (M.transport_map g c' k he).trans (M.map_transport κ c k (he.trans h.symm)).symm

/-- Base change along a composite is the composite of the base changes, up to the transport
identifying two marked maps over the source. -/
theorem map_map_transport {R S T : Over B} {a : S ⟶ T} {b : R ⟶ S}
    {x₃ x₂ : MarkedMapObject Y.hom R.hom n} {x₁ : MarkedMapObject Y.hom S.hom n}
    {x : MarkedMapObject Y.hom T.hom n} (c₁ : MarkedCartesianMap b x₂ x₁)
    (c₂ : MarkedCartesianMap a x₁ x) (c₃ : MarkedCartesianMap (b ≫ a) x₃ x) (κ : x₂ ⟶ x₃)
    (h : κ.iso.inv.hom.curve.hom ≫ c₁.hom ≫ c₂.hom = c₃.hom) :
    (Scheme.Modules.pullback b.left).map (M.map c₂) ≫ M.map c₁ ≫ M.transport κ =
      (pullbackComp b.left a.left).hom.app (M.obj T x) ≫
        M.map (a := b ≫ a) (y := x₃) (x := x) c₃ := by
  have h₁ := M.map_transport κ (c₁.comp c₂) c₃
    (h.symm.trans (congrArg (_ ≫ ·) (MarkedCartesianMap.comp_hom c₁ c₂).symm))
  let i := (pullbackComp b.left a.left).app (M.obj T x)
  let φ := (Scheme.Modules.pullback b.left).map (M.map c₂) ≫ M.map c₁
  have h₂ : M.map (c₁.comp c₂) = i.inv ≫ φ := M.map_comp c₁ c₂
  rw [← h₁, h₂]
  exact (Category.assoc _ _ _).symm.trans ((i.hom_inv_id_assoc (φ ≫ M.transport κ)).symm.trans
    (congrArg (i.hom ≫ ·) (Category.assoc i.inv φ (M.transport κ)).symm))

end MarkedModuleSystem
end HodgeAtoms.Stack
