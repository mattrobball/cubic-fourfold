module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.move_laws
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_sections
import HodgeAtoms.Nodes.def.stack_layer.trivial_torsor_functor
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (cartesianLift)
open scoped Bicategory MonObj
open HodgeAtoms.Stack
namespace HodgeAtoms
universe u w
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
  {A : FrameTransportSystem.{u,w} F} {G : Grp (Over S)} {D : FrameBasisAction A G.X}
  {R : FrameTotalTransport A D} {T : Grp (Over S)} {act : StrictSliceGroupAction T F}

/-- A coherent action on a functor to the total category of torsors, by isomorphisms vertical over the test schemes. -/
structure FrameTorsorLinearization (act : StrictSliceGroupAction T F)
    (G : Grp (Over S)) (L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) where
  iso : ∀ (x : F.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)),
    L.obj x ≅ L.obj (act.totalObj x g)
  base : ∀ x g, ∃ h, (iso x g).hom.base = eqToHom h
  natural : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) {g : (yonedaGrp.obj T).obj (op x.base)}
    {h : (yonedaGrp.obj T).obj (op y.base)} (e : (yonedaGrp.obj T).map f.base.op h = g),
    L.map f ≫ (iso y h).hom = (iso x g).hom ≫ L.map (act.totalMap f e)
  unit : ∀ x, HEq (iso x 1).hom (𝟙 (L.obj x))
  mul : ∀ x g h, HEq ((iso x h).hom ≫ (iso (act.totalObj x h) g).hom) (iso x (g * h)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The functor classifying a linearized frame system admits a coherent action on its torsors and still identifies frames naturally with sections. -/
theorem frameTotalLinearizedClassifier (W : FrameTotalLinearization R act)
    (Q : ∀ x : F.CoGrothendieck, QuotientStackObj G.X (Over.mk (𝟙 S)) x.base)
    (τ : ∀ x, A.Fr (Q x).E ((F.map (Q x).π.op.toLoc).toFunctor.obj x.fiber))
    (X : ∀ x, FrameTotalCoordinates R x (Q x).π (τ x)) :
    ∃ L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck,
      Nonempty (FrameTorsorLinearization act G L) ∧
      ∃ h : ∀ x, (L.obj x).base = x.base,
      (∀ {x y : F.CoGrothendieck} (f : x ⟶ y), (L.map f).base ≫ eqToHom (h y) = eqToHom (h x) ≫ f.base) ∧
      ∃ s : ∀ x : F.CoGrothendieck, A.Fr x.base x.fiber → (x.base ⟶ ((torsorTotalSpace G).obj (L.obj x)).X),
        (∀ x v, s x v ≫ (L.obj x).fiber.π = eqToHom (h x).symm) ∧
        (∀ x l, l ≫ (L.obj x).fiber.π = eqToHom (h x).symm → ∃! v, s x v = l) ∧
        ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) v, s x (R.res f v) ≫ ((torsorTotalSpace G).map (L.map f)).hom =
          f.base ≫ s y v := by
  obtain ⟨m,hid,hc,hm⟩ := frameTorsorTotalMaps G R Q τ X
  let L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
    { obj := fun x => ⟨x.base, Q x⟩
      map := m
      map_id := hid
      map_comp := hc }
  obtain ⟨u, hp, he, hn, ho, hu⟩ := frameMoveLaws W Q τ X
  choose i ib it using fun (x : F.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)) =>
    (frameTorsorTotalArrow G (x := L.obj x) (y := L.obj (act.totalObj x g))
      (𝟙 x.base) (u x g) (by rw [hp]; exact (Category.comp_id _).symm) (he x g)).exists
  have hi (x : F.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)) : IsIso (i x g) := by
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    · rw [ib]
      infer_instance
    · have : IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨op (L.obj x).base⟩) :=
        inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) (L.obj x).base))
      exact IsGroupoid.all_isIso _
  have det {x y z : F.CoGrothendieck} (e : y = z) (f : L.obj x ⟶ L.obj y) (b : L.obj x ⟶ L.obj z)
      (hb : HEq f.base b.base)
      (ht : HEq ((torsorTotalSpace G).map f).hom ((torsorTotalSpace G).map b).hom) : HEq f b := by
    subst z
    exact heq_of_eq (torsorTotal_hom_ext G f b (eq_of_heq hb) (eq_of_heq ht))
  refine ⟨L, ⟨⟨fun x g => asIso (i x g), fun x g => ⟨rfl, ib x g⟩, ?_, ?_, ?_⟩⟩,
    fun x => rfl, ?_, fun x v => (X x).point (𝟙 x) v, ?_, ?_, ?_⟩
  · intro x y f g h e
    change m f ≫ i y h = i x g ≫ m (act.totalMap f e)
    apply torsorTotal_hom_ext G
    · change (m f).base ≫ (i y h).base = (i x g).base ≫ (m (act.totalMap f e)).base
      erw [(hm f).1, ib, ib, (hm _).1, Category.comp_id]
    · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      change ((torsorTotalSpace G).map (m f)).hom ≫ ((torsorTotalSpace G).map (i y h)).hom =
        ((torsorTotalSpace G).map (i x g)).hom ≫ ((torsorTotalSpace G).map (m (act.totalMap f e))).hom
      erw [(hm f).2, it, it, (hm _).2]
      exact hn f e
  · intro x
    refine det (frameTotalActionObjects act x).1 (i x 1) (𝟙 (L.obj x)) (heq_of_eq (ib x 1)) ?_
    rw [it, CategoryTheory.Functor.map_id]
    exact ho x
  · intro x g h
    refine det ((frameTotalActionObjects act x).2 g h) (i x h ≫ i (act.totalObj x h) g) (i x (g * h)) ?_ ?_
    · change HEq ((i x h).base ≫ (i (act.totalObj x h) g).base) (i x (g * h)).base
      erw [ib, ib, ib, Category.id_comp]
      exact HEq.rfl
    · rw [CategoryTheory.Functor.map_comp, it]
      change HEq (((torsorTotalSpace G).map (i x h)).hom ≫
        ((torsorTotalSpace G).map (i (act.totalObj x h) g)).hom) (u x (g * h))
      erw [it, it]
      exact hu x g h
  · intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (hm f).1
  · intro x v
    obtain ⟨k,hk,ha,-⟩ := (X x).factor (𝟙 x) v
    change (X x).point (𝟙 x) v ≫ (Q x).π = 𝟙 _
    rw [← hk]
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base ha
  · intro x l hl
    exact frameTotalSections R x (X x) (𝟙 x) l hl
  · intro x y f v
    have e := (frameTotalMorphism (X x) (X y) f).2 x (𝟙 x) (R.res f v)
    have k := (X y).pull f (𝟙 y) v
    rw [Category.id_comp] at e
    rw [Category.comp_id] at k
    exact (congrArg ((X x).point (𝟙 x) (R.res f v) ≫ ·) (hm f).2).trans (e.trans k)

end HodgeAtoms
