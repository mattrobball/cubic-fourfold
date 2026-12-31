module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_torsors

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (cartesianLift domainCartesianLift forget)
open scoped Bicategory MonObj
open HodgeAtoms.Stack
namespace HodgeAtoms
universe u w
variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
  {A : FrameTransportSystem.{u,w} F} {G : Over S} [GrpObj G] {D : FrameBasisAction A G}
  (R : FrameTotalTransport A D)

set_option backward.isDefEq.respectTransparency false in
/-- A rigid universal frame makes the presheaf of frames on the total category representable by its underlying object. -/
theorem frameTotalUniversal (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (u : F.CoGrothendieck) (φ : A.Fr u.base u.fiber)
    (univ : ∀ T Y (v : A.Fr T Y), ∃! p : T ⟶ u.base,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u.fiber ⟶ Y, A.push f (A.pull p φ) = v)
    (rigid : ∀ T Y (p : T ⟶ u.base) (f g : (F.map p.op.toLoc).toFunctor.obj u.fiber ⟶ Y),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (x : F.CoGrothendieck) (v : A.Fr x.base x.fiber) : ∃! a : x ⟶ u, R.res a φ = v := by
  have := hG (op x.base)
  obtain ⟨p, ⟨f, hf⟩, hp⟩ := univ x.base x.fiber v
  let a : x ⟶ u := ⟨p, inv f⟩
  have key (b : x ⟶ u) : A.push (inv b.fiber) (A.pull b.base φ) = R.res b φ := by
    rw [← R.spec b φ, ← A.push_comp, IsIso.hom_inv_id, A.push_id]
  refine ⟨a, ?_, ?_⟩
  · change R.res a φ = v
    rw [← key a]
    change A.push (inv (inv f)) (A.pull p φ) = v
    rwa [IsIso.inv_inv]
  · intro b hb
    have he := (key b).trans hb
    have e := hp b.base ⟨_,he⟩
    obtain ⟨q,g⟩ := b
    change q = p at e
    subst q
    have hh : inv g = f := rigid _ _ p _ _ (he.trans hf.symm)
    have hg := congrArg (fun j => inv j) hh
    rw [IsIso.inv_inv] at hg
    subst g
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Over any test arrow into an object of the total category, each point of its representing torsor above the base arrow is the coordinate of a unique frame on the source. -/
theorem frameTotalSections (x : F.CoGrothendieck) {E : Over S} [ModObj G E]
    {π : E ⟶ x.base} {τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj x.fiber)}
    (X : FrameTotalCoordinates R x π τ)
    {z : F.CoGrothendieck} (a : z ⟶ x) (l : z.base ⟶ E) (h : l ≫ π = a.base) :
    ∃! v, X.point a v = l := by
  let p := forget F
  have hc := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift (F := F) x.fiber π
  have hl : CategoryTheory.Functor.IsHomLift p (l ≫ π) a := by
    rw [h]
    exact IsHomLift.map p a
  obtain ⟨k, ⟨hk, ha⟩, hu⟩ :=
    CategoryTheory.Functor.IsStronglyCartesian.universal_property' (p := p)
      (φ := cartesianLift x.fiber π) π l a
  have hb : k.base = l := by
    have e := IsHomLift.fac' p l k
    change k.base = (𝟙 z.base) ≫ l ≫ 𝟙 E at e
    simpa using e
  refine ⟨R.res k τ, ?_, ?_⟩
  · change X.point a (R.res k τ) = l
    rw [← ha, X.pull, X.self, Category.comp_id, hb]
  · intro v hv
    obtain ⟨j, hj, he, hτ⟩ := X.factor a v
    have hlj : CategoryTheory.Functor.IsHomLift p l j := by
      rw [← hv, ← hj]
      exact IsHomLift.map p j
    exact hτ.symm.trans (congrArg (fun i => R.res i τ) (hu j ⟨hlj,he⟩))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Total frame coordinates produce a classifying functor over the base with a pointwise bijection between frames and torsor sections, natural under every arrow of the total category. -/
theorem frameTotalClassification (H : Grp (Over S))
    {B : FrameBasisAction A H.X} (P : FrameTotalTransport A B)
    (Q : ∀ x : F.CoGrothendieck, QuotientStackObj H.X (Over.mk (𝟙 S)) x.base)
    (τ : ∀ x, A.Fr (Q x).E ((F.map (Q x).π.op.toLoc).toFunctor.obj x.fiber))
    (X : ∀ x, FrameTotalCoordinates P x (Q x).π (τ x)) :
    ∃ L : F.CoGrothendieck ⥤ (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck,
      ∃ h : ∀ x, (L.obj x).base = x.base,
      (∀ {x y : F.CoGrothendieck} (f : x ⟶ y), (L.map f).base ≫ eqToHom (h y) = eqToHom (h x) ≫ f.base) ∧
      ∃ s : ∀ x : F.CoGrothendieck, A.Fr x.base x.fiber → (x.base ⟶ ((torsorTotalSpace H).obj (L.obj x)).X),
        (∀ x v, s x v ≫ (L.obj x).fiber.π = eqToHom (h x).symm) ∧
        (∀ x l, l ≫ (L.obj x).fiber.π = eqToHom (h x).symm → ∃! v, s x v = l) ∧
        ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) v, s x (P.res f v) ≫ ((torsorTotalSpace H).map (L.map f)).hom =
          f.base ≫ s y v := by
  obtain ⟨m, hid, hc, hm⟩ := frameTorsorTotalMaps H P Q τ X
  let L : F.CoGrothendieck ⥤ (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck :=
    { obj := fun x => ⟨x.base, Q x⟩
      map := m
      map_id := hid
      map_comp := hc }
  refine ⟨L, fun x => rfl, ?_, fun x v => (X x).point (𝟙 x) v, ?_, ?_, ?_⟩
  · intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (hm f).1
  · intro x v
    obtain ⟨k,hk,ha,-⟩ := (X x).factor (𝟙 x) v
    change (X x).point (𝟙 x) v ≫ (Q x).π = 𝟙 _
    rw [← hk]
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base ha
  · intro x l hl
    exact frameTotalSections P x (X x) (𝟙 x) l hl
  · intro x y f v
    have e := (frameTotalMorphism (X x) (X y) f).2 x (𝟙 x) (P.res f v)
    have k := (X y).pull f (𝟙 y) v
    rw [Category.id_comp] at e
    rw [Category.comp_id] at k
    exact (congrArg ((X x).point (𝟙 x) (P.res f v) ≫ ·) (hm f).2).trans (e.trans k)

end HodgeAtoms
