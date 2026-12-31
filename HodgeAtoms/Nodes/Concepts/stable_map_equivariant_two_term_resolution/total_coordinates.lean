module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_transport

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (cartesianLift domainCartesianLift)
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u w
variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
  {A : FrameTransportSystem.{u,w} F} {G : Over S} [GrpObj G] {D : FrameBasisAction A G}
  (R : FrameTotalTransport A D)

/-- Coordinates of frames on a representing scheme over an object of the total category. Each coordinate factors the given arrow and recovers the frame by transport, naturally and equivariantly. -/
structure FrameTotalCoordinates (x : F.CoGrothendieck) {E : Over S} [ModObj G E]
    (π : E ⟶ x.base) (τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj x.fiber)) where
  point : ∀ {z : F.CoGrothendieck}, (z ⟶ x) → A.Fr z.base z.fiber → (z.base ⟶ E)
  factor : ∀ {z : F.CoGrothendieck} (a : z ⟶ x) v, ∃ k : z ⟶ domainCartesianLift x.fiber π,
    k.base = point a v ∧ k ≫ cartesianLift x.fiber π = a ∧ R.res k τ = v
  pull : ∀ {z t : F.CoGrothendieck} (k : t ⟶ z) (a : z ⟶ x) v,
    point (k ≫ a) (R.res k v) = k.base ≫ point a v
  act : ∀ {z : F.CoGrothendieck} (a : z ⟶ x) (g : z.base ⟶ G) v,
    point a (D.act g v) = g • point a v
  self : point (cartesianLift x.fiber π) τ = 𝟙 E

set_option backward.isDefEq.respectTransparency false in
/-- An equivariant representation of frames on base changes supplies natural equivariant coordinates on the entire slice of the total category. -/
theorem frameTotalCoordinateExists (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (y : F.CoGrothendieck) {E : Over S} [ModObj G E] (π : E ⟶ y.base)
    (τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj y.fiber))
    (rep : ∀ T (t : T ⟶ y.base) (w : A.Fr T ((F.map t.op.toLoc).toFunctor.obj y.fiber)),
      ∃! l : T ⟶ E, ∃ h : l ≫ π = t,
        A.push ((F.mapComp' π.op.toLoc l.op.toLoc t.op.toLoc (by subst h; rfl)).inv.toNatTrans.app y.fiber)
          (A.pull l τ) = w)
    (act : ∀ T (g : T ⟶ G) (l : T ⟶ E), ∃ h : (g • l) ≫ π = l ≫ π,
      A.push ((F.mapComp' π.op.toLoc (g • l).op.toLoc (l ≫ π).op.toLoc
          (by rw [← h]; rfl)).inv.toNatTrans.app y.fiber) (A.pull (g • l) τ) =
        D.act g (A.push ((F.mapComp' π.op.toLoc l.op.toLoc (l ≫ π).op.toLoc
          rfl).inv.toNatTrans.app y.fiber) (A.pull l τ))) :
    Nonempty (FrameTotalCoordinates R y π τ) := by
  choose c hc hu using frameTotalRepresent A D R hG π y.fiber τ rep
  refine ⟨⟨fun {z} => c z, fun {z} => hc z, ?_, ?_, ?_⟩⟩
  · intro z t k a v
    obtain ⟨l, hl, ha, hv⟩ := hc z a v
    symm
    apply hu
    refine ⟨k ≫ l, congrArg (k.base ≫ ·) hl, ?_, ?_⟩
    · rw [Category.assoc, ha]
    · rw [R.comp, hv]
  · rintro ⟨T,x⟩ ⟨t,f⟩ g v
    let a : (⟨T,x⟩ : F.CoGrothendieck) ⟶ y := ⟨t,f⟩
    obtain ⟨k, hk, ha, hv⟩ := hc _ a v
    have ht : k.base ≫ π = t := congrArg Pseudofunctor.CoGrothendieck.Hom.base ha
    have he := (frameTotalFactor A D R hG π y.fiber τ x t f v k.base ht).mpr ⟨k,rfl,ha,hv⟩
    change c _ a _ = g • c _ a v
    rw [← hk]
    symm
    apply hu
    obtain ⟨h, hg⟩ := act T g k.base
    apply (frameTotalFactor A D R hG π y.fiber τ x t f (D.act g v) (g • k.base) (h.trans ht)).mp
    rw [D.push, ← he]
    clear ha hk
    subst t
    exact hg
  · symm
    refine hu _ (cartesianLift y.fiber π) τ (𝟙 E) ?_
    exact ⟨𝟙 _, rfl, Category.id_comp _, R.id _⟩

variable {R} {x y z : F.CoGrothendieck}
  {E B C : Over S} [ModObj G E] [ModObj G B] [ModObj G C]
  {π : E ⟶ x.base} {ρ : B ⟶ y.base} {σ : C ⟶ z.base}
  {τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj x.fiber)}
  {υ : A.Fr B ((F.map ρ.op.toLoc).toFunctor.obj y.fiber)}
  {ω : A.Fr C ((F.map σ.op.toLoc).toFunctor.obj z.fiber)}

/-- The map between frame schemes induced by an arrow lies over its base map and sends every frame coordinate to the coordinate of the same frame over the composite arrow. -/
theorem frameTotalMorphism (X : FrameTotalCoordinates R x π τ)
    (Y : FrameTotalCoordinates R y ρ υ) (f : x ⟶ y) :
    let m := Y.point (cartesianLift x.fiber π ≫ f) τ
    m ≫ ρ = π ≫ f.base ∧
      ∀ (t : F.CoGrothendieck) (a : t ⟶ x) v, X.point a v ≫ m = Y.point (a ≫ f) v := by
  intro m
  constructor
  · obtain ⟨k, hk, ha, -⟩ := Y.factor (cartesianLift x.fiber π ≫ f) τ
    have he : k.base ≫ ρ = π ≫ f.base := congrArg Pseudofunctor.CoGrothendieck.Hom.base ha
    exact (congrArg (· ≫ ρ) hk.symm).trans he
  · intro t a v
    obtain ⟨k, hk, ha, hv⟩ := X.factor a v
    dsimp only [m]
    rw [← hk, ← Y.pull, ← Category.assoc, ha, hv]

/-- On representing schemes, transport along arrows is equivariant for change of basis, preserves identities and respects composition. -/
theorem frameTotalMapLaws (X : FrameTotalCoordinates R x π τ)
    (Y : FrameTotalCoordinates R y ρ υ) (Z : FrameTotalCoordinates R z σ ω) (f : x ⟶ y) (h : y ⟶ z) :
    let m := Y.point (cartesianLift x.fiber π ≫ f) τ
    X.point (cartesianLift x.fiber π ≫ 𝟙 x) τ = 𝟙 E ∧
      m ≫ Z.point (cartesianLift y.fiber ρ ≫ h) υ = Z.point (cartesianLift x.fiber π ≫ f ≫ h) τ ∧
      ∀ (T : Over S) (g : T ⟶ G) (l : T ⟶ E), (g • l) ≫ m = g • (l ≫ m) := by
  intro m
  refine ⟨by rw [Category.comp_id, X.self], ?_, ?_⟩
  · rw [← Category.assoc]
    exact (frameTotalMorphism Y Z h).2 _ _ _
  · intro T g l
    let k := cartesianLift (F := F) (domainCartesianLift x.fiber π).fiber l
    have hl : X.point (k ≫ cartesianLift x.fiber π) (R.res k τ) = l := by
      rw [X.pull, X.self, Category.comp_id]
    have e := (frameTotalMorphism X Y f).2 _ (k ≫ cartesianLift x.fiber π) (D.act g (R.res k τ))
    rw [X.act, Y.act, ← (frameTotalMorphism X Y f).2 _ (k ≫ cartesianLift x.fiber π) (R.res k τ), hl] at e
    exact e

end HodgeAtoms
