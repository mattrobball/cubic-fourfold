module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_coordinates
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (cartesianLift domainCartesianLift)
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u w
variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
  {A : FrameTransportSystem.{u,w} F} {G : Over S} [GrpObj G] {D : FrameBasisAction A G}
  {R : FrameTotalTransport A D} {T : Grp (Over S)} {act : StrictSliceGroupAction T F}

/-- A lift of a strict group action to frames on the total category, compatible with restriction and changes of basis and satisfying the unit and multiplication laws. -/
structure FrameTotalLinearization (R : FrameTotalTransport A D) (act : StrictSliceGroupAction T F) where
  move : ∀ (x : F.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)),
    A.Fr x.base x.fiber → A.Fr x.base (act.totalObj x g).fiber
  natural : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y) {g : (yonedaGrp.obj T).obj (op x.base)}
    {h : (yonedaGrp.obj T).obj (op y.base)} (e : (yonedaGrp.obj T).map f.base.op h = g) v,
    move x g (R.res f v) = R.res (act.totalMap f e) (move y h v)
  basis : ∀ (x : F.CoGrothendieck) g (k : x.base ⟶ G) v, move x g (D.act k v) = D.act k (move x g v)
  unit : ∀ x v, HEq (move x 1 v) v
  mul : ∀ x g h v, HEq (move x (g * h) v) (move (act.totalObj x h) g (move x h v))

variable (W : FrameTotalLinearization R act)
  {x : F.CoGrothendieck} (g : (yonedaGrp.obj T).obj (op x.base))
  {E B : Over S} [ModObj G E] [ModObj G B]
  {π : E ⟶ x.base} {ρ : B ⟶ x.base}
  {τ : A.Fr E ((F.map π.op.toLoc).toFunctor.obj x.fiber)}
  {υ : A.Fr B ((F.map ρ.op.toLoc).toFunctor.obj (act.totalObj x g).fiber)}
  (X : FrameTotalCoordinates R x π τ) (Y : FrameTotalCoordinates R (act.totalObj x g) ρ υ)

set_option backward.isDefEq.respectTransparency false in
/-- Moving the universal frame defines the unique map of representing schemes that moves every frame on every test object. It preserves projections and commutes with change of basis. -/
theorem frameMoveCoordinate :
    ∃! m : E ⟶ B, m ≫ ρ = π ∧
      (∀ (U : Over S) (k : U ⟶ G) (l : U ⟶ E), (k • l) ≫ m = k • (l ≫ m)) ∧
      ∀ (z : F.CoGrothendieck) (f : z ⟶ x) (h : (yonedaGrp.obj T).obj (op z.base))
        (e : (yonedaGrp.obj T).map f.base.op g = h) v,
        X.point f v ≫ m = Y.point (act.totalMap f e) (W.move z h v) := by
  let a := domainCartesianLift x.fiber π
  let b := cartesianLift x.fiber π
  let k := (yonedaGrp.obj T).map π.op g
  let m := Y.point (act.totalMap b (ga := k) (gb := g) rfl) (W.move a k τ)
  have rule (z : F.CoGrothendieck) (f : z ⟶ x) (h : (yonedaGrp.obj T).obj (op z.base))
      (e : (yonedaGrp.obj T).map f.base.op g = h) v :
      X.point f v ≫ m = Y.point (act.totalMap f e) (W.move z h v) := by
    obtain ⟨j,hj,hf,hv⟩ := X.factor f v
    change j ≫ b = f at hf
    subst f
    have ej : (yonedaGrp.obj T).map j.base.op k = h := by
      change (yonedaGrp.obj T).map (π.op ≫ j.base.op) g = h at e
      rw [CategoryTheory.Functor.map_comp] at e
      exact e
    have eb : (yonedaGrp.obj T).map b.base.op g = k := rfl
    rw [← hj, ← hv, StrictSliceGroupAction.totalMap_comp act j b ej eb e,
      W.natural j ej, Y.pull]
    rfl
  refine ⟨m, ⟨?_, ?_, rule⟩, ?_⟩
  · obtain ⟨j,hj,hb,-⟩ := Y.factor (act.totalMap b (ga := k) (gb := g) rfl) (W.move a k τ)
    change j.base = m at hj
    rw [← hj]
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base hb
  · intro U s l
    let j := cartesianLift (F := F) a.fiber l
    have hl : X.point (j ≫ b) (R.res j τ) = l := by
      rw [X.pull, X.self, Category.comp_id]
    have e := rule _ (j ≫ b) _ rfl (D.act s (R.res j τ))
    rw [X.act, W.basis, Y.act, ← rule _ (j ≫ b) _ rfl (R.res j τ), hl] at e
    exact e
  · rintro n ⟨-, -, hn⟩
    have e := hn a b k rfl τ
    change X.point (cartesianLift x.fiber π) τ ≫ n = m at e
    rwa [X.self, Category.id_comp] at e

end HodgeAtoms
