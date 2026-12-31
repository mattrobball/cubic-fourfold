module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.points.map

/-!
# A surjective map to the scheme of an étale atlas, followed by the atlas, is surjective on points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `S` and `F` be presheaves of sets on schemes, `T` a scheme, `q : S ⟶ h_T` a morphism that
is surjective on some étale presentation of `S`, and `a : h_T ⟶ F` an étale atlas. Then the
composite `S ⟶ F` is surjective on points. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas"]
theorem points_map_comp_etaleAtlas_surjective {S F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : S ⟶ yoneda.obj T) (hq : HoldsViaSome @Surjective q)
    (a : yoneda.obj T ⟶ F) (ha : EtaleAtlas a) :
    Function.Surjective (Points.map (q ≫ a)) := by
  -- a field point lifts along a surjective morphism of schemes, after extending the field
  have lift : ∀ {Y Z K : Scheme.{u}} (f : Y ⟶ Z) [Surjective f] (z : K ⟶ Z), IsSpecOfField K →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ K) (y : L ⟶ Y), y ≫ f = i ≫ z := by
    intro Y Z K f _ z hK
    obtain ⟨k, hk, ⟨eK⟩⟩ := hK
    let := hk.toField
    obtain ⟨s⟩ : Nonempty (Spec k) := inferInstance
    have hfst : Surjective (pullback.fst z f) := inferInstance
    obtain ⟨w, -⟩ := hfst.surj (eK.inv s)
    refine ⟨Spec ((pullback z f).residueField w),
      ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (pullback z f).fromSpecResidueField w ≫ pullback.fst z f,
      (pullback z f).fromSpecResidueField w ≫ pullback.snd z f, ?_⟩
    simp [pullback.condition]
  refine Points.ind (motive := fun x => ∃ y, Points.map (q ≫ a) y = x) (fun p => ?_)
  obtain ⟨π, hπ⟩ := hq
  let e : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have : Surjective e := hπ
  rcases p with ⟨K, hK, x0⟩
  let g : yoneda.obj K ⟶ F := yonedaEquiv.symm x0
  have hr := ha.relativelyRepresentable
  have : Surjective (hr.snd g) := ha.surjective_snd g
  obtain ⟨L, hL, i, w, hw⟩ := lift (hr.snd g) (𝟙 K) hK
  let j : L ⟶ T := w ≫ hr.fst' g
  obtain ⟨L', hL', i', y, hy⟩ := lift e j hL
  have h1 : a.app (op L) j = F.map i.op x0 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hr.isPullback' g).w (op L)) w).trans ?_
    have hsn : w ≫ hr.snd g = i := by simpa using hw
    change g.app (op L) (w ≫ hr.snd g) = _
    rw [hsn]
    simp [g]
  have h2 : (π.a ≫ q).app (op L') y = i' ≫ j := by
    rw [← hy]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (yoneda.map_preimage (π.a ≫ q)) (op L')) y).symm
  refine ⟨Points.mk ⟨L', hL', π.a.app (op L') y⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨L', hL', 𝟙 _, i' ≫ i, ?_⟩
  change F.map (𝟙 L').op (a.app (op L') ((π.a ≫ q).app (op L') y)) = F.map (i' ≫ i).op x0
  rw [h2]
  calc F.map (𝟙 L').op (a.app (op L') (i' ≫ j)) = a.app (op L') (i' ≫ j) := by simp
    _ = F.map i'.op (a.app (op L) j) := NatTrans.naturality_apply a i'.op j
    _ = F.map i'.op (F.map i.op x0) := by rw [h1]
    _ = F.map (i' ≫ i).op x0 := by simp

end HodgeAtoms.Stack
