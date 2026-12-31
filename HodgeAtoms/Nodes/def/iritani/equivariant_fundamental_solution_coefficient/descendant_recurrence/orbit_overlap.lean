module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "fib" K:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op (pt K)))
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

/-- The coefficient ring of a big-site section at an affine object, in affine coordinates. -/
def specSectionScalar {K : Type u} [CommRing K] (x : fib K) :
    K ≃+* (ringQ).obj.obj (op (⟨pt K, x⟩ : tot)) :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv

/-- Affine scalar coordinates do not depend on the stack object. -/
theorem specSectionScalar_apply {K : Type u} [CommRing K] (x : fib K) (c : K) :
    specSectionScalar (Q := Q) x c = (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c := by
  unfold specSectionScalar
  exact Eq.refl _


/-- Sections over affine objects pull scalars back along the given ring homomorphism. -/
theorem specSectionScalar_map (P : StackFiniteLocallyFreeModule Q)
    {K F : Type u} [CommRing K] [CommRing F] {x : fib K} {z : fib F}
    (f : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩) (l : K →+* F)
    (hf : f.base = Spec.map (CommRingCat.ofHom l))
    (c : K) (s : P.carrier.val.obj (op (⟨pt K, x⟩ : tot))) :
    P.carrier.val.map f.op (specSectionScalar (Q := Q) x c • s) =
      specSectionScalar (Q := Q) z (l c) • P.carrier.val.map f.op s := by
  refine (P.carrier.val.map_smul f.op (specSectionScalar (Q := Q) x c) s).trans ?_
  apply congrArg (fun r : (ringQ).obj.obj (op (⟨pt F, z⟩ : tot)) =>
    r • P.carrier.val.map f.op s)
  change f.base.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) =
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (l c)
  rw [hf]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom l)) c).symm

/-- A nonzero vector on a field object distinguishes scalars. -/
theorem specSectionScalar_smul_injective (P : StackFiniteLocallyFreeModule Q)
    {K : Type u} [Field K] {x : fib K}
    (s : P.carrier.val.obj (op (⟨pt K, x⟩ : tot))) (hs : s ≠ 0) :
    Function.Injective fun c : K => specSectionScalar (Q := Q) x c • s := by
  intro a b hab
  by_contra h
  let e := specSectionScalar (Q := Q) x
  have hz : e (a - b) • s = 0 := by
    rw [map_sub, sub_smul, sub_eq_zero]
    exact hab
  apply hs
  calc s = (e (a - b)⁻¹ * e (a - b)) • s := by
          rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h), map_one, one_smul]
       _ = 0 := by rw [mul_smul, hz, smul_zero]

/-- Composition of pullbacks on sections, without the intermediate restriction of scalars. -/
theorem specSectionScalar_map_comp (P : StackFiniteLocallyFreeModule Q)
    {x y z : tot} (f : x ⟶ y) (g : y ⟶ z) (s : P.carrier.val.obj (op z)) :
    P.carrier.val.map f.op (P.carrier.val.map g.op s) = P.carrier.val.map (f ≫ g).op s := by
  exact (ConcreteCategory.congr_hom
    ((P.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp g.op f.op) s).symm

/-- Compare the two pulls of a frame ratio through a pair of commuting triangles. -/
theorem orbit_frame_pullback_ratio (P : StackFiniteLocallyFreeModule Q)
    {K F E H : Type u} [Field K] [Field F] [Field E] [Field H]
    {x : fib K} {z : fib F} {y : fib E} {w : fib H}
    (f g : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩)
    (δ : (⟨pt E, y⟩ : tot) ⟶ ⟨pt K, x⟩)
    (h : (⟨pt H, w⟩ : tot) ⟶ ⟨pt F, z⟩)
    (p r : (⟨pt H, w⟩ : tot) ⟶ ⟨pt E, y⟩)
    (i j : E →+* H) (c : F →+* H)
    (hi : p.base = Spec.map (CommRingCat.ofHom i))
    (hj : r.base = Spec.map (CommRingCat.ofHom j))
    (hc : h.base = Spec.map (CommRingCat.ofHom c))
    (hp : p ≫ δ = h ≫ f) (hr : r ≫ δ = h ≫ g)
    (s : P.carrier.val.obj (op (⟨pt K, x⟩ : tot)))
    (s' : P.carrier.val.obj (op (⟨pt E, y⟩ : tot))) (b : E) (a : F)
    (hb : s' = specSectionScalar (Q := Q) y b • P.carrier.val.map δ.op s)
    (ha : P.carrier.val.map g.op s =
      specSectionScalar (Q := Q) z a • P.carrier.val.map f.op s) :
    P.carrier.val.map p.op s' =
        specSectionScalar (Q := Q) w (i b) • P.carrier.val.map (h ≫ f).op s ∧
    P.carrier.val.map r.op s' =
        specSectionScalar (Q := Q) w (j b * c a) • P.carrier.val.map (h ≫ f).op s := by
  subst s'
  constructor
  · refine (specSectionScalar_map P p i hi b (P.carrier.val.map δ.op s)).trans ?_
    exact congrArg (fun v : P.carrier.val.obj (op (⟨pt H, w⟩ : tot)) =>
      specSectionScalar (Q := Q) w (i b) • v)
      ((specSectionScalar_map_comp P p δ s).trans (by rw [hp]))
  · refine (specSectionScalar_map P r j hj b (P.carrier.val.map δ.op s)).trans ?_
    have ht : P.carrier.val.map r.op (P.carrier.val.map δ.op s) =
        specSectionScalar (Q := Q) w (c a) • P.carrier.val.map (h ≫ f).op s := by
      refine (specSectionScalar_map_comp P r δ s).trans ?_
      rw [hr]
      refine (specSectionScalar_map_comp P h g s).symm.trans ?_
      rw [ha]
      refine (specSectionScalar_map P h c hc a (P.carrier.val.map f.op s)).trans ?_
      exact congrArg (fun v : P.carrier.val.obj (op (⟨pt H, w⟩ : tot)) =>
        specSectionScalar (Q := Q) w (c a) • v) (specSectionScalar_map_comp P h f s)
    refine (congrArg (fun v : P.carrier.val.obj (op (⟨pt H, w⟩ : tot)) =>
      specSectionScalar (Q := Q) w (j b) • v) ht).trans ?_
    rw [map_mul, mul_smul]
    rfl

/-- A shift by the rational coordinate converts equality of frames at equal
character coordinates into the scaled overlap equation for the rational ratio. -/
theorem orbit_frame_overlap (P L : StackFiniteLocallyFreeModule Q)
    {K F : Type u} [Field K] [Field F]
    {x : fib K} {z : fib F} {y : fib (RatFunc K)}
    (f g : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩)
    (δ : (⟨pt (RatFunc K), y⟩ : tot) ⟶ ⟨pt K, x⟩)
    (l r : K →+* F)
    (hf : f.base = Spec.map (CommRingCat.ofHom l))
    (hg : g.base = Spec.map (CommRingCat.ofHom r))
    (hδ : δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)))
    (i j : RatFunc K →+* RatFunc F)
    (hi : ∀ a, i (RatFunc.C a) = RatFunc.C (l a))
    (hj : ∀ a, j (RatFunc.C a) = RatFunc.C (r a))
    (t a : F) (hiX : i RatFunc.X = RatFunc.C t * RatFunc.X)
    (hjX : j RatFunc.X = RatFunc.X)
    (s : P.carrier.val.obj (op (⟨pt K, x⟩ : tot)))
    (s' : P.carrier.val.obj (op (⟨pt (RatFunc K), y⟩ : tot)))
    (v : L.carrier.val.obj (op (⟨pt K, x⟩ : tot)))
    (v' : L.carrier.val.obj (op (⟨pt (RatFunc K), y⟩ : tot)))
    (b : RatFunc K)
    (hs : s' = specSectionScalar (Q := Q) y b • P.carrier.val.map δ.op s)
    (hv : v' = specSectionScalar (Q := Q) y RatFunc.X • L.carrier.val.map δ.op v)
    (ha : P.carrier.val.map g.op s =
      specSectionScalar (Q := Q) z a • P.carrier.val.map f.op s)
    (ht : L.carrier.val.map g.op v =
      specSectionScalar (Q := Q) z t • L.carrier.val.map f.op v)
    (hn : ∀ (w : fib (RatFunc F)) (p : (⟨pt (RatFunc F), w⟩ : tot) ⟶ ⟨pt K, x⟩),
      P.carrier.val.map p.op s ≠ 0)
    (he : ∀ (w : fib (RatFunc F))
      (p q : (⟨pt (RatFunc F), w⟩ : tot) ⟶ ⟨pt (RatFunc K), y⟩),
      L.carrier.val.map p.op v' = L.carrier.val.map q.op v' →
        P.carrier.val.map p.op s' = P.carrier.val.map q.op s') :
    i b = j b * RatFunc.C a := by
  let c : F →+* RatFunc F := RatFunc.C
  let d := Spec.map (CommRingCat.ofHom c)
  let w : fib (RatFunc F) := (Q.toSchPseudofunctor.map d.op.toLoc).toFunctor.obj z
  let h : (⟨pt (RatFunc F), w⟩ : tot) ⟶ ⟨pt F, z⟩ := ⟨d, 𝟙 _⟩
  have lift (m : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩) (u : K →+* F)
      (hm : m.base = Spec.map (CommRingCat.ofHom u)) (e : RatFunc K →+* RatFunc F)
      (hec : ∀ a, e (RatFunc.C a) = RatFunc.C (u a)) :
      ∃ p : (⟨pt (RatFunc F), w⟩ : tot) ⟶ ⟨pt (RatFunc K), y⟩,
        p.base = Spec.map (CommRingCat.ofHom e) ∧ p ≫ δ = h ≫ m := by
    refine StackBigFlatSite.factor_over _ Q.isGroupoid (h ≫ m) δ _ ?_
    change _ ≫ δ.base = d ≫ m.base
    rw [hm, hδ, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact hec a
  obtain ⟨p, hp, ep⟩ := lift f l hf i hi
  obtain ⟨q, hq, eq⟩ := lift g r hg j hj
  obtain ⟨vp, vq⟩ := orbit_frame_pullback_ratio L f g δ h p q i j c hp hq rfl ep eq v v'
    RatFunc.X t hv ht
  have hv' : L.carrier.val.map p.op v' = L.carrier.val.map q.op v' := by
    rw [vp, vq, hiX, hjX, mul_comm (RatFunc.C t) RatFunc.X]
  obtain ⟨sp, sq⟩ := orbit_frame_pullback_ratio P f g δ h p q i j c hp hq rfl ep eq s s'
    b a hs ha
  apply specSectionScalar_smul_injective P _ (hn w (h ≫ f))
  exact sp.symm.trans ((he w p q hv').trans sq)

end HodgeAtoms.Stack
