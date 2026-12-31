module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace HodgeAtoms

variable {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X)
  (P : ∀ T : (Opens X)ᵒᵖ, O.obj.obj T → Prop)
  (hzero : ∀ T, P T 0) (hone : ∀ T, P T 1)
  (hadd : ∀ T a b, P T a → P T b → P T (a + b))
  (hneg : ∀ T a, P T a → P T (-a))
  (hmul : ∀ T a b, P T a → P T b → P T (a * b))
  (hres : ∀ {T T' : (Opens X)ᵒᵖ} (i : T ⟶ T') (a : O.obj.obj T), P T a → P T' (O.obj.map i a))
  (hloc : ∀ {ι : Type u} (U : ι → Opens X) (s : O.obj.obj (op (iSup U))),
    (∀ i, P (op (U i)) (O.obj.map (Opens.leISup U i).op s)) → P (op (iSup U)) s)

include hzero hone hadd hneg hmul in
private def kSub (T : (Opens X)ᵒᵖ) : Subring (O.obj.obj T) where
  carrier := {a | P T a}
  zero_mem' := hzero T
  one_mem' := hone T
  add_mem' := fun ha hb => hadd T _ _ ha hb
  neg_mem' := fun ha => hneg T _ ha
  mul_mem' := fun ha hb => hmul T _ _ ha hb

include hres in
private def kPre : TopCat.Presheaf CommRingCat.{u} X where
  obj T := CommRingCat.of (kSub O P hzero hone hadd hneg hmul T)
  map {T T'} i := CommRingCat.ofHom ((O.obj.map i).hom.restrict _ _
    (fun a ha => hres i a ha))
  map_id T := by
    ext x
    simp [RingHom.restrict]
  map_comp f g := by
    ext x
    simp [RingHom.restrict]
    rfl

private def kι : kPre O P hzero hone hadd hneg hmul hres ⟶ O.obj where
  app T := CommRingCat.ofHom (kSub O P hzero hone hadd hneg hmul T).subtype
  naturality _ _ _ := by
    ext x
    rfl

include hloc in
private theorem kPre_isSheaf : (kPre O P hzero hone hadd hneg hmul hres).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let sf' : ∀ i, O.obj.obj (op (U i)) := fun i => (sf i).1
  have hsf' : TopCat.Presheaf.IsCompatible O.obj U sf' := by
    intro i j
    exact congrArg Subtype.val (hsf i j)
  obtain ⟨gl, hgl, hu⟩ := O.existsUnique_gluing U sf' hsf'
  have hP : P (op (iSup U)) gl := hloc U gl (fun i => by rw [hgl i]; exact (sf i).2)
  refine ⟨⟨gl, hP⟩, fun i => Subtype.ext (hgl i), fun s hs => Subtype.ext (hu s.1 fun i => ?_)⟩
  exact congrArg Subtype.val (hs i)

/-- A local subring predicate containing the image of a sheaf morphism also contains
the image of its adjoint from the pullback sheaf. -/
theorem spec_kTrick_proj {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X)
    (P : ∀ T : (Opens X)ᵒᵖ, O.obj.obj T → Prop)
    (hzero : ∀ T, P T 0)
    (hone : ∀ T, P T 1)
    (hadd : ∀ T a b, P T a → P T b → P T (a + b))
    (hneg : ∀ T a, P T a → P T (-a))
    (hmul : ∀ T a b, P T a → P T b → P T (a * b))
    (hres : ∀ {T₀ T₁ : (Opens X)ᵒᵖ} (i : T₀ ⟶ T₁) (a), P T₀ a → P T₁ (O.obj.map i a))
    (hloc : ∀ {ι : Type u} (U : ι → Opens X) (s₀ : O.obj.obj (op (iSup U))),
      (∀ i, P (op (U i)) (O.obj.map (Opens.leISup U i).op s₀)) → P (op (iSup U)) s₀)
    {Z : TopCat.{u}} (f : X ⟶ Z) (F : TopCat.Sheaf CommRingCat.{u} Z)
    (h : F ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f).obj O)
    (hh : ∀ (T : (Opens Z)ᵒᵖ) (g : F.obj.obj T), P (op ((Opens.map f).obj T.unop)) (h.hom.app T g)) :
    ∀ (T : (Opens X)ᵒᵖ) (s : ((TopCat.Sheaf.pullback CommRingCat.{u} f).obj F).obj.obj T),
    P T ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f).homEquiv F O).symm h).hom.app
      T s) := by
  intro T s
  let K : TopCat.Sheaf CommRingCat.{u} X :=
    ⟨kPre O P hzero hone hadd hneg hmul hres, kPre_isSheaf O P hzero hone hadd hneg hmul hres hloc⟩
  let ιS : K ⟶ O := Sheaf.homEquiv.symm (kι O P hzero hone hadd hneg hmul hres)
  let h'' : F.obj ⟶ ((TopCat.Sheaf.pushforward CommRingCat.{u} f).obj K).obj :=
    { app := fun T => CommRingCat.ofHom ((h.hom.app T).hom.codRestrict
        (kSub O P hzero hone hadd hneg hmul _) (fun g => hh T g))
      naturality := fun T T' i => by
        ext g
        apply Subtype.ext
        exact congrArg (fun k => k g) (congrArg (fun m => (CommRingCat.Hom.hom m : _ → _)) (h.hom.naturality i)) }
  let h' : F ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f).obj K := Sheaf.homEquiv.symm h''
  have hfac : h' ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} f).map ιS = h := by
    ext T g
    rfl
  rw [← hfac, Adjunction.homEquiv_naturality_right_symm]
  exact (((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f).homEquiv F K).symm h').hom.app T) s).2


end HodgeAtoms
