module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.locally_iso

/-!
# Cycles with zero class are locally boundaries

A section which a map to the cycles in degree one of a complex of sheaves of abelian groups sends to
zero in the homology is locally sent to a boundary.
-/

public section

set_option autoImplicit false

universe w' w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

/-- A map out of the cycles in degree one which kills the boundaries factors through the homology. -/
private theorem exists_factor_homologyπ {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ)
    {Q : A} (e : K.cycles 1 ⟶ Q) (he : K.toCycles 0 1 ≫ e = 0) : ∃ q : K.homology 1 ⟶ Q,
      K.homologyπ 1 ≫ q = e := by
  let c := CokernelCofork.ofπ e he
  exact ⟨(K.homologyIsCokernel 0 1 (by simp)).desc c,
    (K.homologyIsCokernel 0 1 (by simp)).fac c WalkingParallelPair.one⟩

/-- Two structures of zero maps on a category have the same zero maps. -/
private theorem zero_eq_zero {A : Type*} [Category* A] (I I' : HasZeroMorphisms A) (X Y : A) :
    (@HasZeroMorphisms.zero A _ I X Y).zero = (@HasZeroMorphisms.zero A _ I' X Y).zero := by
  rw [Subsingleton.elim I I']

/-- A map to the cycles in degree one is the lift of its composite with the inclusion. -/
private theorem liftCycles_i {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ) {T : A}
    (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) :
    ∃ z : T ⟶ K.cycles 1, z ≫ K.iCycles 1 = x ∧ z ≫ K.homologyπ 1 = cycleClass K x hx ∧
      K.toCycles 0 1 ≫ K.iCycles 1 = K.d 0 1 :=
  ⟨K.liftCycles x 2 (by simp) hx, K.liftCycles_i x 2 (by simp) hx, (cycleClass_eq K x hx).symm,
    K.toCycles_i 0 1⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]

/-- Let `z` and `d` be maps to a sheaf of abelian groups `Z`, let `p` be a map out of `Z` through which every
map out of `Z` which kills `d` factors, and let `i` be a map out of `Z`. A section which `z` followed by `p`
sends to zero is sent by `z` followed by `i`, locally, into the image of `d` followed by `i`. -/
private theorem locally_in_image_of_factor {B Z H X T : Sheaf J AddCommGrpCat.{w}} (d : B ⟶ Z) (p : Z ⟶ H)
    (hp : ∃ q : H ⟶ cokernel d, p ≫ q = cokernel.π d) (i : Z ⟶ X) (z : T ⟶ Z) {b : B ⟶ X} {x : T ⟶ X}
    {c : T ⟶ H} (hb : d ≫ i = b) (hx : z ≫ i = x) (hc : z ≫ p = c) {V : C} (t : T.obj.obj (op V))
    (ht : c.hom.app (op V) t = 0) :
    ∃ S ∈ J V, ∀ ⦃W : C⦄ (f : W ⟶ V), S f → ∃ a : B.obj.obj (op W),
      b.hom.app (op W) a = x.hom.app (op W) (T.obj.map f.op t) := by
  subst hb hx hc
  obtain ⟨q, hq⟩ := hp
  have h : (cokernel.π d).hom.app (op V) (z.hom.app (op V) t) = 0 := by
    rw [← hq]
    exact (congrArg (q.hom.app (op V)) ht).trans (map_zero (q.hom.app (op V)).hom)
  refine ⟨_, Stack.cokernel_pi_zero_locally_in_image (z.hom.app (op V) t) h, fun W f hf => ?_⟩
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, ?_⟩
  exact congrArg (i.hom.app (op W)) (ha.trans (NatTrans.naturality_apply z.hom f.op t).symm)

variable [HasDerivedCategory.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- Let `x` be a map to the term in degree one of a complex of sheaves of abelian groups which is killed by
the differential. If the class in the homology in degree one of the image under `x` of a section `t` is zero,
then the image under `x` of `t` is locally the differential of a section in degree zero. -/
theorem derivedCycleClass_zero_locally
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
    {T : Sheaf J AddCommGrpCat.{w}} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) {V : C} (t : T.obj.obj (op V))
    (ht : (derivedCycleClass K x hx).hom.app (op V) t = 0) :
    ∃ S ∈ J V, ∀ ⦃W : C⦄ (f : W ⟶ V), S f → ∃ a : (K.X 0).obj.obj (op W),
      (K.d 0 1).hom.app (op W) a = x.hom.app (op W) (T.obj.map f.op t) := by
  obtain ⟨z, hz, hz', hd⟩ := liftCycles_i K x hx
  let k := (DerivedCategory.homologyFunctorFactors (Sheaf J AddCommGrpCat.{w}) 1).app K
  have h : cycleClass K x hx = derivedCycleClass K x hx ≫ k.hom := by
    rw [derivedCycleClass_eq, Category.assoc]
    exact ((congrArg (cycleClass K x hx ≫ ·) k.inv_hom_id).trans (Category.comp_id _)).symm
  have ht' : (cycleClass K x hx).hom.app (op V) t = 0 := by
    rw [h]
    exact (congrArg (k.hom.hom.app (op V)) ht).trans (map_zero (k.hom.hom.app (op V)).hom)
  refine locally_in_image_of_factor (K.toCycles 0 1) (K.homologyπ 1) ?_ (K.iCycles 1) z hd hz hz' t ht'
  exact exists_factor_homologyπ K (cokernel.π (K.toCycles 0 1))
    ((cokernel.condition _).trans (zero_eq_zero _ _ _ _))

/-- A section of a sheaf of abelian groups which is locally zero is zero. -/
private theorem eq_zero_of_locally (Q : Sheaf J AddCommGrpCat.{w}) {V : C} (z : Q.obj.obj (op V))
    {S : Sieve V} (hS : S ∈ J V) (h : ∀ ⦃W : C⦄ (f : W ⟶ V), S f → Q.obj.map f.op z = 0) : z = 0 := by
  have hs : Presieve.IsSheaf J (Q.obj ⋙ forget AddCommGrpCat.{w}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose J (forget AddCommGrpCat.{w})).obj Q).property
  refine (hs S hS).isSeparatedFor.ext fun W f hf => ?_
  exact (h f hf).trans (map_zero (Q.obj.map f.op).hom).symm

/-- A section whose image under a map to the cycles is, on the section level, a boundary has zero class. -/
private theorem class_eq_zero_of_boundary {B Z H X T : Sheaf J AddCommGrpCat.{w}} (d : B ⟶ Z) (p : Z ⟶ H)
    (hdp : d ≫ p = 0) (i : Z ⟶ X) [Mono i] (z : T ⟶ Z) {b : B ⟶ X} {x : T ⟶ X} {c : T ⟶ H}
    (hb : d ≫ i = b) (hx : z ≫ i = x) (hc : z ≫ p = c) {V : C} (t : T.obj.obj (op V)) (a : B.obj.obj (op V))
    (h : b.hom.app (op V) a = x.hom.app (op V) t) : c.hom.app (op V) t = 0 := by
  subst hb hx hc
  have hi : Function.Injective (i.hom.app (op V)) := by
    have : Mono ((sheafToPresheaf J AddCommGrpCat.{w}).map i) := inferInstance
    have : Mono (((sheafToPresheaf J AddCommGrpCat.{w}).map i).app (op V)) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).1 this
  have hz : d.hom.app (op V) a = z.hom.app (op V) t := hi h
  refine (congrArg (p.hom.app (op V)) hz).symm.trans ?_
  exact congrArg (fun q : B ⟶ H => q.hom.app (op V) a) hdp

/-- Let `x` be a map to the term in degree one of a complex of sheaves of abelian groups which is killed by
the differential. Two sections have the same class in the homology in degree one if and only if the difference
of their images under `x` is locally the differential of a section in degree zero. -/
theorem derivedCycleClass_eq_iff_locally
    (K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
    {T : Sheaf J AddCommGrpCat.{w}} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) {V : C}
    (t t' : T.obj.obj (op V)) :
    (derivedCycleClass K x hx).hom.app (op V) t = (derivedCycleClass K x hx).hom.app (op V) t' ↔
      ∃ S ∈ J V, ∀ ⦃W : C⦄ (f : W ⟶ V), S f → ∃ a : (K.X 0).obj.obj (op W),
        (K.d 0 1).hom.app (op W) a = x.hom.app (op W) (T.obj.map f.op (t - t')) := by
  have hsub : (derivedCycleClass K x hx).hom.app (op V) (t - t') =
      (derivedCycleClass K x hx).hom.app (op V) t - (derivedCycleClass K x hx).hom.app (op V) t' :=
    map_sub ((derivedCycleClass K x hx).hom.app (op V)).hom t t'
  constructor
  · intro h
    exact derivedCycleClass_zero_locally K x hx (t - t') (hsub.trans (sub_eq_zero.2 h))
  · rintro ⟨S, hS, hloc⟩
    refine sub_eq_zero.1 (hsub.symm.trans ?_)
    obtain ⟨z, hz, hz', hd⟩ := liftCycles_i K x hx
    let k := (DerivedCategory.homologyFunctorFactors (Sheaf J AddCommGrpCat.{w}) 1).app K
    have hc : (z ≫ K.homologyπ 1) ≫ k.inv = derivedCycleClass K x hx := by
      rw [derivedCycleClass_eq, hz']
      rfl
    have h0 : (cycleClass K x hx).hom.app (op V) (t - t') = 0 := by
      refine eq_zero_of_locally _ _ hS fun W f hf => ?_
      obtain ⟨a, ha⟩ := hloc f hf
      refine (NatTrans.naturality_apply (cycleClass K x hx).hom f.op (t - t')).symm.trans ?_
      exact class_eq_zero_of_boundary (K.toCycles 0 1) (K.homologyπ 1)
        ((K.toCycles_comp_homologyπ 0 1).trans (zero_eq_zero _ _ _ _)) (K.iCycles 1) z hd hz hz' _ a ha
    rw [derivedCycleClass_eq]
    exact (congrArg (k.inv.hom.app (op V)) h0).trans (map_zero (k.inv.hom.app (op V)).hom)

end HodgeAtoms
