module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import Mathlib.CategoryTheory.EssentiallySmall
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
import Mathlib.CategoryTheory.FiberedCategory.Fiber

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_homs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.small_iso_classes_of_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
import Mathlib.CategoryTheory.Abelian.Transfer
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.Sites.Descent.RestrictedBaseDescentData
import StacksFrontier.CategoryTheory.Sites.Descent.OfRefinement
import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.FiberIso
import StacksFrontier.CategoryTheory.FiberedCategory.FibreProducts

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open CategoryTheory.Limits

/-- Realize the slice fibre inside the base change along the identity of the base scheme. -/
private theorem smallSliceClasses {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hs).X) (U : Over S) :
    Small.{0} (Skeleton (F.obj ⟨op U⟩)) := by
  let X := StackOver.ofSlice F hF hs
  let t := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
  let p := (X.toBase.app ⟨op U.left⟩).toFunctor
  let q := (t.app ⟨op U.left⟩).toFunctor
  have : Small.{0} (Skeleton (CategoricalPullback p q)) :=
    small_isoClasses_of_isDeligneMumford X.toBase hDM (schemeStack_isDeligneMumford S)
      t (op U.left)
  obtain ⟨I, ⟨hI⟩⟩ := StackOver.ofSlice_exists_fullyFaithful hF hs U
  let lift : F.obj ⟨op U⟩ → CategoricalPullback p q :=
    fun x => ⟨I.obj x, p.obj (I.obj x), Iso.refl _⟩
  refine small_of_injective (f := fun a : Skeleton (F.obj ⟨op U⟩) =>
    toSkeleton (lift ((fromSkeleton _).obj a))) ?_
  intro a b h
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  have k := hI.preimageIso (X := (fromSkeleton _).obj a) (Y := (fromSkeleton _).obj b)
    ((CategoricalPullback.π₁ p q).mapIso e)
  exact (toSkeleton_fromSkeleton_obj a).symm.trans
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨k⟩).trans (toSkeleton_fromSkeleton_obj b))

/-- Descent separates arrows using just the images of restriction for this pair. -/
private theorem smallHomOfRestriction {C : Type*} [Category* C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {J : GrothendieckTopology C} [P.IsPrestack J] {W : C}
    (x y : P.obj ⟨op W⟩) {I : Type} {X : I → C} (f : ∀ i, X i ⟶ W)
    (hf : Sieve.ofArrows X f ∈ J W)
    (h : ∀ i, Small.{0} (Set.range (fun φ : x ⟶ y =>
      (P.map (f i).op.toLoc).toFunctor.map φ))) : Small.{0} (x ⟶ y) := by
  let r (i : I) (φ : x ⟶ y) := (P.map (f i).op.toLoc).toFunctor.map φ
  have : ∀ i, Small.{0} (Set.range (r i)) := h
  let eval : (x ⟶ y) → ∀ i, Set.range (r i) := fun φ i => Set.rangeFactorization (r i) φ
  refine small_of_injective (f := eval) fun φ ψ he => ?_
  apply (P.fullyFaithfulToDescentData f hf).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact congrArg Subtype.val (congrFun he i)

/-- Fixing local isomorphism classes leaves only the transition maps on double
intersections to record. The covering family is small even when the site is large. -/
private theorem smallClassesOfRestriction {C : Type*} [Category* C] [HasPullbacks C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {J : GrothendieckTopology C} [P.IsPrestack J] {W : C}
    (hhom : ∀ V : C, LocallySmall.{0} (P.obj ⟨op V⟩))
    {I : Type} {X : I → C} (f : ∀ i, X i ⟶ W)
    (hf : Sieve.ofArrows X f ∈ J W)
    (h : ∀ i, Small.{0} (Set.range (fun x : P.obj ⟨op W⟩ =>
      toSkeleton ((P.map (f i).op.toLoc).toFunctor.obj x)))) :
    Small.{0} (Skeleton (P.obj ⟨op W⟩)) := by
  classical
  let sq := fun i j => Stacks.CategoryTheory.Limits.ChosenPullback.ofHasPullback (f i) (f j)
  let sq₃ := fun i j k => Stacks.CategoryTheory.Limits.ChosenPullback₃.ofHasPullbacks
    (sq i j) (sq j k) (sq i k)
  let E := Pseudofunctor.DescentData'.descentDataEquivalence P sq sq₃
  let D := P.toDescentData f ⋙ E.inverse
  let ff : D.FullyFaithful := (P.fullyFaithfulToDescentData f hf).comp E.fullyFaithfulInverse
  let cls (i : I) (x : P.obj ⟨op W⟩) := toSkeleton ((D.obj x).obj i)
  have : ∀ i, Small.{0} (Set.range (cls i)) := h
  let rep := fromSkeleton (P.obj ⟨op W⟩)
  let localClasses : Skeleton (P.obj ⟨op W⟩) → ∀ i, Set.range (cls i) :=
    fun a i => Set.rangeFactorization (cls i) (rep.obj a)
  have : ∀ b, Small.{0} {a // localClasses a = b} := by
    intro b
    let A := {a // localClasses a = b}
    let d (a : A) := D.obj (rep.obj a.val)
    let Z (i : I) := (fromSkeleton (P.obj ⟨op (X i)⟩)).obj (b i).val
    have he (a : A) (i : I) : Nonempty ((d a).obj i ≅ Z i) := by
      apply toSkeleton_eq_toSkeleton_iff.mp
      exact (congrArg Subtype.val (congrFun a.property i)).trans
        (toSkeleton_fromSkeleton_obj (b i).val).symm
    let e (a : A) (i : I) : (d a).obj i ≅ Z i := Classical.choice (he a i)
    let L (i j : I) := (P.map (sq i j).p₁.op.toLoc).toFunctor
    let R (i j : I) := (P.map (sq i j).p₂.op.toLoc).toFunctor
    have : ∀ i j, Small.{0} ((L i j).obj (Z i) ⟶ (R i j).obj (Z j)) :=
      fun i j => @LocallySmall.hom_small _ _ (hhom (sq i j).pullback) _ _
    let transition : A → ∀ i j, (L i j).obj (Z i) ⟶ (R i j).obj (Z j) :=
      fun a i j => (L i j).map (e a i).inv ≫ (d a).hom i j ≫ (R i j).map (e a j).hom
    refine small_of_injective (f := transition) fun a a' ha => ?_
    have iso : d a ≅ d a' := by
      refine Pseudofunctor.DescentData'.isoMk (fun i => e a i ≪≫ (e a' i).symm) ?_
      intro i j
      have eq := congrArg (fun t : (L i j).obj (Z i) ⟶ (R i j).obj (Z j) =>
          (L i j).map (e a i).hom ≫ t ≫ (R i j).map (e a' j).inv)
        (congrFun (congrFun ha i) j)
      change (L i j).map ((e a i).hom ≫ (e a' i).inv) ≫ (d a').hom i j =
        (d a).hom i j ≫ (R i j).map ((e a j).hom ≫ (e a' j).inv)
      simp only [transition, Category.assoc, Iso.hom_inv_id_map_assoc, Iso.hom_inv_id_map] at eq
      rw [Category.comp_id ((d a').hom i j)] at eq
      rw [Functor.map_comp, Functor.map_comp, Category.assoc]
      exact eq.symm
    apply Subtype.ext
    exact (toSkeleton_fromSkeleton_obj a.val).symm.trans
      ((toSkeleton_eq_toSkeleton_iff.mpr ⟨ff.preimageIso iso⟩).trans
        (toSkeleton_fromSkeleton_obj a'.val))
  exact small_of_surjective (Equiv.sigmaFiberEquiv localClasses).surjective

open Pseudofunctor.CoGrothendieck in
/-- First choose a base representative, then a representative in its Picard category.
Cartesian transport along an isomorphism gives a vertical isomorphism over U. -/
private theorem smallCompositeFibre {C : Type 1} [Category.{0} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1})
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat)
    (U : C) (hF : Small.{0} (Skeleton (F.obj ⟨op U⟩)))
    (hP : ∀ W : AsSmall.{1} F.CoGrothendieck, EssentiallySmall.{0} (P.obj ⟨op W⟩)) :
    EssentiallySmall.{0} ((Pseudofunctor.CoGrothendieck.forget P ⋙
      AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).Fiber U) := by
  let p := Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
    Pseudofunctor.CoGrothendieck.forget F
  let lift := (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
  let base (a : Skeleton (F.obj ⟨op U⟩)) := lift.obj ((ι F U).obj ((fromSkeleton _).obj a))
  have : ∀ a, Small.{0} (Skeleton (P.obj ⟨op (base a)⟩)) :=
    fun a => ((essentiallySmall_iff _).mp (hP (base a))).1
  let code := Σ a : Skeleton (F.obj ⟨op U⟩), Skeleton (P.obj ⟨op (base a)⟩)
  let decode (c : code) : p.Fiber U :=
    ⟨⟨base c.1, (fromSkeleton _).obj c.2⟩, rfl⟩
  refine (essentiallySmall_iff _).mpr ⟨?_, ?_⟩
  · refine small_of_surjective (f := fun c => toSkeleton (decode c)) fun q => ?_
    rw [← toSkeleton_fromSkeleton_obj q]
    generalize (fromSkeleton _).obj q = z
    rcases z with ⟨⟨⟨⟨V, x⟩⟩, y⟩, hz⟩
    change V = U at hz
    subst V
    let a := toSkeleton x
    let u : base a ≅ lift.obj ⟨U, x⟩ := lift.mapIso ((ι F U).mapIso (fromSkeletonToSkeletonIso x))
    let y' := (P.map u.hom.op.toLoc).toFunctor.obj y
    let c : code := ⟨a, toSkeleton y'⟩
    refine ⟨c, toSkeleton_eq_toSkeleton_iff.mpr ⟨?_⟩⟩
    let mid : p.Fiber U := ⟨⟨base a, y'⟩, rfl⟩
    let e := (ι P (base a)).mapIso (fromSkeletonToSkeletonIso y')
    have e₁ : decode c ≅ mid :=
      Stacks.CategoryTheory.Functor.Fiber.isoMk e (IsHomLift.map p e.hom)
    let φ := cartesianLift (F := P) y u.hom
    have hφ : IsIso φ := @Functor.IsStronglyCartesian.isIso_of_base_isIso _ _ _ _
      (Pseudofunctor.CoGrothendieck.forget P) _ _ _ _ u.hom φ
      (isStronglyCartesian_homCartesianLift (F := P) y u.hom) u.isIso_hom
    exact e₁ ≪≫ Stacks.CategoryTheory.Functor.Fiber.isoMk
      (@asIso _ _ _ _ φ hφ) (IsHomLift.map p φ)
  · constructor
    intro x y
    let X := x.val
    let Y := y.val
    have : Small.{0} (X.base ⟶ Y.base) :=
      small_of_injective (f := fun f : X.base ⟶ Y.base => AsSmall.down.map f)
        (fun _ _ h => ULift.ext h)
    have : LocallySmall.{0} (P.obj ⟨op X.base⟩) :=
      ((essentiallySmall_iff _).mp (hP X.base)).2
    have : ∀ u : X.base ⟶ Y.base,
        Small.{0} (X.fiber ⟶ (P.map u.op.toLoc).toFunctor.obj Y.fiber) :=
      fun _ => LocallySmall.hom_small _ _
    have : Small.{0} (X ⟶ Y) := by
      let assemble : (Σ u : X.base ⟶ Y.base,
          X.fiber ⟶ (P.map u.op.toLoc).toFunctor.obj Y.fiber) → (X ⟶ Y) :=
        fun z => ⟨z.1, z.2⟩
      exact small_of_surjective (f := assemble) (fun φ => ⟨⟨φ.base, φ.fiber⟩, rfl⟩)
    exact small_of_injective (f := fun φ : x ⟶ y => φ.val) (fun _ _ h => Subtype.ext h)

/-- Under perfect amplitude, each strict fibre of the projection from the derived-dual Picard
total category down to the slice over `S` is essentially small in universe 0. -/
@[blueprint "dual_picard_fibre_essentially_small"]
theorem dualPicardFibreEssentiallySmall
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (U : Over S) :
    EssentiallySmall.{0}
      ((Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hDM v E) ⋙
        AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).Fiber U) := by
  let P := dmStackDualPicard F hF hStk site hDM v E
  have : P.IsPrestack FlatTopology(F, site) :=
    (dmStackDualPicard_isStack F hF hStk site hDM v E).toIsPrestack
  have : ∀ V : Over S, IsGroupoid (F.obj ⟨op V⟩) := fun V => hF (op V)
  have : HasPullbacks F.CoGrothendieck := by
    refine @hasPullbacks_of_hasLimit_cospan F.CoGrothendieck _ ?_
    intro X Y Z f g
    let p := Pseudofunctor.CoGrothendieck.forget F
    have : p.IsStronglyCartesian (p.map f) f :=
      Functor.IsFiberedInGroupoids.isStronglyCartesian
        (p := Pseudofunctor.CoGrothendieck.forget F) _ f
    exact Stacks.CategoryTheory.Functor.IsFibered.hasPullback_of_isStronglyCartesian p f g
  have hhom : ∀ W : AsSmall.{1} F.CoGrothendieck, LocallySmall.{0} (P.obj ⟨op W⟩) := by
    intro W
    constructor
    intro x y
    obtain ⟨I, X, f, hf, h⟩ := dualPicardLocalHoms F hF hStk site hDM v E hE W x y
    exact smallHomOfRestriction P x y f hf h
  apply smallCompositeFibre F P U (smallSliceClasses F hF hStk hDM U)
  intro W
  obtain ⟨I, X, f, hf, h⟩ := dualPicardLocalClasses F hF hStk site hDM v E hE W
  exact (essentiallySmall_iff _).mpr ⟨smallClassesOfRestriction P hhom f hf h, hhom W⟩

/-- Essential smallness descends from a small covering family for a prestack.
For objects the extra data are the transition isomorphisms on double intersections. -/
theorem normalSmallDescent {C : Type*} [Category* C] [HasPullbacks C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {J : GrothendieckTopology C} [P.IsPrestack J]
    (hcover : ∀ W : C, ∃ (I : Type) (X : I → C) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ J W ∧ ∀ i, EssentiallySmall.{0} (P.obj ⟨op (X i)⟩))
    (W : C) : EssentiallySmall.{0} (P.obj ⟨op W⟩) := by
  have hhom : ∀ V : C, LocallySmall.{0} (P.obj ⟨op V⟩) := by
    intro V
    obtain ⟨I, X, f, hf, h⟩ := hcover V
    constructor
    intro x y
    apply smallHomOfRestriction P x y f hf
    intro i
    have : LocallySmall.{0} (P.obj ⟨op (X i)⟩) := ((essentiallySmall_iff _).mp (h i)).2
    exact small_of_injective (f := Subtype.val) Subtype.val_injective
  obtain ⟨I, X, f, hf, h⟩ := hcover W
  refine (essentiallySmall_iff _).mpr ⟨smallClassesOfRestriction P hhom f hf ?_, hhom W⟩
  intro i
  have : Small.{0} (Skeleton (P.obj ⟨op (X i)⟩)) := ((essentiallySmall_iff _).mp (h i)).1
  exact small_of_injective (f := Subtype.val) Subtype.val_injective

/-- The two universe lifts of a Deligne–Mumford slice fibre are essentially small. -/
theorem normalSmallLiftedFibre {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hs).X) (U : Over S) :
    EssentiallySmall.{0} (((F.comp catULift.{1}).comp catObjectULift.{2}).obj ⟨op U⟩) := by
  let e : F.obj ⟨op U⟩ ≌ ((F.comp catULift.{1}).comp catObjectULift.{2}).obj ⟨op U⟩ :=
    ULiftHom.equiv.trans ULift.equivalence
  exact (essentiallySmall_congr e).mp
    ((essentiallySmall_iff _).mpr ⟨smallSliceClasses F hF hs hDM U, inferInstance⟩)

end HodgeAtoms
