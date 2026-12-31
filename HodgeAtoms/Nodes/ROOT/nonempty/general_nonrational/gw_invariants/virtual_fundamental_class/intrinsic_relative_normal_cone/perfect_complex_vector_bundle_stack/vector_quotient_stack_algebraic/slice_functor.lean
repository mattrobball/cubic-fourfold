module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice
public import StacksFrontier.AlgebraicGeometry.CohomologyGlobalSectionScalar.Basic

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- Point object of the fibre of `h_T` from a morphism to `T`: the object of
`(ofPresheaf (yoneda.obj T)).obj ⟨op D⟩` corresponding to `f : D ⟶ T`. -/
private def slicePtObj (T : Over CSpec) {D : Over CSpec} (f : D ⟶ T) :
    (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op D⟩ := ⟨⟨f⟩⟩

/-- A morphism in a lifted discrete category joins equal objects. -/
private theorem uliftDiscreteEqOfHom {α : Type} {a b : ULift (Discrete α)} (f : a ⟶ b) :
    a = b := by
  obtain ⟨⟨x⟩⟩ := a
  obtain ⟨⟨y⟩⟩ := b
  have h : x = y := Discrete.eq_of_hom f
  subst h
  rfl

/-- Hom-sets in a lifted discrete category are subsingletons. -/
private theorem uliftDiscreteHomEq {α : Type} {a b : ULift (Discrete α)} (f g : a ⟶ b) :
    f = g := by
  obtain ⟨⟨x⟩⟩ := a
  obtain ⟨⟨y⟩⟩ := b
  obtain rfl : x = y := Discrete.eq_of_hom f
  exact Subsingleton.elim f g

/-- The point underlying `slicePtObj f` is `f`. -/
private theorem slicePt_slicePtObj (T : Over CSpec) {D : Over CSpec} (f : D ⟶ T) :
    pt (yoneda.obj T) (slicePtObj T f) = f := by
  rfl

/-- The point of a transported fibre object is the composite of the transport
arrow with the original point. -/
private theorem slicePt_transport (T : Over CSpec) {D E : Over CSpec} (f : D ⟶ E)
    (z : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op E⟩) :
    pt (yoneda.obj T)
        (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).map f.op.toLoc).toFunctor.obj z) =
      f ≫ pt (yoneda.obj T) z := by
  obtain ⟨⟨a⟩⟩ := z
  rfl

/-- Every fibre object is the point object of its underlying point. -/
private theorem slicePtObj_slicePt (T : Over CSpec) {D : Over CSpec}
    (z : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op D⟩) :
    z = slicePtObj T (pt (yoneda.obj T) z) := by
  obtain ⟨⟨a⟩⟩ := z
  rfl

/-- Transport of a point object along `f` is the point object of the composite. -/
private theorem sliceTransport_slicePtObj (T : Over CSpec) {D E : Over CSpec}
    (f : D ⟶ E) (h : E ⟶ T) :
    ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).map f.op.toLoc).toFunctor.obj
        (slicePtObj T h) = slicePtObj T (f ≫ h) := by
  rfl

/-- The slice functor from the Grothendieck construction of `h_T` to schemes over
`T.left`: an object `(D, x)` goes to the `T.left`-scheme given by the point `x`.
An abbrev, transparent by design: it is the functor written inline in the parent
statement, and later constructions must be definitionally equal to that inline
functor to apply. -/
@[blueprint "vector_quotient_big_site_slice_functor"]
noncomputable abbrev bigSiteSliceFunctor (T : Over CSpec) :
    (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck ⥤ Over T.left :=
  { obj := fun U => Over.mk (pt (yoneda.obj T) U.fiber).left
    map := fun f => Over.homMk f.base.left
      (congrArg CommaMorphism.left (hom_eq (yoneda.obj T) f.fiber)).symm
    map_id := by intros; ext; rfl
    map_comp := by intros; ext; rfl }

/-- The functor from the Grothendieck construction of `h_T` to the slice category
over `T`: an object `(D, x)` goes to `x` itself, viewed as an object over `T`. -/
@[blueprint "vector_quotient_big_site_slice_functor_over"]
noncomputable def bigSiteSliceFunctorOver (T : Over CSpec) :
    (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck ⥤ Over T where
  obj U := Over.mk (pt (yoneda.obj T) U.fiber)
  map f := Over.homMk f.base
    ((slicePt_transport T f.base _).symm.trans (hom_eq (yoneda.obj T) f.fiber).symm)
  map_id U := by
    ext
    simp
  map_comp f g := by
    ext
    simp

/-- The slice functor to `Over T` is faithful: a morphism in the Grothendieck
construction is determined by its base component. -/
private theorem sliceFaithful (T : Over CSpec) : (bigSiteSliceFunctorOver T).Faithful where
  map_injective h :=
    Pseudofunctor.CoGrothendieck.Hom.ext _ _ (congrArg CommaMorphism.left h)
      (uliftDiscreteHomEq _ _)

/-- The slice functor to `Over T` is full: a morphism over `T` between point
objects lifts to the Grothendieck construction, its fibre component being the
equality of points forced by discreteness. -/
private theorem sliceFull (T : Over CSpec) : (bigSiteSliceFunctorOver T).Full where
  map_surjective {U V} g :=
    ⟨{ base := g.left
       fiber := eqToHom (by
         have hpt : pt (yoneda.obj T) U.fiber =
             g.left ≫ pt (yoneda.obj T) V.fiber := (Over.w g).symm
         have e1 : slicePtObj T (g.left ≫ pt (yoneda.obj T) V.fiber) =
             ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).map
               g.left.op.toLoc).toFunctor.obj
               (slicePtObj T (pt (yoneda.obj T) V.fiber)) :=
           (sliceTransport_slicePtObj T g.left _).symm
         have e2 : ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).map
               g.left.op.toLoc).toFunctor.obj
               (slicePtObj T (pt (yoneda.obj T) V.fiber)) =
             ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).map
               g.left.op.toLoc).toFunctor.obj V.fiber :=
           congrArg _ (slicePtObj_slicePt T V.fiber).symm
         exact (slicePtObj_slicePt T U.fiber).trans
           ((congrArg (slicePtObj T) hpt).trans (e1.trans e2))) },
     CategoryTheory.Over.OverMorphism.ext rfl⟩

/-- The slice functor to `Over T` is essentially surjective: a `T`-scheme `Y`
is the image of the Grothendieck object with base `Y.left` and point `Y.hom`. -/
private theorem sliceEssSurj (T : Over CSpec) : (bigSiteSliceFunctorOver T).EssSurj where
  mem_essImage Y := ⟨⟨Over.forget T |>.obj Y, slicePtObj T Y.hom⟩, ⟨Iso.refl Y⟩⟩

/-- The slice functor from the Grothendieck construction of `h_T` to the slice
category over `T` is an equivalence of categories. -/
private theorem sliceIsEquivalence (T : Over CSpec) :
    (bigSiteSliceFunctorOver T).IsEquivalence := by
  haveI := sliceFaithful T
  haveI := sliceFull T
  haveI := sliceEssSurj T
  exact {}

/-- Composing the slice functor to `Over T` with the iterated slice forward
functor gives the slice functor to schemes over `T.left`. -/
private theorem sliceCompForward (T : Over CSpec) :
    bigSiteSliceFunctorOver T ⋙ Over.iteratedSliceForward T = bigSiteSliceFunctor T := by
  rfl

/-- Composing the slice functor to `Over T` with the forgetful functor to schemes
over `Spec C` gives the Grothendieck projection. -/
private theorem sliceCompForget (T : Over CSpec) :
    bigSiteSliceFunctorOver T ⋙ Over.forget T =
      Pseudofunctor.CoGrothendieck.forget (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)) := by
  rfl

/-- The Grothendieck construction of `h_T` has pullbacks, transported from the
slice category over `T` along the slice equivalence. -/
private theorem sliceHasPullbacks (T : Over CSpec) :
    HasPullbacks (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck := by
  haveI := sliceIsEquivalence T
  exact Adjunction.hasLimitsOfShape_of_equivalence (bigSiteSliceFunctorOver T)

/-- The slice functor to `Over T` preserves pullbacks, as an equivalence does. -/
private theorem slicePreservesPullbacks (T : Over CSpec) :
    PreservesLimitsOfShape WalkingCospan (bigSiteSliceFunctorOver T) := by
  haveI := sliceIsEquivalence T
  infer_instance

/-- The slice functor to `Over T` is continuous from the induced topology on the
Grothendieck construction of `h_T` to the slice site over `T`: continuity into a
slice site is tested after composing with the forgetful functor, which is the
continuous Grothendieck projection. -/
private theorem sliceIsContinuous (T : Over CSpec) :
    (bigSiteSliceFunctorOver T).IsContinuous
      ((Pseudofunctor.CoGrothendieck.forget
          (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).inducedTopology
        (Scheme.fppfTopology.over CSpec))
      ((Scheme.fppfTopology.over CSpec).over T) := by
  haveI := sliceHasPullbacks T
  haveI := slicePreservesPullbacks T
  apply Stacks.CategoryTheory.Functor.isContinuous_of_comp_overForget
  rw [sliceCompForget]
  exact CoverPreserving.of_isContinuous _ _ _

/-- Sections of a pulled-back finite locally free module form an additive
commutative group, being morphisms of modules. -/
noncomputable instance sectionsAddCommGroupInst (T : Over CSpec)
    (F : FiniteLocallyFreeSheaf T.left)
    (U : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck) :
    AddCommGroup (((bigSiteSliceFunctor T).op ⋙
      HodgeAtoms.VectorGroupScheme.sections F.obj).obj (op U)) :=
  inferInstanceAs (AddCommGroup
    ((Scheme.Modules.pullback ((bigSiteSliceFunctor T).obj U).hom).obj (𝟙_ T.left.Modules) ⟶
      (Scheme.Modules.pullback ((bigSiteSliceFunctor T).obj U).hom).obj F.obj))

/-- Sections of a pulled-back module are a module over the global functions: the
library `homModule` structure on morphisms of the two pulled-back modules. -/
noncomputable instance sectionsModuleInst (T : Over CSpec)
    (F : FiniteLocallyFreeSheaf T.left)
    (U : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck) :
    Module (Γ(U.base.left, ⊤))
      (((bigSiteSliceFunctor T).op ⋙
        HodgeAtoms.VectorGroupScheme.sections F.obj).obj (op U)) :=
  Stacks.AlgebraicGeometry.homModule
    ((Scheme.Modules.pullback ((bigSiteSliceFunctor T).obj U).hom).obj (𝟙_ T.left.Modules))
    ((Scheme.Modules.pullback ((bigSiteSliceFunctor T).obj U).hom).obj F.obj)

/-- Scalar multiplication on sections is postcomposition with `globalSectionsSmul`
on the pulled-back module: `homModule` scalar multiplication precomposes with
multiplication by the global function on the source module, and multiplication by
a global function is natural in the module. -/
theorem sectionsModule_smul (T : Over CSpec)
    (F : FiniteLocallyFreeSheaf T.left)
    (U : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck)
    (r : Γ(U.base.left, ⊤))
    (s : (((bigSiteSliceFunctor T).op ⋙
      HodgeAtoms.VectorGroupScheme.sections F.obj).obj (op U))) :
    r • s = s ≫ Scheme.Modules.globalSectionsSmul
      ((Scheme.Modules.pullback ((bigSiteSliceFunctor T).obj U).hom).obj F.obj) r := by
  have hEq : ∀ {Y : Scheme} (M : Y.Modules) (a : Γ(Y, ⊤)),
      Stacks.AlgebraicGeometry.globalSmul a M = M.globalSectionsSmul a := by
    intro Y M a
    ext W x
    rw [Stacks.AlgebraicGeometry.globalSmul_app, Scheme.Modules.globalSectionsSmul_app,
      Scheme.Modules.smul_apply]
    rfl
  have hsmul : r • s = Stacks.AlgebraicGeometry.globalSmul r
      ((Scheme.Modules.pullback ((bigSiteSliceFunctor T).obj U).hom).obj
        (𝟙_ T.left.Modules)) ≫ s :=
    rfl
  rw [hsmul, ← Stacks.AlgebraicGeometry.comp_globalSmul, hEq]
  rfl

/-- The additive group structure on sections over an opposite-category object. -/
noncomputable instance sectionsAddCommGroupInstOp (T : Over CSpec)
    (F : FiniteLocallyFreeSheaf T.left)
    (X : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieckᵒᵖ) :
    AddCommGroup (((bigSiteSliceFunctor T).op ⋙
      HodgeAtoms.VectorGroupScheme.sections F.obj).obj X) :=
  sectionsAddCommGroupInst T F X.unop

/-- The module structure on sections over an opposite-category object. -/
noncomputable instance sectionsModuleInstOp (T : Over CSpec)
    (F : FiniteLocallyFreeSheaf T.left)
    (X : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieckᵒᵖ) :
    Module (Γ(X.unop.base.left, ⊤))
      (((bigSiteSliceFunctor T).op ⋙
        HodgeAtoms.VectorGroupScheme.sections F.obj).obj X) :=
  sectionsModuleInst T F X.unop

/-- The pullback-module sections presheaf of a finite locally free module on `T`,
transported to the big fppf site of `h_T` along the slice functor, is a sheaf:
it is the pullback along the continuous slice functor to `Over T` of the
sections sheaf on the slice site. -/
@[blueprint "vector_quotient_sections_is_sheaf_big_site"]
theorem sectionsIsSheafBigSite (T : Over CSpec) (F : FiniteLocallyFreeSheaf T.left) :
    Presheaf.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget
          (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).inducedTopology
        (Scheme.fppfTopology.over CSpec))
      ((⟨fun U => Over.mk (pt (yoneda.obj T) U.fiber).left,
          fun f => Over.homMk f.base.left
            (congrArg CommaMorphism.left (hom_eq (yoneda.obj T) f.fiber)).symm,
          by intros; ext; rfl,
          by intros; ext; rfl⟩ :
          (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck ⥤ Over T.left).op ⋙
        HodgeAtoms.VectorGroupScheme.sections F.obj) := by
  show Presheaf.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget
          (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).inducedTopology
        (Scheme.fppfTopology.over CSpec))
      ((bigSiteSliceFunctor T).op ⋙ HodgeAtoms.VectorGroupScheme.sections F.obj)
  haveI := sliceIsContinuous T
  have h := HodgeAtoms.VectorGroupScheme.sections_isSheaf F.obj F.property
  have h2 := (bigSiteSliceFunctorOver T).op_comp_isSheaf_of_isSheaf
    ((Pseudofunctor.CoGrothendieck.forget
        (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).inducedTopology
      (Scheme.fppfTopology.over CSpec))
    ((Scheme.fppfTopology.over CSpec).over T) _ h
  exact h2

end HodgeAtoms.Stack
