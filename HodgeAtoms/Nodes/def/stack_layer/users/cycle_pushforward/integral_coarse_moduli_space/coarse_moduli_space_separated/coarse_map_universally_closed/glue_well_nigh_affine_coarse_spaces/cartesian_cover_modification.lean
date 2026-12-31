module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_scheme_family_local_lifting
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Two maps from a stack to an algebraic space admit a modification if their pullbacks along the
base changes of a jointly surjective étale family admit modifications. -/
@[blueprint "stack_modification_of_cartesian_etale_cover"]
theorem stack_modification_of_cartesian_etale_cover
    {X : StackInGroupoids.{u}} {M A : AlgSpace.{u}}
    (π : StackInGroupoids.Hom X (ofAlgSpace M))
    {I : Type u} (U : I → Scheme.{u}) (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M)
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCov : ∀ m : Points M.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    (W : I → StackInGroupoids.{u}) (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hCart : ∀ i, IsTwoCartesian (f i) (w i) π (ofPresheafHom (g i).hom))
    (k h : StackInGroupoids.Hom X (ofAlgSpace A))
    (hLoc : ∀ i, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((f i).vcomp k) ((f i).vcomp h))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification k h) := by
  classical
  -- The étale family, in the `IsEtaleSpaceHom` form needed for local lifting.
  have hgEt : ∀ i, IsEtaleSpaceHom (g i) := by
    intro i
    apply isEtaleSpaceHom_of_isPullback
    intro T t
    let rep := (hEt i).rep
    refine ⟨yoneda.obj (rep.pullback t), (AlgSpace.ofScheme.obj (rep.pullback t)).property,
      rep.fst t, yoneda.map (rep.snd t), rep.isPullback t, ?_⟩
    exact (holdsViaSome_etale_iff_scheme_etale_component (rep.snd t)).mpr
      ((hEt i).property_snd t)
  have hQ : ∀ i, ((AlgSpace.ofScheme.obj (U i)).obj).IsRepresentable := by
    intro i
    exact Functor.IsRepresentable.mk' (CategoryTheory.Iso.refl _)
  have hsurj : ∀ x : Points M.obj, ∃ (i : I) (y : Points ((AlgSpace.ofScheme.obj (U i)).obj)),
      Points.map (g i).hom y = x := by
    intro x
    obtain ⟨i, y, hy⟩ := hCov x
    exact ⟨i, y, hy⟩
  -- Local modifications give equality of the two composites on each `W i`, as strong
  -- transformations into the discrete stack of `A`.
  have hLocEq : ∀ i, (f i).vcomp k = (f i).vcomp h := by
    intro i
    obtain ⟨Γ⟩ := hLoc i
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq A.obj ((Γ.app ⟨op T⟩).toNatTrans.app x)
  -- Restricting a test object along a scheme morphism restricts its point in an
  -- algebraic space.
  have pt_pullback : ∀ {Y : StackInGroupoids.{u}} {Z : AlgSpace.{u}}
      (η : StackInGroupoids.Hom Y (ofAlgSpace Z)) {T T' : Scheme.{u}} (p : T' ⟶ T)
      (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
      pt Z.obj ((η.app ⟨op T'⟩).toFunctor.obj
        ((Y.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
        Z.obj.map p.op (pt Z.obj ((η.app ⟨op T⟩).toFunctor.obj x)) := by
    intro Y Z η T T' p x
    have h := hom_eq Z.obj (((η.naturality p.op.toLoc).hom.toNatTrans).app x)
    exact h.trans (pt_map Z.obj p _)
  -- A 2-Cartesian square lifts a pair consisting of an object of `X` and a lift of
  -- its image to `U i`, to an object of `W i` mapping to it.
  have lift_cart : ∀ (i : I) {T' : Scheme.{u}} (x' : X.toSchPseudofunctor.obj ⟨op T'⟩)
      (u' : T' ⟶ U i),
      pt M.obj ((π.app ⟨op T'⟩).toFunctor.obj x') = (g i).hom.app (op T') u' →
      ∃ (z : (W i).toSchPseudofunctor.obj ⟨op T'⟩),
        Nonempty (((f i).app ⟨op T'⟩).toFunctor.obj z ⟶ x') := by
    intro i T' x' u' hu'
    obtain ⟨⟨_hgs, _hgt, _hgb, apex, fst, snd, _comm, hequiv⟩, hapex, hfst, hsnd⟩ :=
      hCart i
    subst hapex
    have hfEq : fst = f i := eq_of_heq hfst
    have hsEq : snd = w i := eq_of_heq hsnd
    subst hfEq
    subst hsEq
    let uobj : (schemeStack (U i)).toSchPseudofunctor.obj ⟨op T'⟩ :=
      show ULift.{u + 1} (Discrete ((yoneda.obj (U i)).obj (op T'))) from ⟨⟨u'⟩⟩
    have hpt : pt M.obj ((π.app ⟨op T'⟩).toFunctor.obj x') =
        pt M.obj (((ofPresheafHom (g i).hom).app ⟨op T'⟩).toFunctor.obj uobj) := hu'
    let φM : ((π.app ⟨op T'⟩).toFunctor.obj x') ⟶
        (((ofPresheafHom (g i).hom).app ⟨op T'⟩).toFunctor.obj uobj) := homOfEq M.obj hpt
    have hIsoM : IsIso φM := (isGroupoid M.obj T').all_isIso φM
    let hiso : ((π.app ⟨op T'⟩).toFunctor.obj x') ≅
        (((ofPresheafHom (g i).hom).app ⟨op T'⟩).toFunctor.obj uobj) :=
      asIso φM
    let Ypair : CategoryTheory.Limits.CategoricalPullback
        ((π.app ⟨op T'⟩).toFunctor)
        (((ofPresheafHom (g i).hom).app ⟨op T'⟩).toFunctor) := ⟨x', uobj, hiso⟩
    obtain ⟨z, ⟨e⟩⟩ := (hequiv (op T')).essSurj.mem_essImage Ypair
    exact ⟨z, ⟨e.hom.fst⟩⟩
  -- Pointwise equality into `A` for a test object of `X`.
  have hMain : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      pt A.obj ((k.app ⟨op T⟩).toFunctor.obj x) =
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    have hcover := etaleSchemeFamily_localLifting (fun i => AlgSpace.ofScheme.obj (U i)) g
      hQ hgEt hsurj T (pt M.obj ((π.app ⟨op T⟩).toFunctor.obj x))
    refine ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A.obj).mp
      A.property.isSheaf _ hcover).isSeparatedFor.ext ?_
    intro T' p hp
    obtain ⟨i, hi⟩ : ∃ i, (Presheaf.imageSieve (g i).hom
        (pt M.obj ((π.app ⟨op T⟩).toFunctor.obj x))) p := by
      rw [iSup, Sieve.sSup_apply] at hp
      obtain ⟨S, ⟨i, rfl⟩, hi⟩ := hp
      exact ⟨i, hi⟩
    obtain ⟨t', ht'⟩ := hi
    obtain ⟨Γ⟩ := hLoc i
    have hπx' : pt M.obj ((π.app ⟨op T'⟩).toFunctor.obj
        ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
        (g i).hom.app (op T') t' := by
      rw [pt_pullback π p x]
      exact ht'.symm
    obtain ⟨z, ⟨hz⟩⟩ := lift_cart i
      ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) t' hπx'
    have hzmod : pt A.obj ((k.app ⟨op T'⟩).toFunctor.obj
        (((f i).app ⟨op T'⟩).toFunctor.obj z)) =
        pt A.obj ((h.app ⟨op T'⟩).toFunctor.obj
          (((f i).app ⟨op T'⟩).toFunctor.obj z)) :=
      hom_eq A.obj ((Γ.app ⟨op T'⟩).toNatTrans.app z)
    have hkz : pt A.obj ((k.app ⟨op T'⟩).toFunctor.obj
        (((f i).app ⟨op T'⟩).toFunctor.obj z)) =
        pt A.obj ((k.app ⟨op T'⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) :=
      hom_eq A.obj (((k.app ⟨op T'⟩).toFunctor.map hz))
    have hhz : pt A.obj ((h.app ⟨op T'⟩).toFunctor.obj
        (((f i).app ⟨op T'⟩).toFunctor.obj z)) =
        pt A.obj ((h.app ⟨op T'⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) :=
      hom_eq A.obj (((h.app ⟨op T'⟩).toFunctor.map hz))
    calc A.obj.map p.op (pt A.obj ((k.app ⟨op T⟩).toFunctor.obj x))
        = pt A.obj ((k.app ⟨op T'⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) :=
          (pt_pullback k p x).symm
      _ = pt A.obj ((k.app ⟨op T'⟩).toFunctor.obj
            (((f i).app ⟨op T'⟩).toFunctor.obj z)) := hkz.symm
      _ = pt A.obj ((h.app ⟨op T'⟩).toFunctor.obj
            (((f i).app ⟨op T'⟩).toFunctor.obj z)) := hzmod
      _ = pt A.obj ((h.app ⟨op T'⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) := hhz
      _ = A.obj.map p.op (pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x)) :=
          pt_pullback h p x
  have hkh : k = h := strongTrans_eq_of_pt hMain
  subst hkh
  exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩

end HodgeAtoms.Stack
