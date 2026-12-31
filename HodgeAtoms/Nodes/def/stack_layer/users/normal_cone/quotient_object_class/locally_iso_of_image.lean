module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_2
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso
import TauCeti.CategoryTheory.Sites.Abelian.LocallySurjective
import TauCeti.CategoryTheory.Sites.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Locally isomorphic quotient objects

Two objects of a quotient `[B/A](U)` are locally isomorphic as soon as the difference of the images
in `B` of any two local sections of their torsors lies locally in the image of `A`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- Let `x` and `y` be objects of `[B/A](U)` such that for all sections of their torsors over the
same object the difference of the images in `B` lies locally in the image of `d`. Then there is a
covering sieve of `U` on whose arrows the restrictions of `x` and `y` are isomorphic. -/
theorem quotientObject_locally_iso_of_imageSieve (U : C) (x y : sliceQuotientObjects J A B d U)
    (hxy : ∀ ⦃V : C⦄ (g : V ⟶ U) (px : x.torsor.sheaf.obj.obj (op (Over.mk g)))
      (py : y.torsor.sheaf.obj.obj (op (Over.mk g))),
      Presheaf.imageSieve d.hom ((x.toB (Over.mk g) px : B.obj.obj (op V)) -
        (y.toB (Over.mk g) py : B.obj.obj (op V))) ∈ J V) :
    ∃ S : Sieve U, S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
        Nonempty (QuotientObject.pullback J A B d g x ≅ QuotientObject.pullback J A B d g y) := by
  classical
  -- Helper: a global section of `z.torsor` over `Over.mk (𝟙 W)` yields a trivialization of `z`.
  have trivOfSec : ∀ {W : C} (z : sliceQuotientObjects J A B d W)
      (p : z.torsor.sheaf.obj.obj (op (Over.mk (𝟙 W)))),
      QuotientObject.Trivialization J A B d W z (z.toB (Over.mk (𝟙 W)) p) := by
    intro W z p
    let hT : IsTerminal (Over.mk (𝟙 W)) := Over.mkIdTerminal
    let sec : z.torsor.sheaf.obj.sections :=
      ⟨fun T => z.torsor.sheaf.obj.map (hT.from T.unop).op p, fun {T T'} φ => by
        rw [← ConcreteCategory.comp_apply, ← z.torsor.sheaf.obj.map_comp]
        exact congrArg (fun k => z.torsor.sheaf.obj.map k p)
          (Quiver.Hom.unop_inj (hT.hom_ext _ _))⟩
    let i := (Sheaf.Torsor.trivialHomEquiv z.torsor).symm sec
    refine ⟨asIso i, fun T c => ?_⟩
    rw [asIso_hom, Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, z.equivariant, z.toB_natural]
    exact congrArg (fun k => ((J.overPullback AddCommGrpCat W).map d).hom.app (op T) c +
      z.toB T (z.torsor.sheaf.obj.map k p)) (Quiver.Hom.unop_inj (hT.hom_ext _ _))
  -- Target sieve of morphisms `g : V ⟶ U` along which `x` and `y` become isomorphic.
  let S : Sieve U :=
    { arrows := fun V g =>
        Nonempty (QuotientObject.pullback J A B d g x ≅ QuotientObject.pullback J A B d g y)
      downward_closed := by
        rintro V W g ⟨e⟩ h
        exact ⟨(QuotientObject.pullbackCompIso J A B d h g).app x ≪≫
          (QuotientObject.pullbackFunctor J A B d h).mapIso e ≪≫
          ((QuotientObject.pullbackCompIso J A B d h g).app y).symm⟩ }
  refine ⟨S, ?_, fun V g hg => hg⟩
  -- Covering sieve `S₀ ∈ J U` over which both `x.torsor` and `y.torsor` have sections.
  let top : Over U := Over.mk (𝟙 U)
  let Sx₀ : Sieve top := Sieve.ofObjects
    (fun W : {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))} ↦ W.val) top
  let Sy₀ : Sieve top := Sieve.ofObjects
    (fun W : {W : Over U // Nonempty (y.torsor.sheaf.obj.obj (op W))} ↦ W.val) top
  let Sx : Sieve U := Sieve.overEquiv top Sx₀
  let Sy : Sieve U := Sieve.overEquiv top Sy₀
  have hSx : Sx ∈ J U := (GrothendieckTopology.mem_over_iff J Sx₀).mp (x.torsor.coversTop top)
  have hSy : Sy ∈ J U := (GrothendieckTopology.mem_over_iff J Sy₀).mp (y.torsor.coversTop top)
  have hS₀ : Sx ⊓ Sy ∈ J U := J.intersection_covering hSx hSy
  -- Show `S ∈ J U` by transitivity along `Sx ⊓ Sy`.
  refine J.transitive hS₀ S ?_
  rintro V g ⟨hxg, hyg⟩
  have hasPx : Nonempty (x.torsor.sheaf.obj.obj (op (Over.mk g))) := by
    have hf₀ : Sx₀ (Over.homMk g : Over.mk (g ≫ top.hom) ⟶ top) :=
      (Sieve.overEquiv_iff Sx₀ g).mp hxg
    rcases hf₀ with ⟨⟨W, ⟨w⟩⟩, ⟨h⟩⟩
    let i : Over.mk g ⟶ Over.mk (g ≫ top.hom) := Over.homMk (𝟙 V) (by simp [top])
    exact ⟨x.torsor.sheaf.obj.map (i ≫ h).op w⟩
  have hasPy : Nonempty (y.torsor.sheaf.obj.obj (op (Over.mk g))) := by
    have hf₀ : Sy₀ (Over.homMk g : Over.mk (g ≫ top.hom) ⟶ top) :=
      (Sieve.overEquiv_iff Sy₀ g).mp hyg
    rcases hf₀ with ⟨⟨W, ⟨w⟩⟩, ⟨h⟩⟩
    let i : Over.mk g ⟶ Over.mk (g ≫ top.hom) := Over.homMk (𝟙 V) (by simp [top])
    exact ⟨y.torsor.sheaf.obj.map (i ≫ h).op w⟩
  obtain ⟨px⟩ := hasPx
  obtain ⟨py⟩ := hasPy
  let bx : B.obj.obj (op V) := x.toB (Over.mk g) px
  let by_ : B.obj.obj (op V) := y.toB (Over.mk g) py
  refine J.superset_covering ?_ (hxy g px py)
  rintro W h ⟨a, ha⟩
  change Nonempty (QuotientObject.pullback J A B d (h ≫ g) x ≅
    QuotientObject.pullback J A B d (h ≫ g) y)
  let x' := QuotientObject.pullback J A B d (h ≫ g) x
  let y' := QuotientObject.pullback J A B d (h ≫ g) y
  let m : (Over.map (h ≫ g)).obj (Over.mk (𝟙 W)) ⟶ Over.mk g :=
    Over.homMk h (by simp)
  let px' : x'.torsor.sheaf.obj.obj (op (Over.mk (𝟙 W))) :=
    x.torsor.sheaf.obj.map m.op px
  let py' : y'.torsor.sheaf.obj.obj (op (Over.mk (𝟙 W))) :=
    y.torsor.sheaf.obj.map m.op py
  have hbx' : (x'.toB (Over.mk (𝟙 W)) px' : B.obj.obj (op W)) = B.obj.map h.op bx :=
    (x.toB_natural m px).symm
  have hby' : (y'.toB (Over.mk (𝟙 W)) py' : B.obj.obj (op W)) = B.obj.map h.op by_ :=
    (y.toB_natural m py).symm
  have hdiff : (x'.toB (Over.mk (𝟙 W)) px' : (B.over W).obj.obj (op (Over.mk (𝟙 W)))) -
      y'.toB (Over.mk (𝟙 W)) py' =
      ((J.overPullback AddCommGrpCat W).map d).hom.app (op (Over.mk (𝟙 W))) a := by
    change (x'.toB (Over.mk (𝟙 W)) px' : B.obj.obj (op W)) -
        (y'.toB (Over.mk (𝟙 W)) py' : B.obj.obj (op W)) = d.hom.app (op W) a
    rw [hbx', hby']
    exact ((B.obj.map h.op).hom.map_sub bx by_).symm.trans ha.symm
  exact ((abelianQuotientStack_trivialObjects J A B d W).1
    (x'.toB (Over.mk (𝟙 W)) px') (y'.toB (Over.mk (𝟙 W)) py') x' y'
    (trivOfSec x' px') (trivOfSec y' py')).mpr ⟨a, hdiff⟩

end HodgeAtoms.Stack
