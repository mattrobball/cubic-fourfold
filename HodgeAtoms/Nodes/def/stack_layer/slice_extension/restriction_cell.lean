module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_equality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_two_cell
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Values of maps between slice extensions

A map between the slice extensions of two pseudofunctors over `S` is given, up to isomorphism, by
its restriction to schemes over `S`. We compute its values on the objects given over a structure
map to `S`, and those of the square it forms with a map of pseudofunctors on all schemes. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "res[" S "," G "]" =>
  Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) G
local notation "res₁[" S "," f "]" =>
  Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (Over.forget S))) f

/-- The value of the isomorphism given by an equality of maps. -/
private theorem eqToHom_app_app {S : Scheme.{0}} {F K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {a a' : F ⟶ K} (h : a = a') (T : LocallyDiscrete (Over S)ᵒᵖ) (x : F.obj T) :
    ((eqToIso h).hom.as.app T).toNatTrans.app x =
      eqToHom (congrArg (fun m => fib[m,T].obj x) h) := by
  subst h
  rfl

/-- Let `p` be a map of slice extensions whose restriction is identified by `κ` with `q : F ⟶ H`,
and let `b` be a map out of the slice extension of `H` whose restriction is identified with `d`.
Then the restriction of `p` followed by `b` is identified with `q` followed by `d`. -/
theorem exists_restriction_comp_iso {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ res[S,sliceExtension F]} {j : H ⟶ res[S,sliceExtension H]}
    (q : F ⟶ H) (p : sliceExtension F ⟶ sliceExtension H) (κ : i ≫ res₁[S,p] ≅ q ≫ j)
    (b : sliceExtension H ⟶ V) (d : H ⟶ res[S,V]) (e : j ≫ res₁[S,b] ≅ d) :
    ∃ e' : i ≫ res₁[S,p ≫ b] ≅ q ≫ d,
      ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        (e'.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ =
          fib[b,⟨op T⟩].map ((κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
            (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (fib[q,⟨op (Over.mk g)⟩].obj ξ) := by
  refine ⟨(α_ i res₁[S,p] res₁[S,b]).symm ≪≫ whiskerRightIso κ res₁[S,b] ≪≫ α_ q j res₁[S,b] ≪≫
    whiskerLeftIso q e, fun T g ξ => ?_⟩
  refine (Category.id_comp _).trans ?_
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- The values of a map of slice extensions on the objects of the slice are the values of its
restriction. -/
theorem exists_sliceExtension_map_value {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (hH : IsGroupoidValued (sliceExtension H))
    {i : F ⟶ res[S,sliceExtension F]} {j : H ⟶ res[S,sliceExtension H]}
    (q : F ⟶ H) (p : sliceExtension F ⟶ sliceExtension H) (κ : i ≫ res₁[S,p] ≅ q ≫ j)
    (hi₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
      fib[i,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ)
    (hj₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : H.obj ⟨op (Over.mk g)⟩),
      fib[j,⟨op (Over.mk g)⟩].obj A = (inclFibre T g).obj A) :
    ∃ εp : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        fib[p,⟨op T⟩].obj ((inclFibre T g).obj ξ) ≅
          (inclFibre T g).obj (fib[q,⟨op (Over.mk g)⟩].obj ξ),
      ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        (εp T g ξ).hom = fib[p,⟨op T⟩].map (eqToHom (hi₀ T g ξ).symm) ≫
          (κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ eqToHom (hj₀ T g _) := by
  refine ⟨fun T g ξ => @asIso _ _ _ _ (fib[p,⟨op T⟩].map (eqToHom (hi₀ T g ξ).symm) ≫
    (κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ eqToHom (hj₀ T g _)) ?_, fun T g ξ => rfl⟩
  exact (hH T).all_isIso _

/-- The slice extension of `q` restricts to `q`, and its values on the objects of the slice are
equal to those of `q`. -/
theorem exists_sliceExtensionMap_square {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ res[S,sliceExtension F]} (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    {j : H ⟶ res[S,sliceExtension H]} (hj : IsSliceInclusion.{1, 0, 0, 1} H j) (q : F ⟶ H)
    (hi₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
      fib[i,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ)
    (hj₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : H.obj ⟨op (Over.mk g)⟩),
      fib[j,⟨op (Over.mk g)⟩].obj A = (inclFibre T g).obj A) :
    ∃ κ : i ≫ res₁[S,sliceExtensionMap q] ≅ q ≫ j,
      ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        fib[sliceExtensionMap q,⟨op T⟩].map (eqToHom (hi₀ T g ξ).symm) ≫
            (κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ eqToHom (hj₀ T g _) =
          eqToHom (sliceMap_obj_inclFibre_eq q T g ξ) := by
  have hc := sliceExtensionMap_comp_inclusion hi hj q
  refine ⟨eqToIso hc, fun T g ξ => ?_⟩
  have h1 := eqToHom_app_app hc ⟨op (Over.mk g)⟩ ξ
  rw [h1, eqToHom_map]
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- Let `π'` be a map of slice extensions whose restriction is identified by `κ` with the
restriction of `π : E ⟶ G`, and let `c` and `b` map the slice extensions back to `E` and `G`, with
values `εc` and `εb`. The square formed by these maps commutes, by an isomorphism which is given on
the objects of the slice by `κ`. -/
theorem exists_restriction_cell_values {E G : SchPseudofunctor.{0}} (π : E ⟶ G) (S : Scheme.{0})
    {i : res[S,E] ⟶ res[S,sliceExtension res[S,E]]}
    (hi : IsSliceInclusion.{1, 0, 0, 1} res[S,E] i)
    {j : res[S,G] ⟶ res[S,sliceExtension res[S,G]]}
    (π' : sliceExtension res[S,E] ⟶ sliceExtension res[S,G])
    (κ : i ≫ res₁[S,π'] ≅ res₁[S,π] ≫ j)
    (c : sliceExtension res[S,E] ⟶ E) (hc : i ≫ res₁[S,c] ≅ 𝟙 res[S,E])
    (b : sliceExtension res[S,G] ⟶ G) (hb : j ≫ res₁[S,b] ≅ 𝟙 res[S,G])
    (hi₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (x : res[S,E].obj ⟨op (Over.mk g)⟩),
      fib[i,⟨op (Over.mk g)⟩].obj x = (inclFibre T g).obj x)
    (hj₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : res[S,G].obj ⟨op (Over.mk g)⟩),
      fib[j,⟨op (Over.mk g)⟩].obj A = (inclFibre T g).obj A)
    (εc : ∀ (T : Scheme.{0}) (g : T ⟶ S) (x : res[S,E].obj ⟨op (Over.mk g)⟩),
      fib[c,⟨op T⟩].obj ((inclFibre T g).obj x) ⟶ (x : E.obj ⟨op T⟩))
    (hεc : ∀ (T : Scheme.{0}) (g : T ⟶ S) (x : res[S,E].obj ⟨op (Over.mk g)⟩),
      εc T g x = fib[c,⟨op T⟩].map (eqToHom (hi₀ T g x).symm) ≫
        (hc.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x)
    (εb : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : res[S,G].obj ⟨op (Over.mk g)⟩),
      fib[b,⟨op T⟩].obj ((inclFibre T g).obj A) ⟶ (A : G.obj ⟨op T⟩))
    (hεb : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : res[S,G].obj ⟨op (Over.mk g)⟩),
      εb T g A = fib[b,⟨op T⟩].map (eqToHom (hj₀ T g A).symm) ≫
        (hb.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app A) :
    ∃ e : π' ≫ b ≅ c ≫ π, ∀ (T : Scheme.{0}) (g : T ⟶ S) (x : res[S,E].obj ⟨op (Over.mk g)⟩),
      (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj x) ≫
          fib[π,⟨op T⟩].map (εc T g x) =
        fib[b,⟨op T⟩].map (fib[π',⟨op T⟩].map (eqToHom (hi₀ T g x).symm) ≫
          (κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x ≫ eqToHom (hj₀ T g _)) ≫
          εb T g (fib[res₁[S,π],⟨op (Over.mk g)⟩].obj x) := by
  obtain ⟨e', he'⟩ := exists_restriction_comp_iso res₁[S,π] π' κ b (𝟙 res[S,G]) hb
  let k : i ≫ res₁[S,c ≫ π] ≅ 𝟙 res[S,E] ≫ res₁[S,π] :=
    (α_ i res₁[S,c] res₁[S,π]).symm ≪≫ whiskerRightIso hc res₁[S,π]
  obtain ⟨e, he⟩ := exists_iso_of_sliceInclusion_restriction hi
    (e' ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫ k.symm)
  refine ⟨e, fun T g x => ?_⟩
  -- The value of `e` on the image of the inclusion.
  have h1 : (e.hom.as.app ⟨op T⟩).toNatTrans.app (fib[i,⟨op (Over.mk g)⟩].obj x) ≫
      fib[π,⟨op T⟩].map ((hc.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x) =
        (e'.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x := by
    have hk : (k.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x =
        fib[π,⟨op T⟩].map ((hc.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x) :=
      Category.id_comp _
    have hkk : (k.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x ≫
        (k.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x = 𝟙 _ :=
      congrArg (fun t => (t.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x) k.inv_hom_id
    have h3 : ((e' ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫ k.symm).hom.as.app
        ⟨op (Over.mk g)⟩).toNatTrans.app x =
        (e'.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x ≫
          (k.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app x := by
      refine congrArg (_ ≫ ·) ?_
      exact (Category.id_comp _).trans (Category.id_comp _)
    rw [he T g x, h3, ← hk]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hkk).trans (Category.comp_id _))
  -- Move it to the canonical form of the object.
  have hn : fib[b,⟨op T⟩].map (fib[π',⟨op T⟩].map (eqToHom (hi₀ T g x).symm)) ≫
      (e.hom.as.app ⟨op T⟩).toNatTrans.app (fib[i,⟨op (Over.mk g)⟩].obj x) =
      (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj x) ≫
        fib[π,⟨op T⟩].map (fib[c,⟨op T⟩].map (eqToHom (hi₀ T g x).symm)) :=
    (e.hom.as.app ⟨op T⟩).toNatTrans.naturality (eqToHom (hi₀ T g x).symm)
  have h4 : fib[b,⟨op T⟩].map (eqToHom (hj₀ T g (fib[res₁[S,π],⟨op (Over.mk g)⟩].obj x))) ≫
      fib[b,⟨op T⟩].map (eqToHom (hj₀ T g (fib[res₁[S,π],⟨op (Over.mk g)⟩].obj x)).symm) = 𝟙 _ := by
    refine (fib[b,⟨op T⟩].map_comp _ _).symm.trans ?_
    rw [eqToHom_trans]
    exact CategoryTheory.Functor.map_id _ _
  have h5 := congrArg (· ≫ (hb.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app
    (fib[res₁[S,π],⟨op (Over.mk g)⟩].obj x)) h4
  rw [hεc, hεb, CategoryTheory.Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h1.trans (he' T g x))).trans ?_)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans (h5.trans (Category.id_comp _))).symm

end HodgeAtoms.Stack
