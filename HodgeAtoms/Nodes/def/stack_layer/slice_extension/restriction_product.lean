module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_equality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf

/-! # The slice extension of a restriction is a product

Let `G` be a pseudofunctor on schemes. Its restriction to schemes over `S`, extended
back to all schemes, is the product of `G` and `S`: over a scheme `T` its objects are the pairs of
a morphism `T ⟶ S` and an object of `G` over `T`. -/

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

/-- Two maps out of a slice extension are isomorphic when their restrictions along the slice
inclusion are. -/
theorem nonempty_iso_of_sliceInclusion_restriction {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ res[S,sliceExtension F]} (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    {g₁ g₂ : sliceExtension F ⟶ V} (h : Nonempty (i ≫ res₁[S,g₁] ≅ i ≫ res₁[S,g₂])) :
    Nonempty (g₁ ≅ g₂) := by
  obtain ⟨e⟩ := h
  obtain ⟨α₁, h₁, n₁⟩ := contact_slice_forget_iso hi g₁ _ (Iso.refl _)
  obtain ⟨α₂, h₂, n₂⟩ := contact_slice_forget_iso hi g₂ _ e.symm
  let η : Pseudofunctor.CoGrothendieck.map g₁ ≅ Pseudofunctor.CoGrothendieck.map g₂ :=
    NatIso.ofComponents (fun x => (α₁ x).symm ≪≫ α₂ x) (fun {x y} a => by
      have k₁ := n₁ a
      have k₂ := n₂ a
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, ← k₂,
        Iso.eq_inv_comp, ← Category.assoc, ← k₁, Category.assoc, Iso.hom_inv_id_assoc])
  refine strongTransIso_of_mapIso g₁ g₂ η (fun x => ?_)
  have hb : (α₁ x).inv.base ≫ (α₁ x).hom.base = 𝟙 _ :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base (α₁ x).inv_hom_id
  rw [h₁ x, ← h₂ x] at hb
  exact hb

/-- Restricting to schemes over `S` and extending back to all schemes gives the product of `G`
and `S`. -/
theorem sliceExtension_restriction_product (G : SchPseudofunctor.{0}) (S : Scheme.{0})
    {i : res[S,G] ⟶ res[S,sliceExtension res[S,G]]}
    (hi : IsSliceInclusion.{1, 0, 0, 1} res[S,G] i)
    (b : sliceExtension res[S,G] ⟶ G) (hb : Nonempty (i ≫ res₁[S,b] ≅ 𝟙 res[S,G])) :
    ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[b,T].prod' fib[sliceToBase res[S,G],T]).IsEquivalence := by
  obtain ⟨e⟩ := hb
  rintro ⟨⟨T⟩⟩
  have hJ (g : T ⟶ S) : (inclFibre (F := res[S,G]) T g ⋙ fib[b,⟨op T⟩]).IsEquivalence := by
    have h0 : (fib[i,⟨op (Over.mk g)⟩] ⋙ fib[b,⟨op T⟩]).IsEquivalence :=
      @Functor.isEquivalence_of_iso _ _ _ _ (𝟭 _) _
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op (Over.mk g)⟩)).symm
        (inferInstanceAs (𝟭 (G.obj ⟨op T⟩)).IsEquivalence)
    rw [hi.choose (Over.mk g)] at h0
    exact h0
  have ex (x : (totalProj res[S,G]).Fiber T) :
      ∃ (g : T ⟶ S) (y : res[S,G].obj ⟨op (Over.mk g)⟩), x = (inclFibre T g).obj y :=
    ⟨_, _, (SliceExtension.mk_eta x).symm⟩
  have key (x y : (totalProj res[S,G]).Fiber T) (h : SliceExtension.g x = SliceExtension.g y) :
      Function.Bijective (fun f : x ⟶ y => fib[b,⟨op T⟩].map f) := by
    obtain ⟨g, x, rfl⟩ := ex x
    obtain ⟨g', y, rfl⟩ := ex y
    obtain rfl : g = g' := h
    have := hJ g
    refine ⟨fun f f' hf => ?_, fun m => ?_⟩
    · obtain ⟨f, rfl⟩ := (inclFibre T g).map_surjective f
      obtain ⟨f', rfl⟩ := (inclFibre T g).map_surjective f'
      exact congrArg (inclFibre T g).map
        ((inclFibre (F := res[S,G]) T g ⋙ fib[b,⟨op T⟩]).map_injective hf)
    · obtain ⟨f, hf⟩ := (inclFibre (F := res[S,G]) T g ⋙ fib[b,⟨op T⟩]).map_surjective m
      exact ⟨(inclFibre T g).map f, hf⟩
  refine { faithful := ⟨fun {x y f f'} hf => ?_⟩, full := ⟨fun {x y} m => ?_⟩,
           essSurj := ⟨fun z => ?_⟩ }
  · exact (key x y (SliceExtension.g_eq_of_hom f)).1 (congrArg Prod.fst hf)
  · have h : SliceExtension.g (show (totalProj res[S,G]).Fiber T from x) =
        SliceExtension.g (show (totalProj res[S,G]).Fiber T from y) :=
      Discrete.eq_of_hom (X := (fib[sliceToBase res[S,G],⟨op T⟩].obj x).down)
        (Y := (fib[sliceToBase res[S,G],⟨op T⟩].obj y).down) m.2
    obtain ⟨f, hf⟩ := (key x y h).2 m.1
    exact ⟨f, CategoryTheory.Prod.hom_ext hf (IsDiscrete.subsingleton _ _ |>.elim _ _)⟩
  · have := hJ z.2.down.as
    obtain ⟨y, ⟨ε⟩⟩ := Functor.EssSurj.mem_essImage
      (inclFibre (F := res[S,G]) T z.2.down.as ⋙ fib[b,⟨op T⟩]) z.1
    exact ⟨(inclFibre T z.2.down.as).obj y, ⟨Iso.prod ε (Iso.refl z.2)⟩⟩

/-- The map of slice extensions given by the restriction of `π : E ⟶ G` is the product of `π` and
the identity of `S`, on the first coordinate. -/
theorem sliceExtensionMap_restriction_iso {E G : SchPseudofunctor.{0}} (π : E ⟶ G) (S : Scheme.{0})
    {i : res[S,E] ⟶ res[S,sliceExtension res[S,E]]}
    (hi : IsSliceInclusion.{1, 0, 0, 1} res[S,E] i)
    {j : res[S,G] ⟶ res[S,sliceExtension res[S,G]]}
    (hj : IsSliceInclusion.{1, 0, 0, 1} res[S,G] j)
    (c : sliceExtension res[S,E] ⟶ E) (hc : Nonempty (i ≫ res₁[S,c] ≅ 𝟙 res[S,E]))
    (b : sliceExtension res[S,G] ⟶ G) (hb : Nonempty (j ≫ res₁[S,b] ≅ 𝟙 res[S,G])) :
    Nonempty (sliceExtensionMap res₁[S,π] ≫ b ≅ c ≫ π) := by
  obtain ⟨hc⟩ := hc
  obtain ⟨hb⟩ := hb
  have comp {A B C : SchPseudofunctor.{0}} (f : A ⟶ B) (g : B ⟶ C) :
      res₁[S,f ≫ g] = res₁[S,f] ≫ res₁[S,g] := rfl
  refine nonempty_iso_of_sliceInclusion_restriction hi ⟨?_⟩
  rw [comp, comp]
  exact (α_ i _ _).symm ≪≫
    eqToIso (congrArg (· ≫ res₁[S,b]) (sliceExtensionMap_comp_inclusion hi hj res₁[S,π])) ≪≫
    α_ _ j _ ≪≫ whiskerLeftIso _ hb ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso hc.symm _ ≪≫ α_ i _ _

/-- A map of slice extensions commutes with the structure maps to `S`. -/
theorem sliceExtensionMap_comp_sliceToBase {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : F ⟶ H) :
    (sliceExtensionMap α).vcomp (sliceToBase H) = sliceToBase F :=
  strongTrans_ofPresheaf_ext _ _ (fun a x => sliceExtensionMap_app_g α a.as.unop x)

end HodgeAtoms.Stack
