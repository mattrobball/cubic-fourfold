module

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_section_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A point of the base changed bundle admits an upper chart presentation
evaluating its universal section at the given lower scheme point. -/
theorem regularSpecialization_upperChartPoint {X X' P : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'} {d : ℕ}
    (g : StackInGroupoids.Hom X' X) (hg : IsClosedImmersion g)
    {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    (U : AlgebraicVectorBundleTotalSpaceZeroSection X' hX' d (stackFiniteLocallyFree_pullback g L))
    (t : StackInGroupoids.Hom U.total V.total) (f : StackInGroupoids.Hom U.total P)
    (π : StackInGroupoids.Hom P V.total) (Z : ClosedSubstack P)
    (ht : t.vcomp V.proj = U.proj.vcomp g)
    (hs : ∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      HEq (V.universal.1 (op ((map t).obj y))) (U.universal.1 (op y)))
    (hf : f.IsFiberwiseEquiv)
    (e : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp π) t))
    {c : X'.toSchPseudofunctor.CoGrothendieck} {z : X.toSchPseudofunctor.CoGrothendieck}
    (α : (map g).obj c ⟶ z) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj ((totalSpaceScheme z.base).obj (L.pullback z))
    ∀ {S : Scheme.{0}} (p : P.toSchPseudofunctor.obj ⟨op S⟩)
      (y : V.total.toSchPseudofunctor.obj ⟨op S⟩)
      (_ : (π.app ⟨op S⟩).toFunctor.obj p ⟶ y)
      (a : (map V.proj).obj ⟨S, y⟩ ⟶ z) (φ : Over.mk a.base ⟶ Y),
      V.universal.1 (op ⟨S, y⟩) = bundleChartSection L a φ →
      ∀ (u : S ⟶ c.base), u ≫ α.base = a.base →
      ∃ w : U.total.toSchPseudofunctor.obj ⟨op S⟩,
        let x := (map U.proj).obj ⟨S, w⟩
        ∃ β : x ⟶ c, ∃ ψ : Over.mk ((map g).map β ≫ α).base ⟶ Y,
          ψ.left = φ.left ∧ U.universal.1 (op ⟨S, w⟩) = bundleChartSection L ((map g).map β ≫ α) ψ ∧
          (Z.objects.prop ⟨op S⟩ p ↔ (Z.inverseImage f).objects.prop ⟨op S⟩ w) := by
  intro Y S p y j a φ ha u hu
  obtain ⟨e⟩ := e
  let := (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).mp hf S
  let w := (f.app ⟨op S⟩).toFunctor.objPreimage p
  let i : (f.app ⟨op S⟩).toFunctor.obj w ≅ p := (f.app ⟨op S⟩).toFunctor.objObjPreimageIso p
  let W : U.total.toSchPseudofunctor.CoGrothendieck := ⟨S, w⟩
  let x := (map U.proj).obj W
  let b : (map t).obj W ⟶ ⟨S, y⟩ := (ι V.total.toSchPseudofunctor S).map
    (((e.inv.as.app ⟨op S⟩).toNatTrans.app w) ≫ (π.app ⟨op S⟩).toFunctor.map i.hom ≫ j)
  let r := (map V.proj).map b
  let φ' : Over.mk (r ≫ a).base ⟶ Y :=
    (Over.homMk r.base rfl : Over.mk (r ≫ a).base ⟶ Over.mk a.base) ≫ φ
  have hφ : φ'.left = φ.left := Category.id_comp _
  have hr : V.universal.1 (op ((map t).obj W)) = bundleChartSection L (r ≫ a) φ' := by
    refine (V.universal.2 b.op).symm.trans ?_
    rw [ha]
    exact map_bundleChartSection L r a φ
  have ht' : ((map V.proj).obj ((map t).obj W)).fiber = ((map g).obj x).fiber :=
    congrArg (fun q : StackInGroupoids.Hom U.total X => (q.app ⟨op S⟩).toFunctor.obj w) ht
  have hu' : u ≫ α.base = (r ≫ a).base := hu.trans (Category.id_comp a.base).symm
  obtain ⟨β, ψ, hψ, hm⟩ := regularSpecialization_upperSectionLift g hg L α x
    (U.universal.1 (op W)) _ ht' _ (hs W) (r ≫ a) φ' hr u hu'
  refine ⟨w, β, ψ, hψ.trans hφ, hm, ?_⟩
  rw [Z.mem_inverseImage_iff]
  have h := Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
  exact ⟨fun h₁ => h.of_iso i.symm h₁, fun h₁ => h.of_iso i h₁⟩

end HodgeAtoms.Stack
