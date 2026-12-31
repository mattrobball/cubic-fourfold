module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {F G H K : SchPseudofunctor.{u}} (f : F ⟶ H) (g : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G)
  (e : a ≫ f ≅ b ≫ g)

/-- If `a` and `g` are fully faithful over `X`, and every point of `F` over `X` whose image in `H`
comes from `G` is isomorphic to a point `a k`, then the map `(a, b)` to the 2-fibre product is an
equivalence over `X`. -/
theorem isEquivalence_lift_app_of_fst (X : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (ha₁ : (a.app X).toFunctor.Full) (ha₂ : (a.app X).toFunctor.Faithful)
    (hg₁ : (g.app X).toFunctor.Full) (hg₂ : (g.app X).toFunctor.Faithful)
    (hs : ∀ (x : F.obj X) (y : G.obj X),
      Nonempty ((f.app X).toFunctor.obj x ≅ (g.app X).toFunctor.obj y) →
        ∃ k : K.obj X, Nonempty ((a.app X).toFunctor.obj k ≅ x)) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g a b e).app X).toFunctor.IsEquivalence := by
  change (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g a b e X).IsEquivalence
  refine { faithful := ⟨fun {x y} m n h => ?_⟩, full := ⟨fun {x y} h => ?_⟩, essSurj := ⟨fun p => ?_⟩ }
  · exact (a.app X).toFunctor.map_injective (congrArg (fun m => m.fst) h)
  · have hm : (a.app X).toFunctor.map ((a.app X).toFunctor.preimage h.fst) = h.fst :=
      (a.app X).toFunctor.map_preimage h.fst
    refine ⟨(a.app X).toFunctor.preimage h.fst, CategoricalPullback.hom_ext hm ?_⟩
    apply (g.app X).toFunctor.map_injective
    have h1 := h.w
    have h2 := ((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g a b e X).map
      ((a.app X).toFunctor.preimage h.fst)).w
    exact (cancel_epi (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X x).hom).1
      (h2.symm.trans ((congrArg (fun m => (f.app X).toFunctor.map m ≫
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X y).hom) hm).trans h1))
  · obtain ⟨k, ⟨i⟩⟩ := hs p.fst p.snd ⟨p.iso⟩
    let β : (g.app X).toFunctor.obj ((b.app X).toFunctor.obj k) ≅
        (g.app X).toFunctor.obj p.snd :=
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X k).symm ≪≫
        (f.app X).toFunctor.mapIso i ≪≫ p.iso
    have hβ : (g.app X).toFunctor.map ((g.app X).toFunctor.preimage β.hom) = β.hom :=
      (g.app X).toFunctor.map_preimage β.hom
    refine ⟨k, ⟨CategoricalPullback.mkIso i ((g.app X).toFunctor.preimageIso β) ?_⟩⟩
    refine (Eq.trans (congrArg (fun m =>
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X k).hom ≫ m) hβ) ?_).symm
    exact (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X k).hom_inv_id_assoc
      ((f.app X).toFunctor.map i.hom ≫ p.iso.hom)

/-- If `b` and `f` are fully faithful over `X`, and every point of `G` over `X` whose image in `H`
comes from `F` is isomorphic to a point `b k`, then the map `(a, b)` to the 2-fibre product is an
equivalence over `X`. -/
theorem isEquivalence_lift_app_of_snd (X : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (hb₁ : (b.app X).toFunctor.Full) (hb₂ : (b.app X).toFunctor.Faithful)
    (hf₁ : (f.app X).toFunctor.Full) (hf₂ : (f.app X).toFunctor.Faithful)
    (hs : ∀ (x : F.obj X) (y : G.obj X),
      Nonempty ((f.app X).toFunctor.obj x ≅ (g.app X).toFunctor.obj y) →
        ∃ k : K.obj X, Nonempty ((b.app X).toFunctor.obj k ≅ y)) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g a b e).app X).toFunctor.IsEquivalence := by
  change (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g a b e X).IsEquivalence
  refine { faithful := ⟨fun {x y} m n h => ?_⟩, full := ⟨fun {x y} h => ?_⟩, essSurj := ⟨fun p => ?_⟩ }
  · exact (b.app X).toFunctor.map_injective (congrArg (fun m => m.snd) h)
  · have hm : (b.app X).toFunctor.map ((b.app X).toFunctor.preimage h.snd) = h.snd :=
      (b.app X).toFunctor.map_preimage h.snd
    refine ⟨(b.app X).toFunctor.preimage h.snd, CategoricalPullback.hom_ext ?_ hm⟩
    apply (f.app X).toFunctor.map_injective
    have h1 := h.w
    have h2 := ((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g a b e X).map
      ((b.app X).toFunctor.preimage h.snd)).w
    exact (cancel_mono (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X y).hom).1
      (h2.trans ((congrArg (fun m =>
        (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X x).hom ≫
          (g.app X).toFunctor.map m) hm).trans h1.symm))
  · obtain ⟨k, ⟨i⟩⟩ := hs p.fst p.snd ⟨p.iso⟩
    let β : (f.app X).toFunctor.obj ((a.app X).toFunctor.obj k) ≅
        (f.app X).toFunctor.obj p.fst :=
      TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X k ≪≫
        (g.app X).toFunctor.mapIso i ≪≫ p.iso.symm
    have hβ : (f.app X).toFunctor.map ((f.app X).toFunctor.preimage β.hom) = β.hom :=
      (f.app X).toFunctor.map_preimage β.hom
    refine ⟨k, ⟨CategoricalPullback.mkIso ((f.app X).toFunctor.preimageIso β) i ?_⟩⟩
    refine (congrArg (fun m => m ≫ p.iso.hom) hβ).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (fun m =>
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g a b e X k).hom ≫ m)
        ((Category.assoc _ _ _).trans ((congrArg (fun m =>
          (g.app X).toFunctor.map i.hom ≫ m) p.iso.inv_hom_id).trans (Category.comp_id _)))))

/-- The map `(a, b)` to the 2-fibre product followed by the first projection is `a`. -/
theorem lift_comp_fst_eq :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g a b e ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g = a := by
  refine strongTrans_ext_heq (fun _ => rfl) fun {X Y} m => heq_of_eq ?_
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext x
  change 𝟙 _ ≫ (a.naturality m).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    (a.naturality m).hom.toNatTrans.app x
  simp

/-- The map `(a, b)` to the 2-fibre product followed by the second projection is `b`. -/
theorem lift_comp_snd_eq :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g a b e ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g = b := by
  refine strongTrans_ext_heq (fun _ => rfl) fun {X Y} m => heq_of_eq ?_
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext x
  change 𝟙 _ ≫ (b.naturality m).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    (b.naturality m).hom.toNatTrans.app x
  simp

end HodgeAtoms.Stack
