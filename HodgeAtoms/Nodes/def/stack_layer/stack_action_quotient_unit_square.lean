module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport

/-! # A stack with an action is the pullback of its quotient along the trivial torsor

For a flat affine group scheme `G` of finite presentation over `S` acting on a stack `X` over `S`,
the square with corners `X`, `[X/G]`, `S` and `BG` is 2-Cartesian. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The total category of the stack of a scheme `S` maps to schemes over `S`. -/
def schemeStackTotalFunctor (S : Scheme.{u}) :
    (schemeStack S).toSchPseudofunctor.CoGrothendieck ⥤ Over S where
  obj x := Over.mk (show x.base ⟶ S from x.fiber.down.as)
  map m := Over.homMk m.base m.fiber.eq.symm
  map_id _ := rfl
  map_comp _ _ := rfl

instance schemeStackTotalFunctor_isEquivalence :
    (schemeStackTotalFunctor S).IsEquivalence where
  faithful := ⟨fun {x _ _ _} h => Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (congrArg CommaMorphism.left h) (Discrete.hom_eq (X := x.fiber.down))⟩
  full := ⟨fun m => ⟨⟨m.left, ⟨(Over.w m).symm⟩⟩, rfl⟩⟩
  essSurj := ⟨fun U => ⟨⟨U.left, ⟨⟨U.hom⟩⟩⟩, ⟨Iso.refl _⟩⟩⟩

theorem schemeStackTotalFunctor_forget :
    schemeStackTotalFunctor S ⋙ Over.forget S = Pseudofunctor.CoGrothendieck.forget _ :=
  by rfl

/-- The comparison of the total category of a slice extension with the original total category lies
over the base. -/
@[blueprint "slice_extension_total_comparison_forget"]
theorem totalComparison_forget (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    sliceExtensionTotalComparison F ⋙ totalProj F =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension F) :=
  CategoryTheory.Functor.ext (fun x => x.fiber.2) (fun x y m => by
    have h := (sliceExtensionTotalComparisonProjection F).hom.naturality m
    have h' : (sliceExtensionTotalComparison F ⋙ totalProj F).map m ≫ eqToHom y.fiber.2 =
        eqToHom x.fiber.2 ≫ (Pseudofunctor.CoGrothendieck.forget (sliceExtension F)).map m := h
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      ((eqToHom_trans y.fiber.2 y.fiber.2.symm).trans (eqToHom_refl _ _)).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ eqToHom y.fiber.2.symm) h').trans (Category.assoc _ _ _)))))

private theorem hom_eq_g {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {T : Scheme.{u}}
    (a : (totalProj F).Fiber T) : eqToHom a.2 ≫ SliceExtension.g a = a.1.base.hom := by
  obtain ⟨A, rfl⟩ := a
  exact Category.id_comp _

theorem map_eqToHom_of_isHomLift {E B C : Type*} [Category* E] [Category* B] [Category* C]
    (p : E ⥤ B) (r : B ⥤ C) {b : B} {x y : E} (φ : x ⟶ y) (hφ : p.IsHomLift (𝟙 b) φ) :
    ∃ h, (p ⋙ r).map φ = eqToHom h := by
  have h := IsHomLift.fac' p (𝟙 b) φ
  rw [Category.id_comp, eqToHom_trans] at h
  exact ⟨congrArg r.obj ((IsHomLift.domain_eq p (𝟙 b) φ).trans (IsHomLift.codomain_eq p (𝟙 b) φ).symm),
    (congrArg r.map h).trans (eqToHom_map r _)⟩

theorem exists_toBase_marking (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S)) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (StackOver.ofSlice F hG hS).toBase ⋙
        schemeStackTotalFunctor S ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.forget F,
      ∀ x, ∃ h, (Over.forget S).map (e.hom.app x) = eqToHom h := by
  refine ⟨NatIso.ofComponents (fun x => (Over.isoMk (eqToIso x.fiber.2)
    (hom_eq_g x.fiber)).symm) (fun {x y} m => ?_), fun x => ⟨x.fiber.2.symm, rfl⟩⟩
  apply Over.OverMorphism.ext
  have h : _ = _ := (sliceExtensionTotalComparisonProjection F).inv.naturality m
  exact h

/-- Retain the natural total-category comparison for the quotient unit
square, so that the unit can be identified with a separately chosen atlas. -/
theorem stackActionQuotient_unit_naturalSquare (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (full : ∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n)
    (ess : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      (∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      ∃ eK : Pseudofunctor.CoGrothendieck.map k ⋙
          (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
            (stackActionQuotientSlicePresentation G X A).2.val.functor) ≅
          sliceExtensionTotalComparison X.val ⋙ Φ,
        ∀ w, ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map (eK.hom.app w) = eqToHom h := by
  obtain ⟨eQ, heQ⟩ := stackActionQuotientForgetTorsorMarking G X A
  obtain ⟨ep, hep⟩ := exists_toBase_marking X.val X.property.1 X.property.2
  have := sliceExtensionTotalComparison_isEquivalence X.val
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G X A).1
  have := sliceExtensionTotalComparison_isEquivalence (quotientSlice G.X (Over.mk (𝟙 S)))
  obtain ⟨k, t, eK, et, sq, heK, het, -⟩ := exists_twoCartesianSquareAt_of_models
    (P := sliceExtension (stackActionQuotientSlicePresentation G X A).1)
    (H := sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (Y := (schemeStack S).toSchPseudofunctor) (F := sliceExtension X.val)
    (fun T => (stackActionQuotient G X A).X.isGroupoid _)
    (fun T => (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid _)
    (fun T => (schemeStack S).isGroupoid _)
    (stackActionQuotientForget G X A).left
    (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
    (totalProj X.val) (stackActionQuotientProjection G A ⋙ Over.forget S)
    (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))) (Over.forget S)
    (K' := Φ) (Q' := Pseudofunctor.CoGrothendieck.forget _)
    (p' := Pseudofunctor.CoGrothendieck.forget X.val) (t' := trivialTorsorFunctor G)
    ((congrArg (· ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S)))) hΦ).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget X.val ⋙ · ⋙ Over.forget S)
        (trivialTorsorFunctor_forget G)))
    rfl
    (congrArg (· ⋙ Over.forget S) (trivialTorsorFunctor_forget G))
    (sliceExtensionTotalComparison X.val)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor)
    (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))))
    (schemeStackTotalFunctor S)
    (totalComparison_forget _)
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G X A).2.property).trans
        (totalComparison_forget _))
    (totalComparison_forget _)
    schemeStackTotalFunctor_forget
    eQ
    (fun x => map_eqToHom_of_isHomLift _ (Over.forget S) _ (heQ x))
    ep hep hΦ
    (fun {z z'} n g h => by
      obtain ⟨m, ⟨h₁, h₂⟩, hu⟩ := full n g h
      exact ⟨m, ⟨h₂, h₁⟩, fun m' hm' => hu m' ⟨hm'.2, hm'.1⟩⟩)
    (fun y U ζ => by
      obtain ⟨z, hz, i, hi⟩ := ess y U ζ
      refine ⟨z, i, eqToIso hz.symm, ?_⟩
      subst hz
      have h : (trivialTorsorFunctor G).map (𝟙 z.base) = 𝟙 _ := (trivialTorsorFunctor G).map_id _
      refine Eq.trans ?_ (congrArg (· ≫ _) hi)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (i.hom.base ≫ ·) ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      have h' : (trivialTorsorFunctor G).map (𝟙 z.base) ≫ (trivialTorsorFunctor G).map (𝟙 z.base) =
          𝟙 _ := (congrArg (· ≫ (trivialTorsorFunctor G).map (𝟙 z.base)) h).trans
        ((Category.id_comp _).trans h)
      exact ((congrArg (eqToHom (Functor.congr_obj hΦ z) ≫ ·) h').trans (Category.comp_id _)).symm)
  exact ⟨k, t, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩, fun T x =>
    ⟨et.app ⟨T, ⟨⟨x⟩⟩⟩, het ⟨T, ⟨⟨x⟩⟩⟩⟩, eK, heK⟩

/-- The unit square of `stackActionQuotient_unit_isTwoCartesian` built from a given functor `Φ`
sending a point to a trivial torsor with an equivariant map, cartesian over the trivial torsors:
the side `k` of the square is described by `Φ`, up to isomorphisms over identities. -/
theorem stackActionQuotient_unit_isTwoCartesian_of_unitFunctor (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (full : ∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n)
    (ess : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      (∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      ∀ (T : Scheme.{u})
        (w : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ e : (stackActionQuotientSlicePresentation G X A).2.val.functor.obj
            ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1).obj
              ⟨T, (k.app ⟨op T⟩).toFunctor.obj w⟩) ≅
          Φ.obj ((sliceExtensionTotalComparison X.val).obj ⟨T, w⟩),
          ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map e.hom = eqToHom h := by
  obtain ⟨k, t, hc, ht, eK, heK⟩ :=
    stackActionQuotient_unit_naturalSquare G X A Φ hΦ full ess
  exact ⟨k, t, hc, ht, fun T w => ⟨eK.app ⟨T, w⟩, heK ⟨T, w⟩⟩⟩

/-- The unit square of `stackActionQuotient_unit_isTwoCartesian` together with the functor on
total categories that describes its side `k`: `Φ` sends a point to the trivial torsor with the
equivariant map through that point, it is cartesian over the trivial torsors, and the point of
`[X/G]` given by `k` has total object isomorphic to the value of `Φ`. -/
theorem stackActionQuotient_unit_isTwoCartesian_marked (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G),
      (∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
          eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n) ∧
      (∀ (y : StackActionQuotientTotal G A) (U : Over S)
        (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) ∧
      ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
          (stackActionQuotient G X A).X)
        (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
        IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
          (stackActionQuotientForget G X A).left t ∧
        (∀ (T : Scheme.{u}) (x : T ⟶ S),
          ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
                ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
            ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
        ∀ (T : Scheme.{u})
          (w : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty ((stackActionQuotientSlicePresentation G X A).2.val.functor.obj
              ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1).obj
                ⟨T, (k.app ⟨op T⟩).toFunctor.obj w⟩) ≅
            Φ.obj ((sliceExtensionTotalComparison X.val).obj ⟨T, w⟩)) := by
  obtain ⟨Φ, hΦ, full, ess⟩ := exists_equivariantUnitFunctor_cartesian A X.property.1
  obtain ⟨k, t, sq, ht, hk⟩ :=
    stackActionQuotient_unit_isTwoCartesian_of_unitFunctor G X A Φ hΦ full ess
  exact ⟨Φ, hΦ, full, ess, k, t, sq, ht, fun T w => let ⟨e, _⟩ := hk T w; ⟨e⟩⟩

/-- For a flat affine group scheme `G` of finite presentation over `S` acting on a stack `X`, the
stack `X` is the 2-fibre product of `[X/G] ⟶ BG` along a morphism `S ⟶ BG` that sends every
`U ⟶ S` to the trivial torsor over `U`. -/
@[blueprint "stack_action_quotient_unit_square"]
theorem stackActionQuotient_unit_isTwoCartesian (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h := by
  obtain ⟨-, -, -, -, k, t, hsq, ht, -⟩ := stackActionQuotient_unit_isTwoCartesian_marked G X A
  exact ⟨k, t, hsq, ht⟩

end HodgeAtoms.Stack
