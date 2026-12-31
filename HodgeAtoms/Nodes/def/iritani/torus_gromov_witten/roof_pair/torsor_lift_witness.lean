module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor_lift
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_alignment
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.projection_inverse
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison
set_option cleanup.letToHave false

/-- An endomorphism absorbed by a map up to isomorphism is absorbed after any map. -/
theorem comp_absorb_iso {V M C : SchPseudofunctor.{0}} (g : V ⟶ M) (τ : M ⟶ M) (c : M ⟶ C)
    (h : Nonempty (τ ≫ c ≅ c)) : Nonempty ((g ≫ τ) ≫ c ≅ g ≫ c) := by
  obtain ⟨h⟩ := h
  exact ⟨Bicategory.associator g τ c ≪≫ Bicategory.whiskerLeftIso g h⟩

/-- An endomorphism absorbed by a map is absorbed after any map. -/
theorem comp_absorb_eq {V M C : SchPseudofunctor.{0}} (g : V ⟶ M) (τ : M ⟶ M) (c : M ⟶ C)
    (h : τ ≫ c = c) : (g ≫ τ) ≫ c = g ≫ c :=
  (strongTrans_vcomp_assoc g τ c).trans (congrArg (g ≫ ·) h)

/-- Changing a lift by an endomorphism moves the comparison of two natural maps with it; all
functors are variables. -/
theorem lift_align_functor {VC MC : Type*} [Category* VC] [Category* MC] {C : SchPseudofunctor.{0}}
    (K₀ : VC ⥤ MC) (Kτ : MC ⥤ MC) (Kc : MC ⥤ C.CoGrothendieck) (Kh : VC ⥤ C.CoGrothendieck)
    (Kg : VC ⥤ MC) (hh : K₀ ⋙ Kc = Kh) (hg : Kg = K₀ ⋙ Kτ)
    {D H : Type*} [Category* D] [Category* H] (β : D ⥤ H)
    (W : C.CoGrothendieck ⥤ D) (t : H)
    (ρ ρ' : (Kc ⋙ W) ⋙ β ⟶ (Functor.const _).obj t)
    (al : ∀ x, ∃ i : Kc.obj (Kτ.obj x) ≅ Kc.obj x,
      HEq i.hom.base (𝟙 (Kc.obj x).base) ∧ β.map (W.map i.hom) ≫ ρ'.app x = ρ.app (Kτ.obj x))
    (σ : (Kh ⋙ W) ⋙ β ⟶ (Functor.const _).obj t)
    (hσ : ∀ x, HEq (ρ'.app (K₀.obj x)) (σ.app x)) (x : VC) :
    ∃ i : Kc.obj (Kg.obj x) ≅ Kh.obj x,
      HEq i.hom.base (𝟙 (Kh.obj x).base) ∧ β.map (W.map i.hom) ≫ σ.app x = ρ.app (Kg.obj x) := by
  subst hh hg
  obtain ⟨i, hi, hm⟩ := al (K₀.obj x)
  exact ⟨i, hi, (congrArg (β.map (W.map i.hom) ≫ ·) (eq_of_heq (hσ x)).symm).trans hm⟩

/-- Change a lift by an endomorphism that moves one natural torsor map to another: the comparison
of the torsor maps moves with it. -/
theorem lift_align_comp {V M C : SchPseudofunctor.{0}} (g₀ : V ⟶ M) (τ : M ⟶ M) (c₀ : M ⟶ C)
    {D H : Type*} [Category* D] [Category* H] (β : D ⥤ H)
    (W : C.CoGrothendieck ⥤ D) (t : H)
    (ρ ρ' : (Pseudofunctor.CoGrothendieck.map c₀ ⋙ W) ⋙ β ⟶
      (Functor.const _).obj t)
    (al : ∀ x, ∃ i : (Pseudofunctor.CoGrothendieck.map c₀).obj
          ((Pseudofunctor.CoGrothendieck.map τ).obj x) ≅ (Pseudofunctor.CoGrothendieck.map c₀).obj x,
      i.hom.base = 𝟙 x.base ∧ β.map (W.map i.hom) ≫ ρ'.app x =
        ρ.app ((Pseudofunctor.CoGrothendieck.map τ).obj x))
    (h : V ⟶ C) (hh : g₀ ≫ c₀ = h)
    (σ : (Pseudofunctor.CoGrothendieck.map h ⋙ W) ⋙ β ⟶
      (Functor.const _).obj t)
    (hσ : ∀ x, HEq (ρ'.app ((Pseudofunctor.CoGrothendieck.map g₀).obj x)) (σ.app x))
    (x : V.CoGrothendieck) :
    ∃ i : (Pseudofunctor.CoGrothendieck.map c₀).obj
          ((Pseudofunctor.CoGrothendieck.map (g₀ ≫ τ)).obj x) ≅
        (Pseudofunctor.CoGrothendieck.map h).obj x,
      i.hom.base = 𝟙 x.base ∧ β.map (W.map i.hom) ≫ σ.app x =
        ρ.app ((Pseudofunctor.CoGrothendieck.map (g₀ ≫ τ)).obj x) := by
  have key := lift_align_functor (Pseudofunctor.CoGrothendieck.map g₀) (Pseudofunctor.CoGrothendieck.map τ)
    (Pseudofunctor.CoGrothendieck.map c₀) (Pseudofunctor.CoGrothendieck.map h)
    (Pseudofunctor.CoGrothendieck.map (g₀ ≫ τ)) ((Pseudofunctor.CoGrothendieck.map_comp_eq g₀ c₀).symm.trans (congrArg _ hh))
    (Pseudofunctor.CoGrothendieck.map_comp_eq g₀ τ) β W t ρ ρ'
    (fun y => (al y).imp fun i hi => ⟨heq_of_eq hi.1, hi.2⟩) σ hσ x
  exact key.imp fun i hi => ⟨eq_of_heq hi.1, hi.2⟩

/-- A lift changed by an endomorphism over the ground field is a lift over the ground field with the
same projections, and the comparison of the two natural maps moves with it. -/
theorem lift_align_over {S₀ : Scheme.{0}} {V M Q : StackOver S₀} {B : SchPseudofunctor.{0}}
    (c₀ : M.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor) (bm : M.X.toSchPseudofunctor ⟶ B)
    {D H : Type*} [Category* D] [Category* H] (β : D ⥤ H)
    (W : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ D) (t : H)
    (ρ ρ' : (Pseudofunctor.CoGrothendieck.map c₀ ⋙ W) ⋙ β ⟶
      (Functor.const _).obj t)
    (h : V.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
    (σ : (Pseudofunctor.CoGrothendieck.map h ⋙ W) ⋙ β ⟶
      (Functor.const _).obj t)
    (y : V.X.toSchPseudofunctor ⟶ B)
    (hg : ∃ g₀ : StackOver.Hom V M, g₀.left.vcomp c₀ = h ∧ g₀.left.vcomp bm = y ∧
      ∀ x, HEq (ρ'.app ((Pseudofunctor.CoGrothendieck.map g₀.left).obj x)) (σ.app x))
    (hτ : ∃ τ : StackOver.Hom M M, τ.left.vcomp bm = bm ∧
      Nonempty ((show M.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor from τ.left.vcomp c₀) ≅ c₀) ∧
      ∀ x, ∃ i : (Pseudofunctor.CoGrothendieck.map c₀).obj
            ((Pseudofunctor.CoGrothendieck.map τ.left).obj x) ≅ (Pseudofunctor.CoGrothendieck.map c₀).obj x,
        i.hom.base = 𝟙 x.base ∧ β.map (W.map i.hom) ≫ ρ'.app x =
          ρ.app ((Pseudofunctor.CoGrothendieck.map τ.left).obj x)) :
    ∃ g : StackOver.Hom V M,
      Nonempty ((show V.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor from g.left.vcomp c₀) ≅ h) ∧
      g.left.vcomp bm = y ∧
      ∀ x, ∃ i : (Pseudofunctor.CoGrothendieck.map c₀).obj
            ((Pseudofunctor.CoGrothendieck.map g.left).obj x) ≅
          (Pseudofunctor.CoGrothendieck.map h).obj x,
        i.hom.base = 𝟙 x.base ∧ β.map (W.map i.hom) ≫ σ.app x =
          ρ.app ((Pseudofunctor.CoGrothendieck.map g.left).obj x) := by
  obtain ⟨g₀, hh, hy, hσ⟩ := hg
  obtain ⟨τ, hb, hq, al⟩ := hτ
  obtain ⟨j⟩ := comp_absorb_iso g₀.left τ.left c₀ hq
  exact ⟨@CategoryStruct.comp (Over (schemeStack S₀)) _ V.toOver M.toOver M.toOver g₀ τ,
    ⟨j ≪≫ eqToIso hh⟩, (comp_absorb_eq g₀.left τ.left bm hb).trans hy,
    lift_align_comp g₀.left τ.left c₀ β W t ρ ρ' al h hh σ hσ⟩

/-- A lift changed by an endomorphism over the ground field, for a functor to the total category of
a pseudofunctor: the comparisons are read on the maps of the base. -/
theorem lift_align_total {S₀ : Scheme.{0}} {V M Q : StackOver S₀} {B : SchPseudofunctor.{0}}
    (c₀ : M.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor) (bm : M.X.toSchPseudofunctor ⟶ B)
    {H : Type*} [Category* H] {Z : LocallyDiscrete Hᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (W : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ Z.CoGrothendieck) (t : H)
    (ρ ρ' : (Pseudofunctor.CoGrothendieck.map c₀ ⋙ W) ⋙ Pseudofunctor.CoGrothendieck.forget Z ⟶
      (Functor.const _).obj t)
    (h : V.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
    (σ : (Pseudofunctor.CoGrothendieck.map h ⋙ W) ⋙ Pseudofunctor.CoGrothendieck.forget Z ⟶
      (Functor.const _).obj t)
    (y : V.X.toSchPseudofunctor ⟶ B)
    (hg : ∃ g₀ : StackOver.Hom V M, g₀.left.vcomp c₀ = h ∧ g₀.left.vcomp bm = y ∧
      ∀ x, HEq (ρ'.app ((Pseudofunctor.CoGrothendieck.map g₀.left).obj x)) (σ.app x))
    (hτ : ∃ τ : StackOver.Hom M M, τ.left.vcomp bm = bm ∧
      Nonempty ((show M.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor from τ.left.vcomp c₀) ≅ c₀) ∧
      ∀ x, ∃ i : (Pseudofunctor.CoGrothendieck.map c₀).obj
            ((Pseudofunctor.CoGrothendieck.map τ.left).obj x) ≅ (Pseudofunctor.CoGrothendieck.map c₀).obj x,
        i.hom.base = 𝟙 x.base ∧ (W.map i.hom).base ≫ ρ'.app x =
          ρ.app ((Pseudofunctor.CoGrothendieck.map τ.left).obj x)) :
    ∃ g : StackOver.Hom V M,
      Nonempty ((show V.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor from g.left.vcomp c₀) ≅ h) ∧
      g.left.vcomp bm = y ∧
      ∀ x, ∃ i : (Pseudofunctor.CoGrothendieck.map c₀).obj
            ((Pseudofunctor.CoGrothendieck.map g.left).obj x) ≅
          (Pseudofunctor.CoGrothendieck.map h).obj x,
        i.hom.base = 𝟙 x.base ∧ (W.map i.hom).base ≫ σ.app x =
          ρ.app ((Pseudofunctor.CoGrothendieck.map g.left).obj x) :=
  lift_align_over c₀ bm (Pseudofunctor.CoGrothendieck.forget Z) W t ρ ρ' h σ y hg hτ

/-- When every change over two projections is an equivalence and two changes are given whose
comparison has a property, one change over the projections has that property. -/
theorem twist_of_alignment {S₀ B : Scheme.{0}} {X Y : StackOver S₀} (q : StackOver.Hom X Y)
    (b : StackInGroupoids.Hom X.X (schemeStack B))
    (he : ∀ L : StackOver.Hom X X, L.left.vcomp q.left = q.left → L.left.vcomp b = b →
      L.left.IsFiberwiseEquiv)
    (C : (X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) → Prop)
    (hal : ∃ L₁ L₂ : StackOver.Hom X X, L₁.left.vcomp b = b ∧ L₂.left.vcomp b = b ∧
      L₁.left.vcomp q.left = q.left ∧ L₂.left.vcomp q.left = q.left ∧
      ∀ τ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor,
        ((show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from τ.vcomp L₁.left) ≅ L₂.left) → C τ) :
    ∃ τ : StackOver.Hom X X, τ.left.vcomp b = b ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        τ.left.vcomp q.left) ≅ q.left) ∧ C τ.left := by
  obtain ⟨L₁, L₂, hb₁, hb₂, hz₁, hz₂, align⟩ := hal
  obtain ⟨τ, hτb, hτq, ⟨hτ⟩⟩ := mixedProjectionTwist_comp_inverse q b L₁ L₂
    hb₁ hb₂ ⟨eqToIso hz₁⟩ ⟨eqToIso hz₂⟩ (he L₁ hz₁ hb₁)
  exact ⟨τ, hτb, hτq, align τ.left hτ⟩

/-- When all changes of the mixed space over its two projections are equivalences, one of them
carries the canonical torsor map to any chosen natural torsor map. -/
theorem mixedCanonicalTwist_exists {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let c := Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    (∀ L : StackOver.Hom (a.mixed q) (a.mixed q),
      L.left.vcomp (StackOver.twoFibreProductFst q a.classifying).left =
        (StackOver.twoFibreProductFst q a.classifying).left →
      L.left.vcomp bm = bm → L.left.IsFiberwiseEquiv) →
    ∀ (ρ : (c ⋙ W) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) →
    ∃ τ : StackOver.Hom (a.mixed q) (a.mixed q), τ.left.vcomp bm = bm ∧
      Nonempty ((show (a.mixed q).X.toSchPseudofunctor ⟶
        (stackActionQuotient G F A).X.toSchPseudofunctor from τ.left.vcomp (a.toQuotient q).left) ≅
          (a.toQuotient q).left) ∧
      ∀ x, ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map τ.left).obj x) ≅ c.obj x,
        i.hom.base = 𝟙 x.base ∧ (W.map i.hom).base ≫ (mixedCanonicalTorsorMap a F A).app x =
          ρ.app ((Pseudofunctor.CoGrothendieck.map τ.left).obj x) := by
  intro G H q P W t c bm heq ρ hρ
  exact twist_of_alignment (X := a.mixed q) (Y := stackActionQuotient G F A) (a.toQuotient q) bm heq
    (fun τ => ∀ x, ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map τ).obj x) ≅ c.obj x,
      i.hom.base = 𝟙 x.base ∧ (W.map i.hom).base ≫ (mixedCanonicalTorsorMap a F A).app x =
        ρ.app ((Pseudofunctor.CoGrothendieck.map τ).obj x))
    (mixedCanonicalWitnessAlignment a F A ρ (mixedCanonicalTorsorMap a F A) hρ
      (mixedCanonicalTorsorMap_isHomLift a F A))

/-- A map to the action quotient, a map to the base of a good pair and a natural torsor map
between them lift to the mixed space so that the given torsor map corresponds to any chosen
natural torsor map on the mixed space, when all changes of the mixed space over its two
projections are equivalences. -/
theorem mixedLiftOfTorsorMap_witness {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let c := Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    (∀ L : StackOver.Hom (a.mixed q) (a.mixed q),
      L.left.vcomp (StackOver.twoFibreProductFst q a.classifying).left =
        (StackOver.twoFibreProductFst q a.classifying).left →
      L.left.vcomp bm = bm → L.left.IsFiberwiseEquiv) →
    ∀ (ρ : (c ⋙ W) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) →
    ∀ {V : StackOver (Spec (CommRingCat.of k))} (h : StackOver.Hom V (stackActionQuotient G F A))
      (y : StackOver.Hom V (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))))
      (σ : (Pseudofunctor.CoGrothendieck.map h.left ⋙ W) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from
          ((Pseudofunctor.CoGrothendieck.map y.left).obj x).fiber.down.as) (σ.app x)) →
      ∃ g : StackOver.Hom V (a.mixed q),
        Nonempty ((show V.X.toSchPseudofunctor ⟶ (stackActionQuotient G F A).X.toSchPseudofunctor from
          g.left.vcomp (a.toQuotient q).left) ≅ h.left) ∧
        g.left.vcomp bm = y.left ∧
        ∀ x, ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map g.left).obj x) ≅
            (Pseudofunctor.CoGrothendieck.map h.left).obj x,
          i.hom.base = 𝟙 x.base ∧ (W.map i.hom).base ≫ σ.app x =
            ρ.app ((Pseudofunctor.CoGrothendieck.map g.left).obj x) := by
  intro G H q P W t c bm heq ρ hρ V h y σ hσ
  exact lift_align_total (V := V) (M := a.mixed q) (Q := stackActionQuotient G F A)
    (a.toQuotient q).left bm W t ρ (mixedCanonicalTorsorMap a F A) h.left σ y.left
    (mixedLiftOfTorsorMap a F A h y σ hσ) (mixedCanonicalTwist_exists a F A heq ρ hρ)

end HodgeAtoms.Stack
