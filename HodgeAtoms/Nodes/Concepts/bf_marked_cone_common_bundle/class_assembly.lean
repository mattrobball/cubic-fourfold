module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_extension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

theorem markedConeMembership_of_universal {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (P : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, G.M₁.carrier.val.obj (op x) → Prop)
    (test : ∀ z : G.V₁.total.toSchPseudofunctor.CoGrothendieck,
      (G.presentation.cone.subcone.inverseImage (G.bundleEq ▸ G.presentation.quotient).left).objects.prop
        ⟨op z.base⟩ z.fiber ↔ P _ (G.V₁.universal.1 (op z)))
    {U : StackOver (Spec (CommRingCat.of k))}
    (g₀ : StackOver.Hom U ⟨G.V₁.total, G.V₁.proj.vcomp X.toBase⟩)
    (g : StackOver.Hom U G.presentation.bundle) (hg : g = G.bundleEq.symm ▸ g₀)
    (y : U.X.toSchPseudofunctor.CoGrothendieck) (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : G.M₁.carrier.val.obj (op x))
    (hm : ∃ e : (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj
        ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y) = x,
      G.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y)) =
        (G.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom e).op m) :
    ((G.presentation.cone.subcone.inverseImage G.presentation.quotient.left).inverseImage
      g.left).objects.prop ⟨op y.base⟩ y.fiber ↔ P x m := by
  have transport {A A' T : StackOver (Spec (CommRingCat.of k))} (h : A = A')
      (q : StackOver.Hom A T) (W : ClosedSubstack T.X)
      (u : StackOver.Hom U A') (f : StackOver.Hom U A) (hf : f = h.symm ▸ u) :
      ((W.inverseImage q.left).inverseImage f.left).objects.prop ⟨op y.base⟩ y.fiber ↔
        (W.inverseImage (h ▸ q).left).objects.prop ⟨op y.base⟩
          ((Pseudofunctor.CoGrothendieck.map u.left).obj y).fiber := by
    subst A'
    subst f
    exact ClosedSubstack.mem_inverseImage_iff _ _ _ _
  refine (transport G.bundleEq G.presentation.quotient G.presentation.cone.subcone g₀ g hg).trans ?_
  refine (test ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y)).trans ?_
  obtain ⟨e, h⟩ := hm
  subst x
  rw [h]
  exact iff_of_eq (congrArg (P _) (ConcreteCategory.congr_hom
    ((G.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map_id _) m))

theorem markedConeSectionExtension_of_classes {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E F : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hB p F s₁ s₀)
    {A : Type 2} [Category.{1} A] [Abelian A] [HasDerivedCategory.{1} A]
    (C D : CochainComplex A ℤ) [C.IsStrictlyGE 0] [C.IsStrictlyLE 1]
    [D.IsStrictlyGE 0] [D.IsStrictlyLE 1] (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)
    (R : A ⥤ SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [R.PreservesZeroMorphisms]
    (ha : EtaleModuleHasRank (R.obj (C.X 0)) r₀) (hb : EtaleModuleHasRank (R.obj (D.X 0)) s₀)
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor) ⥤ A)
    (adj : L ⊣ R)
    [IsIso (adj.unit.app (stackFiniteLocallyFree_toEtale G.M₁))]
    [IsIso (adj.unit.app (stackFiniteLocallyFree_toEtale H.M₁))]
    (i : L.obj (stackFiniteLocallyFree_toEtale G.M₁) ≅ C.X 1)
    (j : L.obj (stackFiniteLocallyFree_toEtale H.M₁) ≅ D.X 1)
    (hp : ∀ {W : A} (i : D.X 0 ⟶ W) (p : W ⟶ C.X 1) (hi : i ≫ p = 0),
      (ShortComplex.mk i p hi).ShortExact → ((ShortComplex.mk i p hi).map R).ShortExact)
    (hq : ∀ {W : A} (j : C.X 0 ⟶ W) (q : W ⟶ D.X 1) (hj : j ≫ q = 0),
      (ShortComplex.mk j q hj).ShortExact → ((ShortComplex.mk j q hj).map R).ShortExact)
    (ev : X.X.toSchPseudofunctor.CoGrothendieck → A ⥤ Type 1)
    (sec : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (N : StackFiniteLocallyFreeModule X.X),
      N.carrier.val.obj (op x) → (ev x).obj (L.obj (stackFiniteLocallyFree_toEtale N)))
    (nat : ∀ x (N M : StackFiniteLocallyFreeModule X.X) (π : N.carrier ⟶ M.carrier) s,
      (ev x).map (L.map (stackFiniteLocallyFree_toEtaleMap π)) (sec x N s) =
        sec x M (π.val.app _ s))
    (P : ∀ x, (ev x).obj ((DerivedCategory.homologyFunctor A 1).obj
      (DerivedCategory.Q.obj D)) → Prop) :
    let a := i.hom ≫ derivedCycleClass C (𝟙 (C.X 1))
      ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
        (DerivedCategory.homologyFunctor A 1).map e.hom
    let b' := j.hom ≫ derivedCycleClass D (𝟙 (D.X 1))
      ((D.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _)
    (∀ z : G.V₁.total.toSchPseudofunctor.CoGrothendieck,
      let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
      (G.presentation.cone.subcone.inverseImage (G.bundleEq ▸ G.presentation.quotient).left).objects.prop
        ⟨op z.base⟩ z.fiber ↔ P x ((ev x).map a (sec x G.M₁ (G.V₁.universal.1 (op z))))) →
    (∀ z : H.V₁.total.toSchPseudofunctor.CoGrothendieck,
      let x := (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj z
      (H.presentation.cone.subcone.inverseImage (H.bundleEq ▸ H.presentation.quotient).left).objects.prop
        ⟨op z.base⟩ z.fiber ↔ P x ((ev x).map b' (sec x H.M₁ (H.V₁.universal.1 (op z))))) →
    ∃ (N : StackFiniteLocallyFreeModule X.X)
      (π : N.carrier ⟶ G.M₁.carrier) (ρ : N.carrier ⟶ H.M₁.carrier),
      (∀ x t, (N.pullback x).rank t = r₁ + s₀) ∧
      (∀ x t, (N.pullback x).rank t = s₁ + r₀) ∧
      Epi (stackFiniteLocallyFree_toEtaleMap π) ∧ Epi (stackFiniteLocallyFree_toEtaleMap ρ) ∧
      ∀ (U : StackOver (Spec (CommRingCat.of k)))
        (g₀ : StackOver.Hom U ⟨G.V₁.total, G.V₁.proj.vcomp X.toBase⟩)
        (h₀ : StackOver.Hom U ⟨H.V₁.total, H.V₁.proj.vcomp X.toBase⟩)
        (g : StackOver.Hom U G.presentation.bundle) (h : StackOver.Hom U H.presentation.bundle),
        g = G.bundleEq.symm ▸ g₀ → h = H.bundleEq.symm ▸ h₀ →
        ∀ (y : U.X.toSchPseudofunctor.CoGrothendieck)
          (x : X.X.toSchPseudofunctor.CoGrothendieck) (s : N.carrier.val.obj (op x)),
          (∃ e : (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj
              ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y) =
              x,
            G.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map g₀.left).obj y)) =
              (G.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
                (eqToHom e).op (π.val.app _ s)) →
          (∃ e : (Pseudofunctor.CoGrothendieck.map H.V₁.proj).obj
              ((Pseudofunctor.CoGrothendieck.map h₀.left).obj y) =
              x,
            H.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map h₀.left).obj y)) =
              (H.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
                (eqToHom e).op (ρ.val.app _ s)) →
          (((G.presentation.cone.subcone.inverseImage G.presentation.quotient.left).inverseImage
            g.left).objects.prop ⟨op y.base⟩ y.fiber ↔
          ((H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).inverseImage
            h.left).objects.prop ⟨op y.base⟩ y.fiber) := by
  intro a b' testG testH
  obtain ⟨N, π, ρ, hn, hn', hπ, hρ, eq⟩ := realizeMarkedDerivedExtension X hX.1
    G.M₁ H.M₁ G.V₁.rank_eq H.V₁.rank_eq C D e R ha hb L adj i j hp hq
  refine ⟨N, π, ρ, hn, hn', hπ, hρ, ?_⟩
  intro U g₀ h₀ g h hg hh y x s hs ht
  have eg := markedConeMembership_of_universal G
    (fun t m => P t ((ev t).map a (sec t G.M₁ m))) testG g₀ g hg y x (π.val.app _ s) hs
  have eh := markedConeMembership_of_universal H
    (fun t m => P t ((ev t).map b' (sec t H.M₁ m))) testH h₀ h hh y x (ρ.val.app _ s) ht
  refine eg.trans (Iff.trans ?_ eh.symm)
  change L.map (stackFiniteLocallyFree_toEtaleMap π) ≫ a =
    L.map (stackFiniteLocallyFree_toEtaleMap ρ) ≫ b' at eq
  have he := congrArg (fun f => (ev x).map f (sec x N s)) eq
  simp only [Functor.map_comp, types_comp_apply, nat] at he
  exact iff_of_eq (congrArg (P x) he)

end HodgeAtoms.Stack
