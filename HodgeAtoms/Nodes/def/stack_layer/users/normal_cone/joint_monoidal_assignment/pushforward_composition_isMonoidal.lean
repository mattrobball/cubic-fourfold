module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.composition_monoidality
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Step of the joint monoidal assignment: the composition modification

For fibre-compatible monoidal stack-morphism data `F₁`, `F₂`, `F₃` along `d → d'`, `d' → d''` and
`d → d''`, composable chain maps have a fibrewise invertible monoidal modification from the
transformation of the composite to the composite of the transformations, with components given by
the canonical compositor `c` from `QuotientObject.pushforward_coherence` on each slice.
-/
public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The canonical compositor of slice push-forwards is monoidal after identifying the component
functors with slice push-forwards. It suffices to know the tensor comparisons on pairs of local
classes `[p, 0]` and `[q, 0]`: both sides send `μ''([p, 0], [q, 0])` to the iterated class of
`μ(p, q)`. Agreement on those classes detects equality by equivariance over the covering family
of pairs of local sections. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification_monoidality.pushforward_composition_isMonoidal"]
theorem QuotientObject.pushforward_composition_isMonoidal
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (U : C)
    [iM : MonoidalCategory (sliceQuotientObjects J A B d U)]
    [iM' : MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    [iM'' : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U)]
    [iB : BraidedCategory (sliceQuotientObjects J A B d U)]
    [iB' : BraidedCategory (sliceQuotientObjects J A' B' d' U)]
    [iB'' : BraidedCategory (sliceQuotientObjects J A'' B'' d'' U)]
    (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (μ'' : ∀ (x y : sliceQuotientObjects J A'' B'' d'' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ'' : ∀ {x x' y y' : sliceQuotientObjects J A'' B'' d'' U} (f : x ⟶ x') (g : y ⟶ y')
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ'' x y W p q) =
        μ'' x' y' W (f.toIso.hom.hom.hom.app (op W) p) (g.toIso.hom.hom.hom.app (op W) q))
    (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
    (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
    (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
      (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
    (iP : (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).Braided)
    (iP₁ : (QuotientObject.pushforward φ₀ φ₁ comm).Braided)
    (iP₂ : (QuotientObject.pushforward ψ₀ ψ₁ comm').Braided)
    (hgenP : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ'' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
              (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
              (op W) q)) =
        ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
          (op W) (μ x y W p q))
    (hgen₁ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
              (op W) q)) =
        ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
          (μ x y W p q))
    (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
        (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x' y').toIso.hom.hom.hom.app
          (op W)
          (μ'' _ _ W
            ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
            ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
              (op W) q')) =
        ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
          (op W) (μ' x' y' W p' q'))
    {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
      Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
    (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
    (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
      (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
    {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
    {iF : F.Braided} {iG : G.Braided}
    (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
    (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
    (hF : HEq iF iP₁) (hG : HEq iG iP₂)
    (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
          letI : BraidedCategory (Cat.of (sliceQuotientObjects J A B d U)) := iB
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) := iM''
          letI : BraidedCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) := iB''
          T.toFunctor.Braided)
    (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
          letI : BraidedCategory (Cat.of (sliceQuotientObjects J A B d U)) := iB
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) := iM''
          letI : BraidedCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) := iB''
          T'.toFunctor.Braided)
    (hiP : HEq iP (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d) (d' := d'') U (φ₀ ≫ ψ₀) 0 (φ₁ ≫ ψ₁) 0 commcomp
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1))
    {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
    (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
    (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
      c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
    (hT : HEq iT (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d) (d' := d'') U c₀ 0 c₁ 0 commc
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1))
    (hT' : HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)) :
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
    letI : BraidedCategory (Cat.of (sliceQuotientObjects J A B d U)) := iB
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) := iM''
    letI : BraidedCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) := iB''
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  letI := iP
  letI := iP₁
  letI := iP₂
  set e := QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm' with heE
  have he := fun x => QuotientObject.canonicalPushforwardCompositor_toMap φ₀ φ₁ comm ψ₀ ψ₁ comm' x
  rw [← heE] at he
  have ht : NatTrans.IsMonoidal e.hom := by
    apply NatTrans.IsMonoidal.of_tensor
    intro x y
    apply QuotientIso.ext
    apply Iso.ext
    have hμcover : (J.over U).CoversTop
        (fun i : Σ W : Over U, x.torsor.sheaf.obj.obj (op W) ×
          y.torsor.sheaf.obj.obj (op W) => i.1) := by
      intro W
      refine (J.over U).superset_covering ?_ ((x.torsor.prod y.torsor).coversTop W)
      rintro Z k ⟨⟨T, ⟨pq⟩⟩, a⟩
      exact ⟨⟨T, pq.1, pq.2⟩, a⟩
    have hψmap : ∀ (z z' : sliceQuotientObjects J A' B' d' U) (α : z ⟶ z') (W : Over U)
        (t : z.torsor.sheaf.obj.obj (op W)),
        (((QuotientObject.pushforward ψ₀ ψ₁ comm').map α).toIso.hom.hom.hom.app (op W)
            ((z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
              (op W) t)) =
          (z'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
            (α.toIso.hom.hom.hom.app (op W) t) := by
      intro z z' α W t
      change (α.pushforwardCarrierMap ψ₀).hom.hom.app (op W)
          ((z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) t) = _
      exact congrArg (fun k => k.hom.app (op W) t)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          z.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀) ≫
              (α.pushforwardCarrierMap ψ₀).hom =
            α.toIso.hom.hom ≫
              z'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀))
    refine Sheaf.Torsor.hom_ext_of_coversTop hμcover
      (fun i => μ'' _ _ i.1
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
          (op i.1) i.2.1)
        ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
          (op i.1) i.2.2)) ?_
    rintro ⟨W, p, q⟩
    change (e.hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ'' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
              (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
              (op W) q))) =
      (((QuotientObject.pushforward ψ₀ ψ₁ comm').map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y)).toIso.hom.hom.hom.app
        (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).toIso.hom.hom.hom.app (op W)
          ((e.hom.app x ⊗ₘ e.hom.app y).toIso.hom.hom.hom.app (op W)
            (μ'' _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)))))
    rw [hgenP x y W p q]
    change (((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀)) ≫
        (e.hom.app (x ⊗ y)).toIso.hom.hom).hom.app (op W) (μ x y W p q)) =
      (((QuotientObject.pushforward ψ₀ ψ₁ comm').map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y)).toIso.hom.hom.hom.app
        (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).toIso.hom.hom.hom.app (op W)
          ((e.hom.app x ⊗ₘ e.hom.app y).toIso.hom.hom.hom.app (op W)
            (μ'' _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)))))
    rw [he (x ⊗ y)]
    change ((((x ⊗ y).torsor.map ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).toMap
        ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
      (((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
        (μ x y W p q))) =
      (((QuotientObject.pushforward ψ₀ ψ₁ comm').map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y)).toIso.hom.hom.hom.app
        (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).toIso.hom.hom.hom.app (op W)
          ((e.hom.app x ⊗ₘ e.hom.app y).toIso.hom.hom.hom.app (op W)
            (μ'' _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)))))
    erw [hμ'' (e.hom.app x) (e.hom.app y) W _ _]
    change ((((x ⊗ y).torsor.map ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).toMap
        ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
      (((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
        (μ x y W p q))) =
      (((QuotientObject.pushforward ψ₀ ψ₁ comm').map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y)).toIso.hom.hom.hom.app
        (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).toIso.hom.hom.hom.app (op W)
          (μ'' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀)) ≫
              (e.hom.app x).toIso.hom.hom).hom.app (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀)) ≫
              (e.hom.app y).toIso.hom.hom).hom.app (op W) q))))
    rw [he x, he y]
    change ((((QuotientObject.pushforward φ₀ φ₁ comm).obj (x ⊗ y)).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
      (((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
        (μ x y W p q))) =
      (((QuotientObject.pushforward ψ₀ ψ₁ comm').map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y)).toIso.hom.hom.hom.app
        (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).toIso.hom.hom.hom.app (op W)
          (μ'' _ _ W
            ((((QuotientObject.pushforward φ₀ φ₁ comm).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) p))
            ((((QuotientObject.pushforward φ₀ φ₁ comm).obj y).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) q)))))
    simp only [Functor.comp_obj]
    erw [hgen₂ _ _ W _ _, hψmap _ _ _ W _, hgen₁ x y W p q]
  have h : HEq iT iP := by
    subst hc₀
    subst hc₁
    exact hT.trans hiP.symm
  subst hf
  subst hg
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  exact @isMonoidal_eqToHom_conj (Cat.of (sliceQuotientObjects J A B d U))
    (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) iM iM'' iB iB''
    T T' (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp)
    ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙ (QuotientObject.pushforward ψ₀ ψ₁ comm'))
    hl hr iT iT' iP _ h hT'
    (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom ht


end HodgeAtoms.Stack

end
