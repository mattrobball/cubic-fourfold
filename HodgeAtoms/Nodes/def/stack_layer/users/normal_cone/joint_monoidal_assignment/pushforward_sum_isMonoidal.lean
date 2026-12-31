module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.composition_monoidality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Step of the joint monoidal assignment: monoidality of the slice sum isomorphism

For two slice chain maps `φ` and `ψ` between `d` and `d'` over `U`, the chosen local-additivity
sum isomorphism `h(φ + ψ) ≅ (x ↦ h(φ)(x) ⊗ h(ψ)(x))` is a monoidal natural transformation for
monoidal structures on the three slice push-forward functors whose tensor comparisons send the
product of the images of local sections `p` and `q` under extension of torsors to the image of
their product, for the sum and for each factor. Detection is by equivariance over the covering
family of pairs of local sections: both sides send `μ'([p, 0]_{φ+ψ}, [q, 0]_{φ+ψ})` to
`μ'([μ(p, q), 0]_φ, [μ(p, q), 0]_ψ)`. The target structure is the canonical monoidal structure on
`x ↦ h(φ)(x) ⊗ h(ψ)(x)` from the monoidal structures on the factors; no braided structure on the
tensor functor itself is required.
-/
public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The slice sum isomorphism `e : h(φ + ψ) ≅ (x ↦ h(φ)(x) ⊗ h(ψ)(x))` is monoidal after
identifying the component functors with slice push-forwards. It suffices to know the inverse of
`e` on `μ'([p, 0]_φ, [p, 0]_ψ)` and the tensor comparisons on pairs of local classes
`[p, 0]`, `[q, 0]` for the sum and for each factor: both sides send
`μ'([p, 0]_{φ+ψ}, [q, 0]_{φ+ψ})` to `μ'([μ(p, q), 0]_φ, [μ(p, q), 0]_ψ)`. Agreement on those
classes detects equality by equivariance over the covering family of pairs of local sections. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.sum_modification_monoidality.pushforward_sum_isMonoidal"]
theorem QuotientObject.pushforward_sum_isMonoidal
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (U : C)
    [iM : MonoidalCategory (sliceQuotientObjects J A B d U)]
    [iM' : MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    [iB : BraidedCategory (sliceQuotientObjects J A B d U)]
    [iB' : BraidedCategory (sliceQuotientObjects J A' B' d' U)]
    (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ' : ∀ {x x' y y' : sliceQuotientObjects J A' B' d' U} (f : x ⟶ x') (g : y ⟶ y')
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ' x y W p q) =
        μ' x' y' W (f.toIso.hom.hom.hom.app (op W) p) (g.toIso.hom.hom.hom.app (op W) q))
    (hα' : ∀ (x y z : sliceQuotientObjects J A' B' d' U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (r : z.torsor.sheaf.obj.obj (op W)),
      (α_ x y z).hom.toIso.hom.hom.hom.app (op W) (μ' (x ⊗ y) z W (μ' x y W p q) r) =
        μ' x (y ⊗ z) W p (μ' y z W q r))
    (hβ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (β_ x y).hom.toIso.hom.hom.hom.app (op W) (μ' x y W p q) = μ' y x W q p)
    (φ₀ ψ₀ : A.over U ⟶ A'.over U) (φ₁ ψ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (commsum : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ + ψ₁) =
      (φ₀ + ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (iPsum : (QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁) commsum).Monoidal)
    (iP₁ : (QuotientObject.pushforward φ₀ φ₁ comm).Monoidal)
    (iP₂ : (QuotientObject.pushforward ψ₀ ψ₁ comm').Monoidal)
    (hgenSum : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iPsum.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) q)) =
        ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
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
    (hgen₂ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
              (op W) q)) =
        ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W)
          (μ x y W p q))
    (e : QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']) ≅
        (QuotientObject.pushforward φ₀ φ₁ comm).prod'
          (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
          tensor (sliceQuotientObjects J A' B' d' U))
    (heq : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)),
      (e.inv.app x).toIso.hom.hom.hom.app (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app (op W) p)
    {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
      Cat.of (sliceQuotientObjects J A' B' d' U)}
    (hl : T = (QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁) commsum).toCatHom)
    (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm).prod'
      (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
      tensor (sliceQuotientObjects J A' B' d' U)).toCatHom)
    {F₁ F₂ : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    {iF₁ : F₁.Monoidal} {iF₂ : F₂.Monoidal}
    (hf₁ : F₁ = QuotientObject.pushforward φ₀ φ₁ comm)
    (hf₂ : F₂ = QuotientObject.pushforward ψ₀ ψ₁ comm')
    (hF₁ : HEq iF₁ iP₁) (hF₂ : HEq iF₂ iP₂)
    (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A' B' d' U)) := iM'
          T.toFunctor.Monoidal)
    (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A' B' d' U)) := iM'
          T'.toFunctor.Monoidal)
    (hT : HEq iT iPsum)
    (hT' : letI := iF₁
          letI := iF₂
          HEq iT' (inferInstance : (((F₁.prod' F₂) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).Monoidal))) :
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A' B' d' U)) := iM'
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫ e.hom.toCatHom₂ ≫ eqToHom hr.symm).toNatTrans := by
  letI := iPsum
  letI := iP₁
  letI := iP₂
  have hsecInv : ∀ {x y : sliceQuotientObjects J A' B' d' U} (e : x ≅ y) (W : Over U)
      (s : y.torsor.sheaf.obj.obj (op W)),
      (e.hom.toIso.hom.hom.hom.app (op W)) ((e.inv.toIso.hom.hom.hom.app (op W)) s) = s := by
    intro x y e W s
    exact congrArg (fun f : y ⟶ y => f.toIso.hom.hom.hom.app (op W) s) (Iso.inv_hom_id e)
  have hsecHomInv : ∀ {x y : sliceQuotientObjects J A' B' d' U} (e : x ≅ y) (W : Over U)
      (s : x.torsor.sheaf.obj.obj (op W)),
      (e.inv.toIso.hom.hom.hom.app (op W)) ((e.hom.toIso.hom.hom.hom.app (op W)) s) = s := by
    intro x y e W s
    exact congrArg (fun f : x ⟶ x => f.toIso.hom.hom.hom.app (op W) s) (Iso.hom_inv_id e)
  have hid : ∀ {x : sliceQuotientObjects J A' B' d' U} (f : x ⟶ x) (hf : f = 𝟙 x)
      (W : Over U) (s : x.torsor.sheaf.obj.obj (op W)),
      (f.toIso.hom.hom.hom.app (op W)) s = s := by
    intro x f hf W s
    subst hf
    rfl
  have hehom : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (e.hom.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
            (op W) p) =
        μ' _ _ W
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p) := by
    intro x W p
    have h := hsecInv (e.app x) W (μ' _ _ W
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p))
    have hinv : ((e.app x).inv).toIso.hom.hom.hom.app (op W) (μ' _ _ W
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)) =
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app (op W) p) :=
      heq x W p
    rw [hinv] at h
    exact h
  have hαinv : ∀ {a b c : sliceQuotientObjects J A' B' d' U} (W : Over U)
      (p : a.torsor.sheaf.obj.obj (op W)) (q : b.torsor.sheaf.obj.obj (op W))
      (r : c.torsor.sheaf.obj.obj (op W)),
      ((α_ a b c).inv).toIso.hom.hom.hom.app (op W) (μ' a (b ⊗ c) W p (μ' b c W q r)) =
        μ' (a ⊗ b) c W (μ' a b W p q) r := by
    intro a b c W p q r
    have h := hsecHomInv (α_ a b c) W (μ' (a ⊗ b) c W (μ' a b W p q) r)
    rw [hα' a b c W p q r] at h
    exact h
  have hwhiskerαinv : ∀ {X₁ a b c : sliceQuotientObjects J A' B' d' U} (W : Over U)
      (p : X₁.torsor.sheaf.obj.obj (op W)) (q : a.torsor.sheaf.obj.obj (op W))
      (r : b.torsor.sheaf.obj.obj (op W)) (s : c.torsor.sheaf.obj.obj (op W)),
      ((X₁ ◁ (α_ a b c).inv).toIso.hom.hom.hom.app (op W)
          (μ' X₁ (a ⊗ (b ⊗ c)) W p (μ' a (b ⊗ c) W q (μ' b c W r s)))) =
        μ' X₁ ((a ⊗ b) ⊗ c) W p (μ' (a ⊗ b) c W (μ' a b W q r) s) := by
    intro X₁ a b c W p q r s
    have h := hμ' (𝟙 X₁) ((α_ a b c).inv) W p (μ' a (b ⊗ c) W q (μ' b c W r s))
    rw [hαinv W q r s, hid (𝟙 X₁) rfl W p] at h
    simpa using h
  have hwhiskerβ : ∀ {X₁ a b c : sliceQuotientObjects J A' B' d' U} (W : Over U)
      (p : X₁.torsor.sheaf.obj.obj (op W)) (q : a.torsor.sheaf.obj.obj (op W))
      (r : b.torsor.sheaf.obj.obj (op W)) (s : c.torsor.sheaf.obj.obj (op W)),
      ((X₁ ◁ (β_ a b).hom ▷ c).toIso.hom.hom.hom.app (op W)
          (μ' X₁ ((a ⊗ b) ⊗ c) W p (μ' (a ⊗ b) c W (μ' a b W q r) s))) =
        μ' X₁ ((b ⊗ a) ⊗ c) W p (μ' (b ⊗ a) c W (μ' b a W r q) s) := by
    intro X₁ a b c W p q r s
    have h := hμ' (𝟙 X₁) ((β_ a b).hom ⊗ₘ (𝟙 c)) W p (μ' (a ⊗ b) c W (μ' a b W q r) s)
    rw [hμ' (β_ a b).hom (𝟙 c) W (μ' a b W q r) s, hβ' a b W q r, hid (𝟙 X₁) rfl W p,
      hid (𝟙 c) rfl W s] at h
    simpa using h
  have hwhiskerα : ∀ {X₁ a b c : sliceQuotientObjects J A' B' d' U} (W : Over U)
      (p : X₁.torsor.sheaf.obj.obj (op W)) (q : a.torsor.sheaf.obj.obj (op W))
      (r : b.torsor.sheaf.obj.obj (op W)) (s : c.torsor.sheaf.obj.obj (op W)),
      ((X₁ ◁ (α_ a b c).hom).toIso.hom.hom.hom.app (op W)
          (μ' X₁ ((a ⊗ b) ⊗ c) W p (μ' (a ⊗ b) c W (μ' a b W q r) s))) =
        μ' X₁ (a ⊗ (b ⊗ c)) W p (μ' a (b ⊗ c) W q (μ' b c W r s)) := by
    intro X₁ a b c W p q r s
    have h := hμ' (𝟙 X₁) ((α_ a b c).hom) W p (μ' (a ⊗ b) c W (μ' a b W q r) s)
    rw [hα' a b c W q r s, hid (𝟙 X₁) rfl W p] at h
    simpa using h
  have ht : NatTrans.IsMonoidal e.hom := by
    apply NatTrans.IsMonoidal.of_tensor
    intro x y
    apply QuotientIso.ext
    apply Iso.ext
    have hprodμ : ∀ (W : Over U)
        (s₁ : (((QuotientObject.pushforward φ₀ φ₁ comm).obj x) ⊗
          ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).torsor.sheaf.obj.obj (op W))
        (s₂ : (((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x) ⊗
          ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj y)).torsor.sheaf.obj.obj (op W)),
        (((tensor (sliceQuotientObjects J A' B' d' U)).map
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (inferInstance :
              ((QuotientObject.pushforward φ₀ φ₁ comm).prod'
                (QuotientObject.pushforward ψ₀ ψ₁ comm')).Monoidal).toLaxMonoidal x y)).toIso.hom.hom.hom.app
          (op W) (μ' _ _ W s₁ s₂)) =
        μ' _ _ W
          ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W) s₁)
          ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W) s₂) := by
      intro W s₁ s₂
      have hmap : ((tensor (sliceQuotientObjects J A' B' d' U)).map
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (inferInstance :
              ((QuotientObject.pushforward φ₀ φ₁ comm).prod'
                (QuotientObject.pushforward ψ₀ ψ₁ comm')).Monoidal).toLaxMonoidal x y)) =
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y) ⊗ₘ
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x y) := by
        rw [MonoidalCategory.tensor_map, Functor.prod'_μ_fst, Functor.prod'_μ_snd]
      erw [hmap, hμ' (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y)
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x y) W s₁ s₂]
    have hμcover : (J.over U).CoversTop
        (fun i : Σ W : Over U, x.torsor.sheaf.obj.obj (op W) ×
          y.torsor.sheaf.obj.obj (op W) => i.1) := by
      intro W
      refine (J.over U).superset_covering ?_ ((x.torsor.prod y.torsor).coversTop W)
      rintro Z k ⟨⟨T, ⟨pq⟩⟩, a⟩
      exact ⟨⟨T, pq.1, pq.2⟩, a⟩
    refine Sheaf.Torsor.hom_ext_of_coversTop hμcover
      (fun i => μ' _ _ i.1
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
          (op i.1) i.2.1)
        ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
          (op i.1) i.2.2)) ?_
    rintro ⟨W, p, q⟩
    change (e.hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iPsum.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) q))) =
      ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (inferInstance :
          ((QuotientObject.pushforward φ₀ φ₁ comm).prod'
            (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).Monoidal).toLaxMonoidal x y).toIso.hom.hom.hom.app
        (op W)
        (((e.hom.app x) ⊗ₘ (e.hom.app y)).toIso.hom.hom.hom.app (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) q))))
    simp only [Functor.LaxMonoidal.comp_μ, MonoidalCategory.tensor_μ]
    change (e.hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iPsum.toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
              (op W) q))) =
      (((tensor (sliceQuotientObjects J A' B' d' U)).map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (inferInstance :
            ((QuotientObject.pushforward φ₀ φ₁ comm).prod'
              (QuotientObject.pushforward ψ₀ ψ₁ comm')).Monoidal).toLaxMonoidal x y)).toIso.hom.hom.hom.app
        (op W)
        ((((α_ ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)
            (((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x) ⊗
              ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj y))).inv).toIso.hom.hom.hom.app
          (op W)
          ((((QuotientObject.pushforward φ₀ φ₁ comm).obj x) ◁
              (α_ ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)
                ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x)
                ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj y)).hom).toIso.hom.hom.hom.app
            (op W)
            ((((QuotientObject.pushforward φ₀ φ₁ comm).obj x) ◁
                (β_ ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x)
                  ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)).hom ▷
                ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj y)).toIso.hom.hom.hom.app
              (op W)
              ((((QuotientObject.pushforward φ₀ φ₁ comm).obj x) ◁
                  (α_ ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x)
                    ((QuotientObject.pushforward φ₀ φ₁ comm).obj y)
                    ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj y)).inv).toIso.hom.hom.hom.app
                (op W)
                ((((α_ ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
                    ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x)
                    (((QuotientObject.pushforward φ₀ φ₁ comm).obj y) ⊗
                      ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj y))).hom).toIso.hom.hom.hom.app
                  (op W)
                  (((e.hom.app x) ⊗ₘ (e.hom.app y)).toIso.hom.hom.hom.app (op W)
                    (μ' _ _ W
                      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
                        (op W) p)
                      ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
                        (op W) q)))))))))))
    erw [hgenSum x y W p q, hehom (x ⊗ y) W (μ x y W p q),
      hμ' (e.hom.app x) (e.hom.app y) W _ _, hehom x W p, hehom y W q,
      hα' _ _ _ W _ _ _, hwhiskerαinv W _ _ _ _, hwhiskerβ W _ _ _ _,
      hwhiskerα W _ _ _ _, hαinv W _ _ _, hprodμ, hgen₁ x y W p q,
      hgen₂ x y W p q]
    rfl
  subst hl
  subst hr
  subst hf₁
  subst hf₂
  obtain rfl := eq_of_heq hF₁
  obtain rfl := eq_of_heq hF₂
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hT'
  simpa using ht

end HodgeAtoms.Stack

end
