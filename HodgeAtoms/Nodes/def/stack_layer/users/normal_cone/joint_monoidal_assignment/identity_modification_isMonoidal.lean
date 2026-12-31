module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Step of the identity modification: monoidality

For fibre-compatible monoidal stack-morphism data from `[B/A]` to itself, every modification
from the strong transformation assigned to the identity chain map to the identity strong
transformation whose components are, through the equalities identifying the component functors
with slice push-forwards, the identity isomorphisms `ι`, is monoidal at every `U` for the
fibrewise braided structure on the component functor and the canonical monoidal structure on
the identity functor.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The identity comparison is monoidal after identifying the restricted maps with identities.
It suffices to know the tensor comparison on pairs of local sections with both translates zero.
The values `μ p q`, indexed by pairs of local sections, carry one section of the tensor torsor
over each member of a covering family for the slice site; by equivariance of torsor morphisms
(`Sheaf.Torsor.hom_ext_of_coversTop`) agreement on those values detects equality. -/
private theorem QuotientObject.pushforward_identity_isMonoidal
    {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} (U : C)
    [iM : MonoidalCategory (sliceQuotientObjects J A B d U)]
    [iB : BraidedCategory (sliceQuotientObjects J A B d U)]
    (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ : ∀ {x x' y y' : sliceQuotientObjects J A B d U} (f : x ⟶ x') (g : y ⟶ y')
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (f ⊗ₘ g).toIso.hom.hom.hom.app (op W) (μ x y W p q) =
        μ x' y' W (f.toIso.hom.hom.hom.app (op W) p) (g.toIso.hom.hom.hom.app (op W) q))
    (hμcover : ∀ (x y : sliceQuotientObjects J A B d U),
      (J.over U).CoversTop
        (fun i : Σ W : Over U, x.torsor.sheaf.obj.obj (op W) ×
          y.torsor.sheaf.obj.obj (op W) => i.1))
    (e : QuotientObject.pushforward (d := (J.overPullback AddCommGrpCat U).map d)
        (d' := (J.overPullback AddCommGrpCat U).map d) (𝟙 _) (𝟙 _) (by simp) ≅
      𝟭 (sliceQuotientObjects J A B d U))
    (he : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)),
      (e.inv.app x).toIso.hom.hom.hom.app (op W) p =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (𝟙 _))).hom.app (op W) p)
    {T : Cat.of (sliceQuotientObjects J A B d U) ⟶ Cat.of (sliceQuotientObjects J A B d U)}
    (hl : T = (QuotientObject.pushforward (d := (J.overPullback AddCommGrpCat U).map d)
        (d' := (J.overPullback AddCommGrpCat U).map d) (𝟙 _) (𝟙 _) (by simp)).toCatHom)
    (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
          letI : BraidedCategory (Cat.of (sliceQuotientObjects J A B d U)) := iB
          T.toFunctor.Braided)
    (φ₀ : A.over U ⟶ A.over U) (φ₁ : B.over U ⟶ B.over U)
    (comm : (J.overPullback AddCommGrpCat U).map d ≫ φ₁ =
      φ₀ ≫ (J.overPullback AddCommGrpCat U).map d)
    (h₀ : φ₀ = 𝟙 _) (h₁ : φ₁ = 𝟙 _)
    (iP : (QuotientObject.pushforward φ₀ φ₁ comm).Braided)
    (h : HEq iT iP)
    (hgen : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
        (μ _ _ W
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
        ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
          (μ x y W p q)) :
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) := iM
    letI : BraidedCategory (Cat.of (sliceQuotientObjects J A B d U)) := iB
    letI := iT
    letI : (𝟭 (sliceQuotientObjects J A B d U)).toCatHom.toFunctor.Monoidal :=
      (inferInstance : (𝟭 (sliceQuotientObjects J A B d U)).Monoidal)
    NatTrans.IsMonoidal (eqToHom hl ≫ e.hom.toCatHom₂ ≫ 𝟙 _).toNatTrans := by
  subst φ₀ φ₁
  letI := iP
  have hi : NatTrans.IsMonoidal e.inv := by
    apply NatTrans.IsMonoidal.of_tensor
    intro x y
    refine (Category.id_comp (e.inv.app (x ⊗ y))).trans ?_
    apply QuotientIso.ext
    apply Iso.ext
    let I := Σ W : Over U, x.torsor.sheaf.obj.obj (op W) × y.torsor.sheaf.obj.obj (op W)
    have cover : (J.over U).CoversTop (fun i : I => i.1) := hμcover x y
    refine Sheaf.Torsor.hom_ext_of_coversTop cover (fun i => μ x y i.1 i.2.1 i.2.2) ?_
    rintro ⟨W, p, q⟩
    change (e.inv.app (x ⊗ y)).toIso.hom.hom.hom.app (op W) (μ x y W p q) =
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
        ((e.inv.app x ⊗ₘ e.inv.app y).toIso.hom.hom.hom.app (op W) (μ x y W p q))
    erw [hμ (e.inv.app x) (e.inv.app y) W p q, he (x ⊗ y), he x, he y]
    exact (hgen x y W p q).symm
  letI : NatTrans.IsMonoidal e.symm.hom := hi
  have ht : NatTrans.IsMonoidal e.hom :=
    (inferInstance : NatTrans.IsMonoidal e.symm.inv)
  let I := 𝟭 (sliceQuotientObjects J A B d U)
  let iI : (𝟭 (sliceQuotientObjects J A B d U)).Braided := inferInstance
  exact @isMonoidal_eqToHom_conj (Cat.of (sliceQuotientObjects J A B d U))
    (Cat.of (sliceQuotientObjects J A B d U)) iM iM iB iB
    T I.toCatHom (QuotientObject.pushforward (𝟙 _) (𝟙 _) comm) I
    hl rfl iT iI iP iI h HEq.rfl e.hom ht

/-- For fibre-compatible data `F` from `[B/A]` to itself, every modification from `η(id)` to the
identity strong transformation whose component at `U` is, through the equalities of components,
the unit isomorphism `ι` of `QuotientObject.pushforward_coherence` on the slice site, has monoidal
components at every `U`. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification.isMonoidal"]
theorem QuotientObject.MonoidalStackMorphism.identity_modification_isMonoidal
    {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
    (F : QuotientObject.MonoidalStackMorphism J A B A B d d
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))))
    (hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d F)
    (Γ : Pseudofunctor.StrongTrans.Modification (F.trans (𝟙 _) (𝟙 _) (by simp))
      (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)))
    (hΓ : ∀ U : C,
      let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
      let e := ι ((J.overPullback AddCommGrpCat U).map d)
      ∃ (hl : (F.trans (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
          (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom)
        (hr : (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
          (𝟭 (sliceQuotientObjects J A B d U)).toCatHom),
        Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm)
    (U : C) :
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : ((F.trans (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩).toFunctor.Braided :=
        F.fiber (𝟙 _) (𝟙 _) (by simp) U
      letI : ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩).toFunctor.Monoidal :=
        inferInstanceAs (𝟭 ((abelianQuotientStack J A B d).obj ⟨op U⟩)).Monoidal
      NatTrans.IsMonoidal (Γ.app ⟨op U⟩).toNatTrans := by
  letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
  letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
  obtain ⟨hl, hr, h⟩ := hΓ U
  rw [h]
  let R := J.overPullback AddCommGrpCat U
  have ht := quotientPicardSection_spec J A B d
  have hu := (QuotientObject.pushforward_coherence (J := J.over U)).choose_spec.choose_spec
  have hμcover : ∀ (x y : sliceQuotientObjects J A B d U),
      (J.over U).CoversTop
        (fun i : Σ W : Over U, x.torsor.sheaf.obj.obj (op W) ×
          y.torsor.sheaf.obj.obj (op W) => i.1) := by
    intro x y W
    refine (J.over U).superset_covering ?_ ((x.torsor.prod y.torsor).coversTop W)
    rintro Z k ⟨⟨T, ⟨pq⟩⟩, a⟩
    exact ⟨⟨T, pq.1, pq.2⟩, a⟩
  refine QuotientObject.pushforward_identity_isMonoidal (d := d) U
    (quotientPicardSection J A B d U) (ht.1 U).2.2.2.2.2.2.2.2 hμcover _
    (hu.2.2.2.2.1 (R.map d)) hl (F.fiber (𝟙 _) (𝟙 _) (by simp) U) (R.map (𝟙 A)) (R.map (𝟙 B))
    (R.map_commSq (CommSq.mk (show d ≫ 𝟙 B = 𝟙 A ≫ d by simp))).w
    (R.map_id A) (R.map_id B) _ (hF.2.1 (𝟙 _) (𝟙 _) (by simp) U) ?_
  intro x y W p q
  have gen := (QuotientObject.pushforward_local_additive (d := d) (d' := d)
    U (R.map (𝟙 A)) 0 (R.map (𝟙 B)) 0
    (R.map_commSq (CommSq.mk (show d ≫ 𝟙 B = 𝟙 A ≫ d by simp))).w
    (by simp)).1.choose_spec x y W p q 0 0
  have hz : Multiplicative.ofAdd (0 : (A.over U).obj.obj (op W)) = 1 := rfl
  simpa only [zero_add, hz, map_one, one_smul] using gen

end HodgeAtoms.Stack
