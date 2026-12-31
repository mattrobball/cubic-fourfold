module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.total_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap_comp_projection
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

section Free

variable {X : Type*} [Category* X] {Y : Type*} [Category* Y] {X₁ : Type*} [Category* X₁]
  {Y₁ : Type*} [Category* Y₁] {X₂ : Type*} [Category* X₂] {Y₂ : Type*} [Category* Y₂]
  {D : Type*} [Category* D] {E : Type*} [Category* E]

/-- A square of functors commutes up to an isomorphism lying over identities of `D`. -/
private def CommutesOver (m : X ⥤ Y) (c : X ⥤ X₂) (d : Y ⥤ Y₂) (n : X₂ ⥤ Y₂) (π : Y₂ ⥤ D) : Prop :=
  ∃ e : m ⋙ d ≅ c ⋙ n, ∀ x, ∃ h, π.map (e.hom.app x) = eqToHom h

/-- The defining property of a square of functors commuting over a category. -/
private theorem commutesOver_elim {m : X ⥤ Y} {c : X ⥤ X₂} {d : Y ⥤ Y₂} {n : X₂ ⥤ Y₂} {π : Y₂ ⥤ D}
    (h : CommutesOver m c d n π) :
    ∃ e : m ⋙ d ≅ c ⋙ n, ∀ x, ∃ h, π.map (e.hom.app x) = eqToHom h := h

/-- Two adjacent squares of functors commuting over a category paste to a square commuting over
it. -/
private theorem commutesOver_paste (m : X ⥤ Y) (c : X ⥤ X₁) (d : Y ⥤ Y₁) (m₁ : X₁ ⥤ Y₁)
    (c₁ : X₁ ⥤ X₂) (d₁ : Y₁ ⥤ Y₂) (n : X₂ ⥤ Y₂) (p : Y₁ ⥤ D) (π : Y₂ ⥤ D) (F : D ⥤ E)
    (hd : d₁ ⋙ π = p) (e : m ⋙ d ≅ c ⋙ m₁) (R : X → D)
    (he : ∀ x, p.IsHomLift (𝟙 (R x)) (e.hom.app x)) (e₁ : m₁ ⋙ d₁ ≅ c₁ ⋙ n)
    (he₁ : ∀ x, ∃ h, π.map (e₁.hom.app x) = eqToHom h) :
    CommutesOver m (c ⋙ c₁) (d ⋙ d₁) n (π ⋙ F) := by
  subst hd
  refine ⟨NatIso.ofComponents (fun x => d₁.mapIso (e.app x) ≪≫ e₁.app (c.obj x)) ?_, fun x => ?_⟩
  · intro x y f
    have h1 := congrArg d₁.map (e.hom.naturality f)
    have h2 := e₁.hom.naturality (c.map f)
    simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj] at h1 h2
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Category.assoc]
    rw [reassoc_of% h1, h2]
  · obtain ⟨h₁, k₁⟩ := he₁ (c.obj x)
    have := he x
    have k := IsHomLift.fac' (d₁ ⋙ π) (𝟙 (R x)) (e.hom.app x)
    rw [Category.id_comp, eqToHom_trans] at k
    have k' : π.map (d₁.map (e.hom.app x)) = eqToHom _ := k
    refine ⟨congrArg F.obj ((IsHomLift.domain_eq (d₁ ⋙ π) (𝟙 (R x)) (e.hom.app x)).trans
      ((IsHomLift.codomain_eq (d₁ ⋙ π) (𝟙 (R x)) (e.hom.app x)).symm.trans h₁)), ?_⟩
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Functor.comp_map, Functor.map_comp]
    rw [k', k₁, eqToHom_map, eqToHom_map, eqToHom_trans]

end Free

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- The equivalence from the total category of the underlying stack of an action quotient to the
category of equivariant torsor maps. -/
private def quotientTotalComparison (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :=
  sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
    (stackActionQuotientSlicePresentation G X A).2.val.functor

private theorem quotientTotalComparison_isEquivalence (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    (quotientTotalComparison G X A).IsEquivalence := by
  have := sliceExtensionTotalComparison_isEquivalence
    (stackActionQuotientSlicePresentation G X A).1
  unfold quotientTotalComparison
  infer_instance

private theorem quotientTotalComparison_projection (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    quotientTotalComparison G X A ⋙ (stackActionQuotientProjection G A ⋙ Over.forget S) =
      Pseudofunctor.CoGrothendieck.forget
        (sliceExtension (stackActionQuotientSlicePresentation G X A).1) := by
  have h : sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X A).1 ⋙
        Over.forget S) =
      Pseudofunctor.CoGrothendieck.forget
        (sliceExtension (stackActionQuotientSlicePresentation G X A).1) :=
    Functor.ext_of_iso (sliceExtensionTotalComparisonProjection _)
      (fun A => A.fiber.2) (fun _ => rfl)
  refine Eq.trans ?_ h
  rw [← (stackActionQuotientSlicePresentation G X A).2.property]
  rfl

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The comparison of a quotient map with equivariant postcomposition on torsor totals, as a square
commuting over the base. -/
private theorem quotientMap_commutesOver (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (φ : A.action ⟶ B.action) :
    CommutesOver (Pseudofunctor.CoGrothendieck.map (stackActionQuotientMap G X Y A B φ).left)
      (quotientTotalComparison G X A) (quotientTotalComparison G Y B)
      (stackActionQuotientTotalMap G φ) (stackActionQuotientProjection G B ⋙ Over.forget S) := by
  obtain ⟨eS, hS⟩ := stackActionQuotientSliceMap_comparison G X Y A B φ
  have hP := stackActionQuotient_isStack G X A (stackActionQuotientSlicePresentation G X A).1
    (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G X A).2.property
  have hQ := stackActionQuotient_isStack G Y B (stackActionQuotientSlicePresentation G Y B).1
    (stackActionQuotientSlicePresentation G Y B).2.val
    (stackActionQuotientSlicePresentation G Y B).2.property
  obtain ⟨eO, hO⟩ := StackOver.ofSliceMap_comparison hP.1 hQ.1 hP.2 hQ.2
    (stackActionQuotientSliceMap G X Y A B φ)
  have key := commutesOver_paste _ _ _ _ (stackActionQuotientSlicePresentation G X A).2.val.functor
    (stackActionQuotientSlicePresentation G Y B).2.val.functor (stackActionQuotientTotalMap G φ)
    _ (stackActionQuotientProjection G B) (Over.forget S)
    (stackActionQuotientSlicePresentation G Y B).2.property eO _ hO eS hS
  exact key

/-- The comparison of a quotient map with equivariant postcomposition on torsor totals. -/
private theorem exists_quotientMap_comparison (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (φ : A.action ⟶ B.action) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (stackActionQuotientMap G X Y A B φ).left ⋙
          quotientTotalComparison G Y B ≅
        quotientTotalComparison G X A ⋙ stackActionQuotientTotalMap G φ,
      ∀ x, ∃ h, (stackActionQuotientProjection G B ⋙ Over.forget S).map (e.hom.app x) =
        eqToHom h :=
  commutesOver_elim (quotientMap_commutesOver G X Y A B φ)

/-- Two morphisms of pseudofunctors whose total functors are isomorphic over the base to the same
functor, after a full and faithful comparison over the base, are isomorphic. -/
private theorem exists_iso_of_total_model {C : Type*} [Category* C]
    {F P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {T : Type*} [Category* T] (π : T ⥤ C)
    (c : P.CoGrothendieck ⥤ T) [c.Full] [c.Faithful]
    (hc : c ⋙ π = Pseudofunctor.CoGrothendieck.forget P) (k k' : F ⟶ P)
    (K : F.CoGrothendieck ⥤ T) (e : Pseudofunctor.CoGrothendieck.map k ⋙ c ≅ K)
    (e' : Pseudofunctor.CoGrothendieck.map k' ⋙ c ≅ K)
    (he : ∀ x, ∃ h, π.map (e.hom.app x) = eqToHom h)
    (he' : ∀ x, ∃ h, π.map (e'.hom.app x) = eqToHom h) : Nonempty (k ≅ k') := by
  let θ := Functor.fullyFaithfulCancelRight c (e ≪≫ e'.symm)
  have hθ : ∀ x, (θ.hom.app x).base = 𝟙 x.base := fun x => by
    have hm : c.map (θ.hom.app x) = e.hom.app x ≫ e'.inv.app x := by simp [θ]
    obtain ⟨h₁, a⟩ := he x
    obtain ⟨h₂, b⟩ := he' x
    have b' : π.map (e'.inv.app x) = eqToHom h₂.symm := by
      rw [← cancel_epi (π.map (e'.hom.app x)), ← π.map_comp, e'.hom_inv_id_app,
        CategoryTheory.Functor.map_id, b, eqToHom_trans, eqToHom_refl]
    have hf := Functor.congr_hom hc (θ.hom.app x)
    rw [Functor.comp_map, hm, π.map_comp, a, b', eqToHom_trans] at hf
    change (Pseudofunctor.CoGrothendieck.forget P).map (θ.hom.app x) = 𝟙 x.base
    have hf' := congrArg (fun m => eqToHom (Functor.congr_obj hc
      ((Pseudofunctor.CoGrothendieck.map k).obj x)).symm ≫ m ≫
        eqToHom (Functor.congr_obj hc ((Pseudofunctor.CoGrothendieck.map k').obj x))) hf
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] at hf'
    exact hf'.symm
  obtain ⟨i, -⟩ := exists_strongTransIso_of_total k k' θ hθ
  exact ⟨i⟩

/-- The square of quotient maps along an action equivalent to the action-diagram 2-fibre product
is 2-Cartesian. -/
theorem stackActionQuotient_twoFibreProduct_isTwoCartesian
    (X₀ X₁ X₂ W : FppfSliceStack S)
    (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₀.val)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₁.val)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₂.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (α : A.action ⟶ (coherentActionTwoFibreProductAction G f g).action)
    (hα : ∀ x, (α.app x).toFunctor.IsEquivalence) :
    IsTwoCartesian
      (stackActionQuotientMap G W X₁ A A₁ (α ≫ coherentActionTwoFibreProductFst G f g)).left
      (stackActionQuotientMap G W X₂ A A₂ (α ≫ coherentActionTwoFibreProductSnd G f g)).left
      (stackActionQuotientMap G X₁ X₀ A₁ A₀ f).left
      (stackActionQuotientMap G X₂ X₀ A₂ A₀ g).left := by
  obtain ⟨ε, hv, full, ess⟩ := exists_stackActionQuotientTotal_square G f g α hα
  obtain ⟨eQ, heQ⟩ := exists_quotientMap_comparison G X₁ X₀ A₁ A₀ f
  obtain ⟨et₀, het₀⟩ := exists_quotientMap_comparison G X₂ X₀ A₂ A₀ g
  obtain ⟨eK₀, heK₀⟩ := exists_quotientMap_comparison G W X₁ A A₁
    (α ≫ coherentActionTwoFibreProductFst G f g)
  obtain ⟨ep, hep⟩ := exists_quotientMap_comparison G W X₂ A A₂
    (α ≫ coherentActionTwoFibreProductSnd G f g)
  have := quotientTotalComparison_isEquivalence G W A
  have := quotientTotalComparison_isEquivalence G X₀ A₀
  have := quotientTotalComparison_isEquivalence G X₁ A₁
  have := quotientTotalComparison_isEquivalence G X₂ A₂
  have hK' : ∀ {Z : FppfSliceStack S} (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
      {Z' : FppfSliceStack S} (B' : CoherentGroupPresheafAction (yonedaGrp.obj G) Z'.val)
      (δ : B.action ⟶ B'.action),
      stackActionQuotientTotalMap G δ ⋙ (stackActionQuotientProjection G B' ⋙ Over.forget S) =
        stackActionQuotientProjection G B ⋙ Over.forget S := by
    intro Z B Z' B' δ
    rw [← Functor.assoc, stackActionQuotientTotalMap_comp_projection]
  have hforget : ∀ x, ∃ h, (stackActionQuotientProjection G A₀ ⋙ Over.forget S).map
      (ε.hom.app x) = eqToHom h := fun x => by
    obtain ⟨h, e⟩ := hv x
    exact ⟨congrArg (Over.forget S).obj h, by rw [Functor.comp_map, e, eqToHom_map]⟩
  obtain ⟨k, t, eK, et, sq, heK, het, -⟩ := exists_twoCartesianSquareAt_of_models_iso
    (P := (stackActionQuotient G X₁ A₁).X.toSchPseudofunctor)
    (H := (stackActionQuotient G X₀ A₀).X.toSchPseudofunctor)
    (Y := (stackActionQuotient G X₂ A₂).X.toSchPseudofunctor)
    (F := (stackActionQuotient G W A).X.toSchPseudofunctor)
    (fun U => (stackActionQuotient G X₁ A₁).X.isGroupoid U)
    (fun U => (stackActionQuotient G X₀ A₀).X.isGroupoid U)
    (fun U => (stackActionQuotient G X₂ A₂).X.isGroupoid U)
    (stackActionQuotientMap G X₁ X₀ A₁ A₀ f).left
    (stackActionQuotientMap G W X₂ A A₂ (α ≫ coherentActionTwoFibreProductSnd G f g)).left
    (stackActionQuotientProjection G A ⋙ Over.forget S)
    (stackActionQuotientProjection G A₁ ⋙ Over.forget S)
    (stackActionQuotientProjection G A₀ ⋙ Over.forget S)
    (stackActionQuotientProjection G A₂ ⋙ Over.forget S)
    (hK' A A₁ _) (hK' A₁ A₀ f) (hK' A₂ A₀ g)
    (quotientTotalComparison G W A) (quotientTotalComparison G X₁ A₁)
    (quotientTotalComparison G X₀ A₀) (quotientTotalComparison G X₂ A₂)
    (quotientTotalComparison_projection G W A) (quotientTotalComparison_projection G X₁ A₁)
    (quotientTotalComparison_projection G X₀ A₀) (quotientTotalComparison_projection G X₂ A₂)
    eQ heQ ep hep ε hforget full ess
  obtain ⟨iK⟩ := exists_iso_of_total_model (stackActionQuotientProjection G A₁ ⋙ Over.forget S)
    (quotientTotalComparison G X₁ A₁) (quotientTotalComparison_projection G X₁ A₁) k
    (stackActionQuotientMap G W X₁ A A₁ (α ≫ coherentActionTwoFibreProductFst G f g)).left
    _ eK eK₀ heK heK₀
  obtain ⟨it⟩ := exists_iso_of_total_model (stackActionQuotientProjection G A₀ ⋙ Over.forget S)
    (quotientTotalComparison G X₀ A₀) (quotientTotalComparison_projection G X₀ A₀) t
    (stackActionQuotientMap G X₂ X₀ A₂ A₀ g).left _ et et₀ het het₀
  exact isTwoCartesian_of_iso_top_bot (A := (stackActionQuotient G W A).X)
    (B := (stackActionQuotient G X₁ A₁).X) (C := (stackActionQuotient G X₂ A₂).X)
    (D := (stackActionQuotient G X₀ A₀).X) iK it
    ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩

end HodgeAtoms.Stack
