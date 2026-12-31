module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.value
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.derived
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.quotient_site_value
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.representative_points

/-!
# Picard representatives along a change of site and an exact functor

A section of the first homology of an object of the derived category may be the class of a point of
the derived Picard stack. This is compared on two sites, both equivalent to a third one, for the
images of one object under exact functors which agree on the third site.
-/

public section

set_option autoImplicit false

universe w v u v₁ u₁ v₂ u₂ t₁ t₂

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  [HasSheafify J₁ AddCommGrpCat.{w}] [HasDerivedCategory.{t₁} (Sheaf J₁ AddCommGrpCat.{w})]
  [∀ U : C₁, HasWeakSheafify (J₁.over U) (Type w)]
  [∀ U : C₁, (J₁.over U).WEqualsLocallyBijective (Type w)]

variable {M : Type*} [Category* M] [Abelian M] [HasDerivedCategory M]

/-- An exact functor takes the class of the universal cycle of a complex which represents `Y` to the
class of the universal cycle of its image, up to the commutation of the functor with truncation and
with homology. -/
theorem map_universalClass_comp {N : Type*} [Category* N] [Abelian N] [HasDerivedCategory N]
    (G : M ⥤ N) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex M ℤ) {Y : DerivedCategory M} (e : DerivedCategory.Q.obj K ⟶ Y) :
    G.map (derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2)) ≫
        (DerivedCategory.homologyFunctor M 1).map e) ≫
        (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y =
      (goodTruncationArrowMapIso G K).hom.right ≫
        derivedCycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (kernel.ι (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2))
          (kernel.condition _) ≫
        (DerivedCategory.homologyFunctor N 1).map
          (G.mapDerivedCategoryFactors.inv.app K ≫ G.mapDerivedCategory.map e) := by
  have h := derivedCycleClass_functor_rep G K e (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2))
  have h' := comp_derivedCycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (goodTruncationArrowMapIso G K).hom.right
    (kernel.ι (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2)) (kernel.condition _)
  have h'' : ∀ {T : N} {x y : T ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X 1}
      (hxy : x = y) (hx : x ≫ ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2 = 0)
      (hy : y ≫ ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2 = 0),
      derivedCycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) x hx =
        derivedCycleClass ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) y hy := by
    rintro T x _ rfl hx hy
    rfl
  have h1 := (congrArg (· ≫ (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y) h).symm
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
  refine h1.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_)
  refine (congrArg (· ≫ _) (h'.trans (h'' (goodTruncationArrowMapIso_right_ι G K) _
    (map_cycle_d G K _ (kernel.condition _)))).symm).trans ?_
  exact Category.assoc _ _ _

/-- For a complex which represents `Y` and an exact functor `G`, some complex represents the image of
`Y`, with truncated arrow, formed with any zero morphisms, the image of the one of `K`, compatibly with
the maps which send cycles to their classes. -/
theorem exists_representative_of_exact {N : Type*} [Category* N] [Abelian N] [HasDerivedCategory N]
    (G : M ⥤ N) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex M ℤ) {Y : DerivedCategory M} (e : DerivedCategory.Q.obj K ≅ Y)
    {c : ((goodTruncationArrow M).obj K).right ⟶ (DerivedCategory.homologyFunctor M 1).obj Y}
    (hcK : c = derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2)) ≫
      (DerivedCategory.homologyFunctor M 1).map e.hom) :
    ∃ (K' : CochainComplex N ℤ) (ψ : DerivedCategory.Q.obj K' ≅ G.mapDerivedCategory.obj Y),
      ∀ [HasZeroMorphisms N] [HasKernels N] [HasCokernels N],
      ∃ τ : Arrow.mk (G.map ((goodTruncationArrow M).obj K).hom) ≅
        (transportedGoodTruncationArrow (A := N)
          (@Preadditive.preadditiveHasZeroMorphisms _ _
            (inferInstance : Abelian N).toPreadditive)).obj K',
      τ.hom.right ≫ cokernel.π ((transportedGoodTruncationArrow (A := N)
          (@Preadditive.preadditiveHasZeroMorphisms _ _
            (inferInstance : Abelian N).toPreadditive)).obj K').hom ≫
          (truncationCokernelIso K').hom ≫ (DerivedCategory.homologyFunctor N 1).map ψ.hom =
        @CategoryStruct.comp N _ (G.obj ((goodTruncationArrow M).obj K).right)
          (G.obj ((DerivedCategory.homologyFunctor M 1).obj Y))
          ((DerivedCategory.homologyFunctor N 1).obj (G.mapDerivedCategory.obj Y))
          (G.map c)
          ((G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y) := by
  subst hcK
  refine ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
    G.mapDerivedCategoryFactors.symm.app K ≪≫ G.mapDerivedCategory.mapIso e, ?_⟩
  intro z' hk hc
  obtain rfl : z' = (@Preadditive.preadditiveHasZeroMorphisms _ _
    (inferInstance : Abelian N).toPreadditive) := Subsingleton.elim _ _
  refine ⟨goodTruncationArrowMapIso G K, ?_⟩
  refine Eq.trans ?_ (map_universalClass_comp G K e.hom).symm
  refine congrArg ((goodTruncationArrowMapIso G K).hom.right ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (cokernel_π_truncationCokernelIso _))

omit [HasDerivedCategory.{t₁} (Sheaf J₁ AddCommGrpCat.{w})]
  [∀ U : C₁, HasWeakSheafify (J₁.over U) (Type w)]
  [∀ U : C₁, (J₁.over U).WEqualsLocallyBijective (Type w)] in
/-- The comparison of the values of quotient objects on two equivalent sites, when the arrow on the
second site is replaced by an isomorphic one. -/
theorem exists_quotientObjectValue_iff_of_arrow_iso
    {A B F : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} (H : C ⥤ C₁) [H.IsEquivalence]
    [H.IsDenseSubsite J J₁] {A₁ B₁ F₁ F₂ : Sheaf J₁ AddCommGrpCat.{w}}
    {d₁ : A₁ ⟶ B₁} {q : Arrow (Sheaf J₁ AddCommGrpCat.{w})} (τ : Arrow.mk d₁ ≅ q)
    (r : F₁ ⟶ F₂) [IsIso r]
    (e₀ : A.obj ≅ H.op ⋙ A₁.obj) (e₁ : B.obj ≅ H.op ⋙ B₁.obj)
    (hd : d.hom ≫ e₁.hom = e₀.hom ≫ Functor.whiskerLeft H.op d₁.hom)
    (γ : cokernel d ⟶ F) (γ₂ : cokernel q.hom ⟶ F₂) (φ : F.obj ≅ H.op ⋙ F₁.obj) (c : B₁ ⟶ F₁)
    (hc : (cokernel.π d ≫ γ).hom ≫ φ.hom = e₁.hom ≫ Functor.whiskerLeft H.op c.hom)
    (hγ : τ.hom.right ≫ cokernel.π q.hom ≫ γ₂ = c ≫ r)
    (U : C) (s : F.obj.obj (op U)) :
    (∃ (y : (abelianQuotientStack J A B d).CoGrothendieck) (ρ : y.base ≅ U),
        quotientObjectValue γ y.base y.fiber = F.obj.map ρ.hom.op s) ↔
      ∃ (y : (abelianQuotientStack J₁ q.left q.right q.hom).CoGrothendieck)
        (ρ : y.base ≅ H.obj U), quotientObjectValue γ₂ y.base y.fiber =
          F₂.obj.map ρ.hom.op (r.hom.app (op (H.obj U)) (φ.hom.app (op U) s)) := by
  refine exists_quotientObjectValue_iff_of_site H
    (e₀ ≪≫ Functor.isoWhiskerLeft H.op ((sheafToPresheaf J₁ AddCommGrpCat.{w}).mapIso
      (Arrow.leftFunc.mapIso τ)))
    (e₁ ≪≫ Functor.isoWhiskerLeft H.op ((sheafToPresheaf J₁ AddCommGrpCat.{w}).mapIso
      (Arrow.rightFunc.mapIso τ))) ?_ γ γ₂
    (φ ≪≫ Functor.isoWhiskerLeft H.op ((sheafToPresheaf J₁ AddCommGrpCat.{w}).mapIso
      (asIso r))) ?_ U s
  · exact ((CommSq.mk hd).vert_comp (CommSq.mk (congrArg (fun q => Functor.whiskerLeft H.op
      ((sheafToPresheaf J₁ AddCommGrpCat.{w}).map q)) τ.hom.w.symm))).w
  · exact ((CommSq.mk hc).vert_comp (CommSq.mk (congrArg (fun q => Functor.whiskerLeft H.op
      ((sheafToPresheaf J₁ AddCommGrpCat.{w}).map q)) hγ.symm))).w

/-- The comparison of quotient objects and Picard points for the image of a complex under an exact
functor `G`. -/
theorem exists_quotientObjectValue_iff_of_exact
    {A B F : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} (H : C ⥤ C₁) [H.IsEquivalence]
    [H.IsDenseSubsite J J₁] (G : M ⥤ Sheaf J₁ AddCommGrpCat.{w}) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex M ℤ) {Y : DerivedCategory M} (e : DerivedCategory.Q.obj K ≅ Y)
    {c : ((goodTruncationArrow M).obj K).right ⟶ (DerivedCategory.homologyFunctor M 1).obj Y}
    (hcK : c = derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2)) ≫
      (DerivedCategory.homologyFunctor M 1).map e.hom)
    (e₀ : A.obj ≅ H.op ⋙ (G.obj ((goodTruncationArrow M).obj K).left).obj)
    (e₁ : B.obj ≅ H.op ⋙ (G.obj ((goodTruncationArrow M).obj K).right).obj)
    (hd : d.hom ≫ e₁.hom = e₀.hom ≫ Functor.whiskerLeft H.op
      (G.map ((goodTruncationArrow M).obj K).hom).hom)
    (γ : cokernel d ⟶ F)
    (φ : F.obj ≅ H.op ⋙ (G.obj ((DerivedCategory.homologyFunctor M 1).obj Y)).obj)
    (hc : (cokernel.π d ≫ γ).hom ≫ φ.hom = e₁.hom ≫ Functor.whiskerLeft H.op (G.map c).hom)
    (U : C) (s : F.obj.obj (op U)) :
    (∃ (y : (abelianQuotientStack J A B d).CoGrothendieck) (ρ : y.base ≅ U),
        quotientObjectValue γ y.base y.fiber = F.obj.map ρ.hom.op s) ↔
      ∃ (z : (picardStackOfDerivedComplex J₁ (G.mapDerivedCategory.obj Y)).CoGrothendieck)
        (ρ : z.base ≅ H.obj U),
        picardPointClass (G.mapDerivedCategory.obj Y) (isPicardStackOf_of_eq _ rfl) z =
          ((DerivedCategory.homologyFunctor (Sheaf J₁ AddCommGrpCat.{w}) 1).obj
            (G.mapDerivedCategory.obj Y)).obj.map ρ.hom.op
            (((G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y).hom.app (op (H.obj U))
              (φ.hom.app (op U) s)) := by
  refine (exists_representative_of_exact G K e hcK).elim fun K' h => h.elim fun ψ h =>
    h.elim fun τ hτ => ?_
  have h₁ := exists_quotientObjectValue_iff_of_arrow_iso H τ
    (F₁ := G.obj ((DerivedCategory.homologyFunctor M 1).obj Y))
    (F₂ := (DerivedCategory.homologyFunctor (Sheaf J₁ AddCommGrpCat.{w}) 1).obj
      (G.mapDerivedCategory.obj Y))
    ((G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y) e₀ e₁ hd γ (by
      with_reducible
        exact (truncationCokernelIso (A := Sheaf J₁ AddCommGrpCat.{w}) K').hom ≫
          (DerivedCategory.homologyFunctor (Sheaf J₁ AddCommGrpCat.{w}) 1).map ψ.hom)
    φ _ hc (by with_reducible exact hτ) U s
  refine Iff.trans h₁ (Iff.symm ?_)
  with_reducible
    exact exists_picardPointClass_iff_quotientObjectValue K' ψ (isPicardStackOf_of_eq _ rfl) rfl _
      (fun γ' h => eq_of_heq h) _

variable {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  [HasSheafify J₂ AddCommGrpCat.{w}] [HasDerivedCategory.{t₂} (Sheaf J₂ AddCommGrpCat.{w})]
  [∀ U : C₂, HasWeakSheafify (J₂.over U) (Type w)]
  [∀ U : C₂, (J₂.over U).WEqualsLocallyBijective (Type w)]
  {M' : Type*} [Category* M'] [Abelian M'] [HasDerivedCategory M']

/-- Let two sites be equivalent to a third one, let `G₁` and `G₂` be exact functors to abelian
sheaves on them, and let `L` be an exact functor between their sources such that `G₁` and `L`
followed by `G₂` agree on the third site. A section of the first homology of `Y` is represented by a
point of the derived Picard stack of the image of `Y` if and only if the matching section for an
object isomorphic to the image of `Y` under `L` is. -/
theorem exists_picardPointClass_iff_of_exact_equivalence
    (H₁ : C ⥤ C₁) [H₁.IsEquivalence] [H₁.IsDenseSubsite J J₁]
    (H₂ : C ⥤ C₂) [H₂.IsEquivalence] [H₂.IsDenseSubsite J J₂]
    (G₁ : M ⥤ Sheaf J₁ AddCommGrpCat.{w}) [G₁.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    (G₂ : M' ⥤ Sheaf J₂ AddCommGrpCat.{w}) [G₂.Additive]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
    (L : M ⥤ M') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (t : ∀ N : M, H₁.op ⋙ (G₁.obj N).obj ≅ H₂.op ⋙ (G₂.obj (L.obj N)).obj)
    (nat : ∀ {N N' : M} (f : N ⟶ N'), Functor.whiskerLeft H₁.op (G₁.map f).hom ≫ (t N').hom =
      (t N).hom ≫ Functor.whiskerLeft H₂.op (G₂.map (L.map f)).hom)
    {Y : DerivedCategory M} {T : DerivedCategory M'} (i : L.mapDerivedCategory.obj Y ≅ T)
    (U : C) (s : (G₁.obj ((DerivedCategory.homologyFunctor M 1).obj Y)).obj.obj (op (H₁.obj U))) :
    (∃ (z : (picardStackOfDerivedComplex J₁ (G₁.mapDerivedCategory.obj Y)).CoGrothendieck)
        (ρ : z.base ≅ H₁.obj U),
        picardPointClass (G₁.mapDerivedCategory.obj Y) (isPicardStackOf_of_eq _ rfl) z =
          ((DerivedCategory.homologyFunctor (Sheaf J₁ AddCommGrpCat.{w}) 1).obj
            (G₁.mapDerivedCategory.obj Y)).obj.map ρ.hom.op
            (((G₁.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y).hom.app
              (op (H₁.obj U)) s)) ↔
      ∃ (z : (picardStackOfDerivedComplex J₂ (G₂.mapDerivedCategory.obj T)).CoGrothendieck)
        (ρ : z.base ≅ H₂.obj U),
        picardPointClass (G₂.mapDerivedCategory.obj T) (isPicardStackOf_of_eq _ rfl) z =
          ((DerivedCategory.homologyFunctor (Sheaf J₂ AddCommGrpCat.{w}) 1).obj
            (G₂.mapDerivedCategory.obj T)).obj.map ρ.hom.op
            (((G₂.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app T).hom.app (op (H₂.obj U))
              ((G₂.map ((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y ≫
                (DerivedCategory.homologyFunctor M' 1).map i.hom)).hom.app (op (H₂.obj U))
                  ((t ((DerivedCategory.homologyFunctor M 1).obj Y)).hom.app (op U) s))) := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K : CochainComplex M ℤ, Nonempty (DerivedCategory.Q.obj K ≅ Y) :=
    ⟨DerivedCategory.Q.objPreimage Y, ⟨DerivedCategory.Q.objObjPreimageIso Y⟩⟩
  obtain ⟨c, hcK⟩ : ∃ c, c = derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2)) ≫
    (DerivedCategory.homologyFunctor M 1).map e.hom := ⟨_, rfl⟩
  have hq : ((goodTruncationArrow M).obj K).hom ≫ c = 0 := by
    have h0 : cokernel.π ((goodTruncationArrow M).obj K).hom ≫ (truncationCokernelIso K).hom ≫
        (DerivedCategory.homologyFunctor M 1).map e.hom = c :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (DerivedCategory.homologyFunctor M 1).map e.hom)
          (cokernel_π_truncationCokernelIso K)).trans hcK.symm)
    rw [← h0, ← Category.assoc, cokernel.condition, zero_comp]
  have hq₁ : G₁.map ((goodTruncationArrow M).obj K).hom ≫ G₁.map c = 0 :=
    (G₁.map_comp _ _).symm.trans ((congrArg G₁.map hq).trans (G₁.map_zero _ _))
  have hd0 : (H₁.sheafPushforwardContinuous AddCommGrpCat.{w} J J₁).map
        (G₁.map ((goodTruncationArrow M).obj K).hom) ≫
      (H₁.sheafPushforwardContinuous AddCommGrpCat.{w} J J₁).map (G₁.map c) = 0 :=
    (Functor.map_comp _ _ _).symm.trans
      ((congrArg (H₁.sheafPushforwardContinuous AddCommGrpCat.{w} J J₁).map hq₁).trans rfl)
  obtain ⟨γ, hγ⟩ : ∃ γ, cokernel.π ((H₁.sheafPushforwardContinuous AddCommGrpCat.{w} J J₁).map
        (G₁.map ((goodTruncationArrow M).obj K).hom)) ≫ γ =
      (H₁.sheafPushforwardContinuous AddCommGrpCat.{w} J J₁).map (G₁.map c) :=
    ⟨cokernel.desc _ _ hd0, cokernel.π_desc _ _ _⟩
  have hW : ∀ {P Q R : M'} (f : P ⟶ Q) (g : Q ⟶ R),
      Functor.whiskerLeft H₂.op (G₂.map (f ≫ g)).hom =
        Functor.whiskerLeft H₂.op (G₂.map f).hom ≫ Functor.whiskerLeft H₂.op (G₂.map g).hom :=
    fun f g => congrArg (fun r => Functor.whiskerLeft H₂.op ((sheafToPresheaf J₂ AddCommGrpCat.{w}).map r))
      (G₂.map_comp f g)
  refine (exists_quotientObjectValue_iff_of_exact H₁ G₁ K e hcK (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) γ (Iso.refl _) ?_ U s).symm.trans ?_
  · rw [hγ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have hτ : L.map ((goodTruncationArrow M).obj K).hom ≫ (goodTruncationArrowMapIso L K).hom.right =
        (goodTruncationArrowMapIso L K).hom.left ≫ ((goodTruncationArrow M').obj
          ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom :=
      (goodTruncationArrowMapIso L K).hom.w.symm
    have h₁ : L.map c ≫ (L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y ≫
          (DerivedCategory.homologyFunctor M' 1).map i.hom =
        (goodTruncationArrowMapIso L K).hom.right ≫
          derivedCycleClass ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (kernel.ι (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2))
            (kernel.condition _) ≫ (DerivedCategory.homologyFunctor M' 1).map
              (L.mapDerivedCategoryFactors.inv.app K ≫ L.mapDerivedCategory.map e.hom ≫
                i.hom) := by
      subst hcK
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (map_universalClass_comp L K e.hom)).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ?_)))
      exact (Functor.map_comp _ _ _).symm.trans (congrArg _ (Category.assoc _ _ _))
    refine exists_quotientObjectValue_iff_of_exact H₂ G₂
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (L.mapDerivedCategoryFactors.symm.app K ≪≫ L.mapDerivedCategory.mapIso e ≪≫ i) rfl
      (t _ ≪≫ Functor.isoWhiskerLeft H₂.op ((sheafToPresheaf J₂ AddCommGrpCat.{w}).mapIso
        (G₂.mapIso (Arrow.leftFunc.mapIso (goodTruncationArrowMapIso L K)))))
      (t _ ≪≫ Functor.isoWhiskerLeft H₂.op ((sheafToPresheaf J₂ AddCommGrpCat.{w}).mapIso
        (G₂.mapIso (Arrow.rightFunc.mapIso (goodTruncationArrowMapIso L K))))) ?_ γ
      (t _ ≪≫ Functor.isoWhiskerLeft H₂.op ((sheafToPresheaf J₂ AddCommGrpCat.{w}).mapIso
        (G₂.mapIso ((L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
          (DerivedCategory.homologyFunctor M' 1).mapIso i)))) ?_ U s
    · have h := (hW _ _).symm.trans ((congrArg
        (fun q => Functor.whiskerLeft H₂.op (G₂.map q).hom) hτ).trans (hW _ _))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nat _)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)
    · have h := (hW _ _).symm.trans ((congrArg
        (fun q => Functor.whiskerLeft H₂.op (G₂.map q).hom) h₁).trans (hW _ _))
      rw [hγ]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nat c)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

end HodgeAtoms.Stack
