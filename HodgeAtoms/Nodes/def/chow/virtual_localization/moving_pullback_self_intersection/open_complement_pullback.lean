module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback.fully_faithful_lift

/-!
# Unconditional off-diagonal deformation specialization vanishing

Constructs the canonical fibrewise equivalences
- `e₂ : U_S ≃ S_D ×_{D.total} U` over `S_D` and `U`, and
- `e₁ : U_S ≃ S ×_Z U` over `U`,
where `S_D = S.inverseImage D.projection.left`, `Z_S = D.zero.inverseImage (S_D.inclusionOver D.total).left`,
`U = (D.zero.openComplement D.total).1`, and `U_S = (Z_S.openComplement (S_D.toStackOver D.total)).1`.
Combining these with `twoFibreProductFst_flat_pureDimension_of_isTwoCartesian` and
`stackDeformationSpecialization_comp_closedPushforward_eq_zero_of_disjoint` yields
unconditional off-diagonal specialization vanishing.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Helper: given `S : ClosedSubstack Z.X` and `D : StackDeformationSpace w`, the open substack
`U_S = S_D \ Z_S` maps to `U = D.total \ D.zero` over the base by forgetting membership in `S_D`. -/
def openComplementSubstackToOpen
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) :
    let S_D := S.inverseImage D.projection.left
    let Z_S := D.zero.inverseImage (S_D.inclusionOver D.total).left
    let U := (D.zero.openComplement D.total).1
    let U_S := (Z_S.openComplement (S_D.toStackOver D.total)).1
    StackOver.Hom U_S U := by
  intro S_D Z_S U U_S
  let jS := (Z_S.openComplement (S_D.toStackOver D.total)).2
  let incl := S_D.inclusionOver D.total
  let φ : StackInGroupoids.Hom U_S.X D.total.X := jS.left.vcomp incl.left
  have hprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : U_S.X.toSchPseudofunctor.obj T),
      (D.zero.openComplementObjects D.total.X).prop T ((φ.app T).toFunctor.obj w) := by
    intro T w K _ f hf
    haveI : (D.zero.objects.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
      D.zero.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have hw := w.2 K f
    refine hw ?_
    exact (ClosedSubstack.mem_inverseImage_iff (W := D.zero) (f := incl.left)
      ⟨op (Spec (.of K))⟩
      (((S_D.toStackOver D.total).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w.1)).mpr
      ((D.zero.objects.prop _).prop_of_iso
        ((Cat.Hom.toNatIso (incl.left.naturality f.op.toLoc)).app w.1).symm hf)
  let L := IntegralSubstack.fullSubstackLift (D.zero.openComplementObjects D.total.X)
    (D.zero.openComplement_isStack D.total.X) φ hprop
  refine Over.homMk L ?_
  apply strongTrans_eq_of_pt
  intro T x
  rfl

/-- Helper: `U_S` maps to `S` over the base via `D.projection`. -/
def openComplementSubstackToClosed
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) :
    let S_D := S.inverseImage D.projection.left
    let Z_S := D.zero.inverseImage (S_D.inclusionOver D.total).left
    let U_S := (Z_S.openComplement (S_D.toStackOver D.total)).1
    StackOver.Hom U_S (S.toStackOver Z) := by
  intro S_D Z_S U_S
  let jS := (Z_S.openComplement (S_D.toStackOver D.total)).2
  let φ : StackInGroupoids.Hom U_S.X Z.X :=
    jS.left.vcomp ((S_D.inclusionOver D.total).left.vcomp D.projection.left)
  have hprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : U_S.X.toSchPseudofunctor.obj T),
      S.objects.prop T ((φ.app T).toFunctor.obj w) := by
    intro T w
    exact (ClosedSubstack.mem_inverseImage_iff (W := S) (f := D.projection.left) T w.1.1).mp w.1.2
  letI : S.objects.IsClosedUnderMapObj := S.isClosedUnderMapObj
  let L := IntegralSubstack.fullSubstackLift S.objects S.isStack φ hprop
  refine Over.homMk L ?_
  apply strongTrans_eq_of_pt
  intro T x
  show Z.str ((D.projection.left.app (.mk (op T))).toFunctor.obj x.1.1) = D.total.str x.1.1
  exact D.projection.str_app T x.1.1


/-- A point of `S_D` whose image in the total space is isomorphic to a point off the zero fibre is
off the zero fibre of `S_D`. -/
private theorem not_mem_zero_of_iso
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((S.inverseImage D.projection.left).toStackOver D.total).X.toSchPseudofunctor.obj T)
    (y : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.obj T)
    (e : (((S.inverseImage D.projection.left).inclusionOver D.total).left.app T).toFunctor.obj x ≅
      ((D.zero.openComplement D.total).2.left.app T).toFunctor.obj y) :
    ((D.zero.inverseImage ((S.inverseImage D.projection.left).inclusionOver
      D.total).left).openComplementObjects
        ((S.inverseImage D.projection.left).toStackOver D.total).X).prop T x := by
  intro K _ g hg
  have : (D.zero.objects.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
    D.zero.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
  have hg' := (ClosedSubstack.mem_inverseImage_iff (W := D.zero)
    (f := ((S.inverseImage D.projection.left).inclusionOver D.total).left)
      ⟨op (Spec (.of K))⟩ _).mp hg
  exact y.2 K g ((D.zero.objects.prop _).prop_of_iso
    (((Cat.Hom.toNatIso (((S.inverseImage D.projection.left).inclusionOver
      D.total).left.naturality g.op.toLoc)).app x).trans
      ((D.total.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e)) hg')

/-- The inclusion of a closed substack is fully faithful over every scheme. -/
private theorem inclusionOver_app_fullyFaithful {B : Scheme.{u}} (X : StackOver B)
    (S : ClosedSubstack X.X) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((S.inclusionOver X).left.app T).toFunctor.Full ∧
      ((S.inclusionOver X).left.app T).toFunctor.Faithful :=
  ⟨inferInstanceAs (S.objects.prop T).ι.Full, inferInstanceAs (S.objects.prop T).ι.Faithful⟩

/-- The inclusion of the open complement of a closed substack is fully faithful over every
scheme. -/
private theorem openComplement_app_fullyFaithful {B : Scheme.{u}} (X : StackOver B)
    (S : ClosedSubstack X.X) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((S.openComplement X).2.left.app T).toFunctor.Full ∧
      ((S.openComplement X).2.left.app T).toFunctor.Faithful :=
  ⟨inferInstanceAs ((S.openComplementObjects X.X).prop T).ι.Full,
    inferInstanceAs ((S.openComplementObjects X.X).prop T).ι.Faithful⟩

/-- The two ways from `U_S` to the total space agree. -/
private theorem openComplementSubstackToOpen_comp
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) :
    (openComplementSubstackToOpen D S).left.vcomp (D.zero.openComplement D.total).2.left =
      ((D.zero.inverseImage ((S.inverseImage D.projection.left).inclusionOver
        D.total).left).openComplement
          ((S.inverseImage D.projection.left).toStackOver D.total)).2.left.vcomp
        ((S.inverseImage D.projection.left).inclusionOver D.total).left := by
  show (IntegralSubstack.fullSubstackLift _ _ _ _).vcomp
    (D.zero.openComplementObjects D.total.X).ι = _
  rw [IntegralSubstack.fullSubstackLift_comp_ι]

/-- The two ways from `U_S` to `Z` through `S` and through `S_D` agree. -/
private theorem openComplementSubstackToClosed_comp
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) :
    (openComplementSubstackToClosed D S).left.vcomp (S.inclusionOver Z).left =
      ((D.zero.inverseImage ((S.inverseImage D.projection.left).inclusionOver
        D.total).left).openComplement
          ((S.inverseImage D.projection.left).toStackOver D.total)).2.left.vcomp
        (((S.inverseImage D.projection.left).inclusionOver D.total).left.vcomp
          D.projection.left) := by
  letI : S.objects.IsClosedUnderMapObj := S.isClosedUnderMapObj
  show (IntegralSubstack.fullSubstackLift S.objects S.isStack _ _).vcomp S.objects.ι = _
  rw [IntegralSubstack.fullSubstackLift_comp_ι]

/-- The map from `U_S` to `U` is fully faithful over every scheme. -/
private theorem openComplementSubstackToOpen_app_fullyFaithful
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((openComplementSubstackToOpen D S).left.app T).toFunctor.Full ∧
      ((openComplementSubstackToOpen D S).left.app T).toFunctor.Faithful := by
  let P := ((openComplementSubstackToOpen D S).left.app T).toFunctor
  let Q := ((D.zero.openComplement D.total).2.left.app T).toFunctor
  obtain ⟨hQ₁, hQ₂⟩ : Q.Full ∧ Q.Faithful := openComplement_app_fullyFaithful D.total D.zero T
  have h : (P ⋙ Q).Full ∧ (P ⋙ Q).Faithful := by
    have h0 := congrArg (fun m : StackInGroupoids.Hom _ _ => (m.app T).toFunctor)
      (openComplementSubstackToOpen_comp D S)
    have h1 : P ⋙ Q = _ := h0
    rw [h1]
    obtain ⟨a₁, a₂⟩ := openComplement_app_fullyFaithful
      ((S.inverseImage D.projection.left).toStackOver D.total)
      (D.zero.inverseImage ((S.inverseImage D.projection.left).inclusionOver D.total).left) T
    obtain ⟨b₁, b₂⟩ := inclusionOver_app_fullyFaithful D.total (S.inverseImage D.projection.left) T
    exact ⟨@Functor.Full.comp _ _ _ _ _ _ _ _ a₁ b₁, @Functor.Faithful.comp _ _ _ _ _ _ _ _ a₂ b₂⟩
  have h₁ := h.1
  have h₂ := h.2
  exact ⟨Functor.Full.of_comp_faithful P Q, Functor.Faithful.of_comp P Q⟩

/-- Canonical fibrewise equivalence `e₂ : U_S ≃ S_D ×_{D.total} U` over `S_D` and `U`. -/
theorem openComplementSubstack_equiv_pullback_total
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) :
    let S_D := S.inverseImage D.projection.left
    let Z_S := D.zero.inverseImage (S_D.inclusionOver D.total).left
    let U := (D.zero.openComplement D.total).1
    let j := (D.zero.openComplement D.total).2
    let U_S := (Z_S.openComplement (S_D.toStackOver D.total)).1
    let j_S := (Z_S.openComplement (S_D.toStackOver D.total)).2
    let P₂ := StackOver.twoFibreProduct (S_D.inclusionOver D.total) j
    ∃ e₂ : StackOver.Hom U_S P₂,
      e₂.left.IsFiberwiseEquiv ∧
      (show StackOver.Hom U_S U from
          (show StackOver.toOver U_S ⟶ StackOver.toOver P₂ from e₂) ≫
            (show StackOver.toOver P₂ ⟶ StackOver.toOver U from
              StackOver.twoFibreProductSnd (S_D.inclusionOver D.total) j)) =
        openComplementSubstackToOpen D S ∧
      (show StackOver.Hom U_S (S_D.toStackOver D.total) from
          (show StackOver.toOver U_S ⟶ StackOver.toOver P₂ from e₂) ≫
            (show StackOver.toOver P₂ ⟶ StackOver.toOver (S_D.toStackOver D.total) from
              StackOver.twoFibreProductFst (S_D.inclusionOver D.total) j)) = j_S := by
  intro S_D Z_S U j U_S j_S P₂
  let iUS := openComplementSubstackToOpen D S
  let e : (j_S.left ≫ (S_D.inclusionOver D.total).left :
      U_S.X.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor) ≅ iUS.left ≫ j.left :=
    eqToIso (openComplementSubstackToOpen_comp D S).symm
  let L : StackInGroupoids.Hom U_S.X P₂.X := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (S_D.inclusionOver D.total).left j.left j_S.left iUS.left e
  have hBase : L.vcomp P₂.toBase = U_S.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  refine ⟨Over.homMk L hBase, ?_, ?_, ?_⟩
  · refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).2 fun T => ?_
    obtain ⟨a₁, a₂⟩ := openComplement_app_fullyFaithful (S_D.toStackOver D.total) Z_S ⟨op T⟩
    obtain ⟨b₁, b₂⟩ := openComplement_app_fullyFaithful D.total D.zero ⟨op T⟩
    exact isEquivalence_lift_app_of_fst _ _ _ _ e ⟨op T⟩ a₁ a₂ b₁ b₂ fun x y ⟨i⟩ =>
      ⟨⟨x, not_mem_zero_of_iso D S ⟨op T⟩ x y i⟩, ⟨Iso.refl _⟩⟩
  · exact Over.OverMorphism.ext (lift_comp_snd_eq (S_D.inclusionOver D.total).left j.left
      j_S.left iUS.left e)
  · exact Over.OverMorphism.ext (lift_comp_fst_eq (S_D.inclusionOver D.total).left j.left
      j_S.left iUS.left e)

/-- Canonical fibrewise equivalence `e₁ : U_S ≃ S ×_Z U` over `U`. -/
theorem openComplementSubstack_equiv_pullback_open
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (S : ClosedSubstack Z.X) :
    let S_D := S.inverseImage D.projection.left
    let Z_S := D.zero.inverseImage (S_D.inclusionOver D.total).left
    let U := (D.zero.openComplement D.total).1
    let U_S := (Z_S.openComplement (S_D.toStackOver D.total)).1
    let P₁ := StackOver.twoFibreProduct (S.inclusionOver Z) D.openProjection
    ∃ e₁ : StackOver.Hom U_S P₁,
      e₁.left.IsFiberwiseEquiv ∧
      (show StackOver.Hom U_S U from
          (show StackOver.toOver U_S ⟶ StackOver.toOver P₁ from e₁) ≫
            (show StackOver.toOver P₁ ⟶ StackOver.toOver U from
              StackOver.twoFibreProductSnd (S.inclusionOver Z) D.openProjection)) =
        openComplementSubstackToOpen D S := by
  intro S_D Z_S U U_S P₁
  let j := (D.zero.openComplement D.total).2
  let j_S := (Z_S.openComplement (S_D.toStackOver D.total)).2
  let iUS := openComplementSubstackToOpen D S
  let pS := openComplementSubstackToClosed D S
  let q : D.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := D.projection.left
  let c : (S_D.toStackOver D.total).X.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor :=
    (S_D.inclusionOver D.total).left
  let ii : U_S.X.toSchPseudofunctor ⟶ U.X.toSchPseudofunctor := iUS.left
  let jj : U.X.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := j.left
  let g : U.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := D.openProjection.left
  let js : U_S.X.toSchPseudofunctor ⟶ (S_D.toStackOver D.total).X.toSchPseudofunctor := j_S.left
  have hq : jj ≫ q = g := D.openProjection_left.symm
  have hc : js ≫ c = ii ≫ jj := (openComplementSubstackToOpen_comp D S).symm
  let e : (pS.left ≫ (S.inclusionOver Z).left :
      U_S.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ iUS.left ≫ D.openProjection.left :=
    eqToIso (openComplementSubstackToClosed_comp D S) ≪≫ (α_ js c q).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hc) q ≪≫ α_ ii jj q ≪≫
        Bicategory.whiskerLeftIso ii (eqToIso hq)
  let L : StackInGroupoids.Hom U_S.X P₁.X := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (S.inclusionOver Z).left D.openProjection.left pS.left iUS.left e
  have hBase : L.vcomp P₁.toBase = U_S.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    show Z.str ((D.projection.left.app (.mk (op T))).toFunctor.obj x.1.1) = D.total.str x.1.1
    exact D.projection.str_app T x.1.1
  refine ⟨Over.homMk L hBase, ?_, ?_⟩
  · refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).2 fun T => ?_
    obtain ⟨a₁, a₂⟩ := openComplementSubstackToOpen_app_fullyFaithful D S ⟨op T⟩
    obtain ⟨b₁, b₂⟩ := inclusionOver_app_fullyFaithful Z S ⟨op T⟩
    refine isEquivalence_lift_app_of_snd _ _ _ _ e ⟨op T⟩ a₁ a₂ b₁ b₂ fun x y ⟨i⟩ => ?_
    have : (S.objects.prop ⟨op T⟩).IsClosedUnderIsomorphisms :=
      S.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have hproj := congrArg (fun m : StackInGroupoids.Hom U.X Z.X => (m.app ⟨op T⟩).toFunctor.obj y)
      D.openProjection_left
    have hy : S_D.objects.prop ⟨op T⟩ y.1 :=
      (ClosedSubstack.mem_inverseImage_iff (W := S) (f := D.projection.left) ⟨op T⟩ y.1).mpr
        ((S.objects.prop _).prop_of_iso (i ≪≫ eqToIso hproj) x.2)
    exact ⟨⟨⟨y.1, hy⟩, not_mem_zero_of_iso D S ⟨op T⟩ ⟨y.1, hy⟩ y (Iso.refl _)⟩, ⟨Iso.refl _⟩⟩
  · exact Over.OverMorphism.ext (lift_comp_snd_eq (S.inclusionOver Z).left D.openProjection.left
      pS.left iUS.left e)

/-- Unconditional off-diagonal specialization vanishing: for any deformation `D` of
`w : W ↪ Z` and any closed substack `S ⊂ Z` disjoint from `W`, the specialization of
every rational Chow class pushed forward from `S` vanishes. -/
theorem stackDeformationSpecialization_comp_closedPushforward_eq_zero_unconditional
    {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z)
    (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (S : ClosedSubstack Z.X)
    (hDisj : ∀ (pt : GeometricPoint W.X),
      ¬ S.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        (((pt.point.vcomp w.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩))
    (a : ℤ)
    (hS : IsSeparatedDMFiniteType (S.toStackOver Z))
    (hiS : IsProperMorphismDMStacks hS hZ (S.inclusionOver Z))
    (y : rationalChowGroup (S.toStackOver Z).X a) :
    (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose
      (chowProperPushforward K a hS hZ (S.inclusionOver Z) hiS y) = 0 := by
  let S_D := S.inverseImage D.projection.left
  obtain ⟨_, hU, _, hj, hjdim, _, _⟩ := chowLocalizationSequence D.total D.zero hD
  obtain ⟨hSD, _, _, _, _, _, _⟩ := chowLocalizationSequence D.total S_D hD
  obtain ⟨hp1Flat, hp1Dim⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hZ hU hS
      D.openProjection (S.inclusionOver Z) hp 1 hpdim
  obtain ⟨hp2Flat, hp2Dim⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hD hU hSD
      (D.zero.openComplement D.total).2 (S_D.inclusionOver D.total) hj 0 hjdim
  obtain ⟨e₁, he₁, hSnd₁⟩ := openComplementSubstack_equiv_pullback_open D S
  obtain ⟨e₂, he₂, hSnd₂, hFst₂⟩ := openComplementSubstack_equiv_pullback_total D S
  exact stackDeformationSpecialization_comp_closedPushforward_eq_zero_of_disjoint
    D hZ hD ht hp hpdim S hDisj a hS hiS y
    ⟨hp1Flat, hp1Dim, hp2Flat, hp2Dim, e₁, e₂, he₁, he₂, hSnd₁.trans hSnd₂.symm, hFst₂⟩

end HodgeAtoms.Stack
