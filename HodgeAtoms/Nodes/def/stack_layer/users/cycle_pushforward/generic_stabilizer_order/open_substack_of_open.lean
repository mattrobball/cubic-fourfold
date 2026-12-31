module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


/-- A full substack of a separated stack over `B` (whose defining object property is closed under
isomorphisms and pullbacks and forms an fppf stack) has representable diagonal, and is separated
over `B` whenever it is an algebraic stack. -/
theorem fullSubstack_diag_and_separated {B : Scheme.{u}} {Z : StackOver B}
    (P : Z.X.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderMapObj] (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    (hZ_sep : dmFiniteTypeProperStacks.IsSeparatedStack Z) :
    let Z'_X : StackInGroupoids.{u} :=
      ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩
    let Z' : StackOver B :=
      ⟨Z'_X, Pseudofunctor.StrongTrans.vcomp P.ι Z.toBase⟩
    (∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) Z'.X),
      IsRepresentableWith (fun _ _ _ => True) a) ∧
    (IsAlgebraicStack Z'.X → dmFiniteTypeProperStacks.IsSeparatedStack Z') := by
  let Z'_X : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩
  let Z' : StackOver B :=
    ⟨Z'_X, Pseudofunctor.StrongTrans.vcomp P.ι Z.toBase⟩
  let ι : Z'_X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := P.ι
  have hdisc_sub : ∀ {Q : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro Q b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G) (g : H.StrongTrans G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  let mapPullback {U₀ T₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (t : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
      map := fun k => ⟨k.fst, k.snd,
        (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
          ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩ }
  let invPullback {U₀ T₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (t : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun c => ⟨c.fst, c.snd, (hff b).preimageIso c.iso⟩
      map := fun k => ⟨k.fst, k.snd, (hff b).map_injective (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        simpa [CategoryTheory.Functor.FullyFaithful.preimageIso] using k.w)⟩ }
  let pbEquiv {U₀ T₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (t : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((a ≫ ι).app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
    { functor := mapPullback a t b
      inverse := invPullback a t b
      unitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (a.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
            ((hff b).preimageIso ((ι.app ⟨b⟩).toFunctor.mapIso c.iso)).hom =
          c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact (hff b).preimage_map c.iso.hom)) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
      counitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change ((a ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
          ((ι.app ⟨b⟩).toFunctor.mapIso ((hff b).preimageIso c.iso)).hom ≫
            ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
        exact ((hff b).map_preimage c.iso.hom).symm.trans (Category.comp_id _).symm)) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _) }
  have hcomp_nat_hom : ∀ {U₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x) := by
    intro U₀ a b b' u x
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app a ι u.toLoc x).trans
      (Category.comp_id _)
  have hcomp_nat_inv : ∀ {U₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).inv.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro U₀ a b b' u x
    have h2' : (a.naturality u.toLoc).hom.toNatTrans.app x ≫
        (a.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (a.naturality u.toLoc).hom_inv_id
    let e := (Cat.Hom.toNatIso ((a ≫ ι).naturality u.toLoc)).app x
    have hcomp : e.hom ≫ (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨b'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (ι.app ⟨b'⟩).toFunctor _))
    exact (Category.comp_id e.inv).symm.trans
      ((congrArg (e.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e.inv e.hom _).symm.trans
          ((congrArg (· ≫ _) e.inv_hom_id).trans (Category.id_comp _))))
  have hMapNat {U₀ T₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (t : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u ⋙ mapPullback a t b' ≅
        mapPullback a t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ ι) (t ≫ ι) u := by
    refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
    · change ((a ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ ι) (t ≫ ι) u).obj ((mapPullback a t b).obj c)).iso.hom =
        (ι.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj c).iso.hom) ≫
          ((t ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id _).symm
      rw [h2fp (a ≫ ι) (t ≫ ι) u ((mapPullback a t b).obj c), h2fp a t u c,
        hcomp_nat_hom, hcomp_nat_inv]
      exact ((CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).trans
        (congrArg _ (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _))).symm
    · intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
  have hInvNat {U₀ T₀ : Scheme.{u}}
      (a : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      (t : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ ι) (t ≫ ι) u ⋙ invPullback a t b' ≅
        invPullback a t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u :=
    (CategoryTheory.Functor.leftUnitor _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (pbEquiv a t b).counitIso.symm _ ≪≫
      CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft (invPullback a t b)
        ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (hMapNat a t u).symm (invPullback a t b') ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u) (pbEquiv a t b').unitIso.symm ≪≫
          CategoryTheory.Functor.rightUnitor _)
  refine ⟨?_, ?_⟩
  · intro U₀ a
    obtain ⟨hgrpU, _, hrep⟩ := hZ_sep.1.diagonal U₀ (a ≫ ι)
    refine ⟨hgrpU, Z'_X.isGroupoid, fun T₀ t => ?_⟩
    obtain ⟨R, _⟩ := hrep T₀ (t ≫ ι)
    refine ⟨{
      space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ invPullback a t b
      isEquivalence := fun b =>
        haveI := R.isEquivalence b
        ((R.equiv b).asEquivalence.trans (pbEquiv a t b).symm).isEquivalence_functor
      naturality := fun u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (invPullback a t _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hInvNat a t u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }, trivial⟩
  · intro hAlg
    refine ⟨hAlg, fun T₀ a b hstr R => ?_⟩
    let a0 : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor := a
    let b0 : (schemeStack T₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor := b
    let R' : SpaceRep (a0 ≫ ι) (b0 ≫ ι) :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun c => R.equiv c ⋙ mapPullback a0 b0 c
        isEquivalence := fun c =>
          haveI := R.isEquivalence c
          ((R.equiv c).asEquivalence.trans (pbEquiv a0 b0 c)).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (mapPullback a0 b0 _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hMapNat a0 b0 u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hstr' : Z.str (((a0 ≫ ι).app (.mk (op T₀))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)) =
        Z.str (((b0 ≫ ι).app (.mk (op T₀))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)) := hstr
    exact hZ_sep.2 T₀ (a0 ≫ ι) (b0 ≫ ι) hstr' R'

/-- Given a full substack `Z'` of a stack `Z` over `B` and a morphism `a : h_V ⟶ Z` whose 2-fibre
product with the inclusion `Z' ⟶ Z` is represented by a scheme morphism `j : V' ⟶ V`, there is a
lifted morphism `a' : h_{V'} ⟶ Z'` whose structure morphism to `B` is `j` composed with that of `a`
and which inherits `IsRepresentableWith Q` for every base morphism property `Q`. -/
theorem fullSubstack_pullback_atlas {B : Scheme.{u}} {Z : StackOver B}
    (P : Z.X.toSchPseudofunctor.ObjectProperty) [hPiso : P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderMapObj] (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    {V V' : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack V) Z.X)
    (j : V' ⟶ V) (R : SpaceRep P.ι a) (e₀ : R.space ≅ yoneda.obj V')
    (he₀ : e₀.inv ≫ R.toBase = yoneda.map j) :
    let Z' : StackOver B :=
      ⟨⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩,
        Pseudofunctor.StrongTrans.vcomp P.ι Z.toBase⟩
    ∃ a' : StackInGroupoids.Hom (schemeStack V') Z'.X,
      Z'.str ((a'.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ V')) from ⟨⟨𝟙 V'⟩⟩)) =
        j ≫ Z.str ((a.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) ∧
      ∀ (Q : BaseHomProperty.{u}), IsRepresentableWith Q a → IsRepresentableWith Q a' := by
  let Z'_X : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩
  let Z' : StackOver B :=
    ⟨Z'_X, Pseudofunctor.StrongTrans.vcomp P.ι Z.toBase⟩
  let ι : Z'_X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := P.ι
  let e : yoneda.obj V' ≅ R.space := e₀.symm
  have he : e.hom ≫ R.toBase = yoneda.map j := he₀
  have hdisc_sub : ∀ {Q : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro Q b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  have hcomp_nat_hom : ∀ {U₀ : Scheme.{u}}
      (f : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((f ≫ ι).naturality u.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x) := by
    intro U₀ f b b' u x
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app f ι u.toLoc x).trans
      (Category.comp_id _)
  have hcomp_nat_inv : ∀ {U₀ : Scheme.{u}}
      (f : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((f ≫ ι).naturality u.toLoc).inv.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro U₀ f b b' u x
    have h2' : (f.naturality u.toLoc).hom.toNatTrans.app x ≫
        (f.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (f.naturality u.toLoc).hom_inv_id
    let e1 := (Cat.Hom.toNatIso ((f ≫ ι).naturality u.toLoc)).app x
    have hcomp : e1.hom ≫ (ι.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((f ≫ ι).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨b'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (ι.app ⟨b'⟩).toFunctor _))
    exact (Category.comp_id e1.inv).symm.trans
      ((congrArg (e1.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e1.inv e1.hom _).symm.trans
          ((congrArg (· ≫ _) e1.inv_hom_id).trans (Category.id_comp _))))
  let jMap : (schemeStack V').toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
  let jA : StackInGroupoids.Hom (schemeStack V') Z.X := jMap ≫ a
  have hpt_eq : ∀ {W₀ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack W₀).toSchPseudofunctor.obj ⟨b⟩},
      pt (yoneda.obj W₀) x = pt (yoneda.obj W₀) y → x = y := by
    intro W₀ b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W₀)))) h
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack V').toSchPseudofunctor.obj T),
      P.prop T ((jA.app T).toFunctor.obj w) := by
    rintro ⟨b⟩ ⟨⟨f⟩⟩
    have : (P.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
      hPiso.isClosedUnderIsomorphisms ⟨b⟩
    let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨e.hom.app b f⟩⟩)
    have hcsnd : c.snd = (jMap.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ V')) from ⟨⟨f⟩⟩) := by
      apply hpt_eq
      change R.toBase.app b (e.hom.app b f) = f ≫ j
      have hhe := congrArg (fun η => η.app b f) he
      simpa using hhe
    have hiso : (ι.app ⟨b⟩).toFunctor.obj c.fst ≅
        (jA.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ V')) from ⟨⟨f⟩⟩) :=
      c.iso ≪≫ (a.app ⟨b⟩).toFunctor.mapIso (eqToIso hcsnd)
    exact (P.prop ⟨b⟩).prop_of_iso hiso c.fst.property
  let a' : (schemeStack V').toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor :=
    fullSubstackLift P hStack jA hmem
  have hrep_transport : ∀ (Q : BaseHomProperty.{u}),
      IsRepresentableWith Q a → IsRepresentableWith Q a' := by
    intro Q hQ
    refine ⟨(schemeStack V').isGroupoid, Z'_X.isGroupoid, fun T t => ?_⟩
    obtain ⟨RA, hRA⟩ := hQ.2.2 T (t ≫ ι)
    let forward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          ⟨(jMap.app ⟨b⟩).toFunctor.obj c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
        map := fun k =>
          ⟨(jMap.app ⟨b⟩).toFunctor.map k.fst, k.snd,
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
              ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
                (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _ }
    have hReq : ∀ b, (R.equiv b).IsEquivalence := R.isEquivalence
    let E (b : Scheme.{u}ᵒᵖ) := (R.equiv b).asEquivalence
    let qObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        CategoricalPullback (ι.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
      ⟨(t.app ⟨b⟩).toFunctor.obj d.snd, d.fst, d.iso.symm⟩
    let rObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
      (E b).inverse.obj (qObj b d)
    let uW (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        (schemeStack V').toSchPseudofunctor.obj ⟨b⟩ :=
      ⟨⟨e.inv.app b (pt R.space (rObj b d))⟩⟩
    have hj_eq : ∀ (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor),
        (jMap.app ⟨b⟩).toFunctor.obj (uW b d) = d.fst := by
      intro b d
      apply hpt_eq
      change (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d))) = pt (yoneda.obj V) d.fst
      have hhe := congrArg (fun η => η.app b (e.inv.app b (pt R.space (rObj b d)))) he.symm
      have hinv : e.hom.app b (e.inv.app b (pt R.space (rObj b d))) = pt R.space (rObj b d) :=
        congrArg (fun η => η.app b (pt R.space (rObj b d))) e.inv_hom_id
      have hcounit : pt (yoneda.obj V) ((R.equiv b).obj (rObj b d)).snd = pt (yoneda.obj V) d.fst :=
        hom_eq (yoneda.obj V) ((E b).counitIso.app (qObj b d)).hom.snd
      have hmk : (⟨⟨pt R.space (rObj b d)⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = rObj b d := by
        rcases rObj b d with ⟨⟨x⟩⟩
        rfl
      calc (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d)))
          = R.toBase.app b (e.hom.app b (e.inv.app b (pt R.space (rObj b d)))) := hhe
        _ = R.toBase.app b (pt R.space (rObj b d)) := congrArg (R.toBase.app b) hinv
        _ = pt (yoneda.obj V) ((R.equiv b).obj (rObj b d)).snd :=
            congrArg (fun z => pt (yoneda.obj V) ((R.equiv b).obj z).snd) hmk
        _ = pt (yoneda.obj V) d.fst := hcounit
    let backward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun d =>
          ⟨uW b d, d.snd, (hff b).preimageIso
            ((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso)⟩
        map := fun {d₁ d₂} k =>
          have hkw : (a.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom =
              d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
          have hq : qObj b d₁ ⟶ qObj b d₂ :=
            { fst := (t.app ⟨b⟩).toFunctor.map k.snd
              snd := k.fst
              w := by
                show (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv =
                  d₁.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map k.fst
                have h1 : d₁.iso.inv ≫ (d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ d₂.iso.inv =
                    (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d₂.iso.inv)
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ _) d₁.iso.inv_hom_id).trans (Category.id_comp _))))
                have h2 : d₁.iso.inv ≫ ((a.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom) ≫ d₂.iso.inv =
                    d₁.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map k.fst :=
                  congrArg (d₁.iso.inv ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (_ ≫ ·) d₂.iso.hom_inv_id).trans (Category.comp_id _)))
                exact h1.symm.trans
                  ((congrArg (fun x => d₁.iso.inv ≫ x ≫ d₂.iso.inv) hkw.symm).trans h2) }
          have hr : pt R.space (rObj b d₁) = pt R.space (rObj b d₂) :=
            hom_eq R.space ((E b).inverse.map hq)
          have hu : uW b d₁ = uW b d₂ := by
            change (⟨⟨e.inv.app b (pt R.space (rObj b d₁))⟩⟩ :
              ULift.{u + 1} (Discrete (b.unop ⟶ V'))) = ⟨⟨e.inv.app b (pt R.space (rObj b d₂))⟩⟩
            rw [hr]
          { fst := eqToHom hu
            snd := k.snd
            w := (hff b).map_injective (by
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              dsimp only [CategoryTheory.Functor.FullyFaithful.preimageIso]
              rw [(hff b).map_preimage, (hff b).map_preimage]
              change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hu)) ≫
                  ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₂)) ≫ d₂.iso.hom) =
                ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₁)) ≫ d₁.iso.hom) ≫
                  (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ d₂.iso.hom)
                  ((CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _).symm.trans
                    ((congrArg (a.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)).trans
                      (CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _)))).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) hkw).trans (Category.assoc _ _ _).symm)))) }
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _ }
    let pbEquivW (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
      { functor := forward b
        inverse := backward b
        unitIso := NatIso.ofComponents (fun c => by
          have hcfst : c.fst = uW b ((forward b).obj c) := by
            rcases c with ⟨⟨⟨f⟩⟩, s, iso⟩
            let d := (forward b).obj ⟨⟨⟨f⟩⟩, s, iso⟩
            let z := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
              ⟨⟨e.hom.app b f⟩⟩)
            have hzsnd : z.snd = d.fst := by
              apply hpt_eq
              change R.toBase.app b (e.hom.app b f) = f ≫ j
              have hhe := congrArg (fun η => η.app b f) he
              simpa using hhe
            let m : z ⟶ qObj b d :=
              { fst := (hff b).preimage
                  (z.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map (eqToHom hzsnd) ≫
                    (ι.app ⟨b⟩).toFunctor.map iso.hom)
                snd := eqToHom hzsnd
                w := by
                  show (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage _) ≫
                      ((ι.app ⟨b⟩).toFunctor.mapIso iso).inv =
                    z.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map (eqToHom hzsnd)
                  exact (congrArg (· ≫ _) ((hff b).map_preimage _)).trans
                    ((Category.assoc _ _ _).trans
                      (congrArg (z.iso.hom ≫ ·)
                        ((Category.assoc _ _ _).trans
                          ((congrArg (_ ≫ ·) ((ι.app ⟨b⟩).toFunctor.mapIso iso).hom_inv_id).trans
                            (Category.comp_id _))))) }
            let m' : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
                ⟨⟨e.hom.app b f⟩⟩) ⟶ (R.equiv b).obj (rObj b d) :=
              m ≫ ((E b).counitIso.app (qObj b d)).inv
            have hreq : e.hom.app b f = pt R.space (rObj b d) :=
              hom_eq R.space ((R.equiv b).preimage m')
            have hfeq : f = e.inv.app b (pt R.space (rObj b d)) := by
              rw [← hreq]
              exact (congrArg (fun η => η.app b f) e.hom_inv_id).symm
            exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V')))) hfeq
          refine CategoricalPullback.mkIso (eqToIso hcfst) (Iso.refl _) ?_
          apply (hff b).map_injective
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (a'.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
                (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
                (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
                  ((forward b).obj c).iso).hom)) =
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom ≫
              (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
          have hmp := (hff b).map_preimage
            (X := (a'.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
            (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
            (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
              ((forward b).obj c).iso).hom)
          rw [hmp, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
          change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b ((forward b).obj c))) ≫
                (ι.app ⟨b⟩).toFunctor.map c.iso.hom) =
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _)
              ((CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _).symm.trans
                ((congrArg (a.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)).trans
                  (CategoryTheory.Functor.map_id (a.app ⟨b⟩).toFunctor _)))).trans
              (Category.id_comp _))) (by
          intro c₁ c₂ k
          apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
        counitIso := NatIso.ofComponents (fun d =>
          CategoricalPullback.mkIso (eqToIso (hj_eq b d)) (Iso.refl _) (by
            change (a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d)) ≫ d.iso.hom =
              (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (a'.app ⟨b⟩).toFunctor.obj (uW b d))
                (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
                (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)) ≫
                ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 d.snd)
            have hmp := (hff b).map_preimage
              (X := (a'.app ⟨b⟩).toFunctor.obj (uW b d))
              (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
              (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)
            rw [hmp, CategoryTheory.Functor.map_id]
            exact (Category.comp_id _).symm)) (by
          intro d₁ d₂ k
          apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _) }
    have hForwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u ⋙ forward b' ≅
          forward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ ι) u := by
      intro b b' u
      refine NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso ((Cat.Hom.toNatIso (jMap.naturality u.toLoc)).app c.fst)
          (Iso.refl _) ?_) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
      change (a.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ ι) u).obj ((forward b).obj c)).iso.hom =
        (ι.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u).obj c).iso.hom) ≫
          ((t ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Category.comp_id _).symm
      have hlift : (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (jA.naturality u.toLoc).hom.toNatTrans.app c.fst :=
        (P.prop ⟨b'⟩).fullyFaithfulι.map_preimage
          (X := (((schemeStack V').toSchPseudofunctor.map u.toLoc ≫ a'.app ⟨b'⟩).toFunctor.obj c.fst))
          (Y := ((a'.app ⟨b⟩ ≫ Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst))
          ((jA.naturality u.toLoc).hom.toNatTrans.app c.fst)
      have h2 : (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (a.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app ((jMap.app ⟨b⟩).toFunctor.obj c.fst) :=
        hlift.trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app jMap a u.toLoc c.fst)
      have h3 : (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          ((t ≫ ι).naturality u.toLoc).inv.toNatTrans.app c.snd :=
        (hcomp_nat_inv t u c.snd).symm
      rw [h2fp a (t ≫ ι) u ((forward b).obj c), h2fp a' t u c]
      have hrhs : (ι.app ⟨b'⟩).toFunctor.map
          ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (ι.app ⟨b'⟩).toFunctor.map
              ((Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
            (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) :=
        (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _))
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h2.symm).trans
          (congrArg (fun x =>
            (ι.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (ι.app ⟨b'⟩).toFunctor.map
                ((Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫ x)
            h3.symm))).trans hrhs.symm
    have hBackwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ ι) u ⋙ backward b' ≅
          backward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u := fun u =>
      (CategoryTheory.Functor.leftUnitor _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (pbEquivW _).counitIso.symm _ ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (backward _)
          ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (hForwardNat u).symm (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u)
              (pbEquivW _).unitIso.symm ≪≫
            CategoryTheory.Functor.rightUnitor _)
    let SW : SpaceRep a' t :=
      { space := RA.space
        isAlgebraicSpace := RA.isAlgebraicSpace
        equiv := fun b => RA.equiv b ⋙ backward b
        isEquivalence := fun b =>
          have := RA.isEquivalence b
          ((RA.equiv b).asEquivalence.trans (pbEquivW b).symm).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (RA.naturality u) (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (RA.equiv _) (hBackwardNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hbase : SW.toBase = RA.toBase := by
      ext b x
      rfl
    exact ⟨SW, hbase.symm ▸ hRA⟩
  have hstrW : Z'.str ((a'.app (.mk (op V'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V' ⟶ V')) from ⟨⟨𝟙 V'⟩⟩)) =
      j ≫ Z.str ((a.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) := by
    let idV' : (schemeStack V').toSchPseudofunctor.obj ⟨op V'⟩ := ⟨⟨𝟙 V'⟩⟩
    let idV : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨𝟙 V⟩⟩
    have hLHS : Z'.str ((a'.app ⟨op V'⟩).toFunctor.obj idV') =
        Z.str ((a.app ⟨op V'⟩).toFunctor.obj
          (((schemeStack V).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj idV)) := by
      have heq_obj : (jMap.app ⟨op V'⟩).toFunctor.obj idV' =
          ((schemeStack V).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj idV := by
        apply hpt_eq
        change 𝟙 V' ≫ j = j ≫ 𝟙 V
        rw [Category.id_comp, Category.comp_id]
      change Z.str ((a.app ⟨op V'⟩).toFunctor.obj ((jMap.app ⟨op V'⟩).toFunctor.obj idV')) = _
      rw [heq_obj]
    rw [hLHS]
    let m₁ := (Z.toBase.app ⟨op V'⟩).toFunctor.map
      ((a.naturality j.op.toLoc).hom.toNatTrans.app idV)
    let m₂ := (Z.toBase.naturality j.op.toLoc).hom.toNatTrans.app
      ((a.app ⟨op V⟩).toFunctor.obj idV)
    exact (hom_eq (yoneda.obj B) (m₁ ≫ m₂)).trans (pt_map (yoneda.obj B) j _)
  exact ⟨a', hstrW, hrep_transport⟩

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `X` be a Deligne–Mumford stack, separated and of finite type over `B`, and `W` a closed
substack. An open subset `O` of `|W|` with retrocompact preimage in every scheme mapping to `W` is
the image of a representable open immersion `U ⟶ W` of Deligne–Mumford stacks separated and of
finite type over `B`, and the image in `W` of every field point of `U` has its point in `O`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open"]
theorem exists_openSubstack_of_isOpen {B : Scheme.{u}} (X : StackOver B)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hdm : IsDeligneMumford X.X) (W : ClosedSubstack X.X)
    (O : Set (dmFiniteTypeProperStacks.points W.toStack))
    (hO : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.toStack) O)
    (hretro : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.toStack),
      IsRetrocompact ((fun s : T => dmFiniteTypeProperStacks.pointOfScheme _ T t s) ⁻¹' O)) :
    ∃ (U : StackOver B) (i : StackOver.Hom U (W.toStackOver X))
      (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points W.toStack),
      dmStackOpenImmersion (W.toStackOver X) U i ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
          f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme W.toStack T
              (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
        Set.range f = O ∧
        ∀ (K : Type u) [Field K] (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
          (show dmFiniteTypeProperStacks.points W.toStack from
            Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
              (i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x⟩) ∈ O := by
  classical
  -- Step 1: basic `StackPoints.ofObj` lemmas
  have hofObj_iso : ∀ {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
      {x y : Z.toSchPseudofunctor.obj (.mk (op T))}, Nonempty (x ≅ y) →
      ∀ s : T, StackPoints.ofObj x s = StackPoints.ofObj y s := by
    intro Z T x y ⟨e⟩ s
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Z.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
      ((Z.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e)
  have hofObj_map : ∀ {Z : StackInGroupoids.{u}} {T' T : Scheme.{u}} (g : T' ⟶ T)
      (x : Z.toSchPseudofunctor.obj (.mk (op T))) (s' : T'),
      StackPoints.ofObj ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) s' =
        StackPoints.ofObj x (g s') := by
    intro Z T' T g x s'
    let L := Spec (T'.residueField s')
    let c₁ : L ⟶ T' := T'.fromSpecResidueField s'
    let c₂ : Spec (T.residueField (g s')) ⟶ T := T.fromSpecResidueField (g s')
    let j : L ⟶ Spec (T.residueField (g s')) := Spec.map (g.residueFieldMap s')
    have hcomm : c₁ ≫ g = j ≫ c₂ :=
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s').symm
    refine Quot.sound ⟨L, ⟨T'.residueField s', Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 L, j, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫
      ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp g.op.toLoc c₁.op.toLoc)).symm.app x) ≪≫
      eqToIso (congrArg (fun (u : L ⟶ T) =>
        (Z.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x) hcomm) ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp c₂.op.toLoc j.op.toLoc)).app x
  have hofObj_ofScheme : ∀ {Z : StackInGroupoids.{u}} {T S : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) Z) (h : S ⟶ T) (s : S),
      StackPoints.ofObj ((t.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) s =
        StackPoints.ofScheme t (h s) := by
    intro Z T S t h s
    have hpt : (show (schemeStack T).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨h⟩⟩) =
        ((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) := by
      apply pt_injective (P := yoneda.obj T)
      change h = h ≫ 𝟙 T
      exact (Category.comp_id h).symm
    have hiso : (t.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩) ≅
        (Z.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
      eqToIso (congrArg (t.app (.mk (op S))).toFunctor.obj hpt) ≪≫
        (Cat.Hom.toNatIso (t.naturality h.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    exact (hofObj_iso ⟨hiso⟩ s).trans (hofObj_map h _ s)
  have hofObj_field : ∀ {Z : StackInGroupoids.{u}} {S : Scheme.{u}} (hS : IsSpecOfField S)
      (x : Z.toSchPseudofunctor.obj (.mk (op S))) (s : S),
      StackPoints.ofObj x s = Quot.mk _ ⟨S, hS, x⟩ := by
    intro Z S hS x s
    let L := Spec (S.residueField s)
    refine Quot.sound ⟨L, ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 L, S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app _
  -- Step 2: define the open substack `U` of `W`
  let P_O : W.toStack.toSchPseudofunctor.ObjectProperty :=
    ⟨fun T x => ∀ s : T.as.unop, StackPoints.ofObj x s ∈ O⟩
  have hPO_iso : P_O.IsClosedUnderIsomorphisms := by
    refine ⟨fun T => ⟨fun {x y} e hx s => ?_⟩⟩
    rw [← hofObj_iso ⟨e⟩ s]
    exact hx s
  have hPO_map : P_O.IsClosedUnderMapObj := by
    refine ⟨fun {T T'} x hx g s' => ?_⟩
    change StackPoints.ofObj ((W.toStack.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.obj x) s' ∈ O
    rw [hofObj_map g.as.unop x s']
    exact hx (g.as.unop s')
  have hPO_local : HodgeAtoms.SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology P_O := by
    intro T x R hR hx s
    obtain ⟨T', g, hg, s', rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR s
    rw [← hofObj_map g x s']
    exact hx g hg s'
  have hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology :=
    (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S => W.toStack.isGroupoid S.unop) P_O).mpr hPO_local
  let U_X : StackInGroupoids.{u} :=
    ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid W.toStack P_O, hPO_stack⟩
  let U : StackOver B :=
    ⟨U_X, Pseudofunctor.StrongTrans.vcomp P_O.ι (W.toStackOver X).toBase⟩
  let i : StackOver.Hom U (W.toStackOver X) :=
    StackOver.Hom.mk' P_O.ι (fun _ _ => rfl)
  -- Helper: discrete fibres of `CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}` have subsingleton Hom types
  have hdisc_sub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro P b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G) (g : H.StrongTrans G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  -- Step 3: `i.left` is a representable open immersion
  have h_rep_open_witness : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.toStack),
      let Vset : Set T := (fun s : T => StackPoints.ofScheme t s) ⁻¹' O
      ∃ (hVopen : IsOpen Vset),
        let V : T.Opens := ⟨Vset, hVopen⟩
        ∃ R : SpaceRep P_O.ι t,
          ∃ e : R.space ≅ yoneda.obj (V : Scheme.{u}),
            e.inv ≫ R.toBase = yoneda.map V.ι := by
    intro T t
    dsimp only
    have hVopen : IsOpen ((fun s : T => StackPoints.ofScheme t s) ⁻¹' O) := by
      let O' : Set (StackPoints W.toStack) := O
      have h1 : @IsOpen _
          (⨆ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
            TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance) O' := hO
      rw [isOpen_iSup_iff] at h1
      have h2 := h1 T
      rw [isOpen_iSup_iff] at h2
      have h3 := h2 t
      rwa [isOpen_coinduced] at h3
    let V : T.Opens := ⟨(fun s : T => StackPoints.ofScheme t s) ⁻¹' O, hVopen⟩
    refine ⟨hVopen, ?_⟩
    let mkV : ∀ {b : Scheme.{u}ᵒᵖ}, (unop b ⟶ (V : Scheme.{u})) →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (V : Scheme.{u}))).obj ⟨b⟩ :=
      fun {b} g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (unop b ⟶ (V : Scheme.{u}))))
    let mkT : ∀ {b : Scheme.{u}ᵒᵖ}, (unop b ⟶ T) →
        (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      fun {b} g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (unop b ⟶ T)))
    have hmem : ∀ {b : Scheme.{u}ᵒᵖ} (g : unop b ⟶ (V : Scheme.{u})),
        P_O.prop ⟨b⟩ ((t.app ⟨b⟩).toFunctor.obj (mkT (g ≫ V.ι))) := by
      intro b g s
      cases b with | op b =>
      change StackPoints.ofObj ((t.app (.mk (op b))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b ⟶ T)) from ⟨⟨g ≫ V.ι⟩⟩)) s ∈ O
      rw [hofObj_ofScheme t (g ≫ V.ι) s]
      have hrange : (g ≫ V.ι) s ∈ Set.range V.ι := ⟨g s, rfl⟩
      rw [Scheme.Opens.range_ι] at hrange
      exact hrange
    let E (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (V : Scheme.{u}))).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (P_O.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun g =>
          let h := pt (yoneda.obj (V : Scheme.{u})) g ≫ V.ι
          ⟨⟨(t.app ⟨b⟩).toFunctor.obj (mkT h), hmem (pt (yoneda.obj (V : Scheme.{u})) g)⟩,
            mkT h, Iso.refl _⟩
        map := fun {g₁ g₂} m =>
          eqToHom (congrArg (fun g : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (V : Scheme.{u}))).obj ⟨b⟩ =>
            let h := pt (yoneda.obj (V : Scheme.{u})) g ≫ V.ι
            (⟨⟨(t.app ⟨b⟩).toFunctor.obj (mkT h), hmem (pt (yoneda.obj (V : Scheme.{u})) g)⟩,
              mkT h, Iso.refl _⟩ :
              Limits.CategoricalPullback (P_O.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))
            (pt_injective (P := yoneda.obj (V : Scheme.{u})) (hom_eq (yoneda.obj (V : Scheme.{u})) m)))
        map_id := fun _ => by simp
        map_comp := fun _ _ => by simp }
    have hE_equiv : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := by
      intro b
      have : (E b).Faithful := ⟨fun {g₁ g₂} m₁ m₂ _ => hdisc_sub m₁ m₂⟩
      have : (E b).Full := ⟨fun {g₁ g₂} φ => by
        have hcomp : pt (yoneda.obj (V : Scheme.{u})) g₁ ≫ V.ι =
            pt (yoneda.obj (V : Scheme.{u})) g₂ ≫ V.ι :=
          hom_eq (yoneda.obj T) φ.snd
        have heq_pt : pt (yoneda.obj (V : Scheme.{u})) g₁ =
            pt (yoneda.obj (V : Scheme.{u})) g₂ :=
          (cancel_mono V.ι).mp hcomp
        have heq : g₁ = g₂ := pt_injective (P := yoneda.obj (V : Scheme.{u})) heq_pt
        subst heq
        refine ⟨𝟙 g₁, ?_⟩
        apply Limits.CategoricalPullback.hom_ext
        · apply ObjectProperty.hom_ext
          have hw := φ.w
          have hsnd : φ.snd = 𝟙 _ := hdisc_sub _ _
          rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
          have hw' : φ.fst.hom = 𝟙 _ := by
            simp only [E, Iso.refl_hom] at hw
            erw [Category.comp_id] at hw
            exact hw
          refine Eq.trans ?_ hw'.symm
          simp [E]; rfl
        · exact hdisc_sub _ _⟩
      have : (E b).EssSurj := ⟨fun c => by
        cases b with | op b =>
        let h : b ⟶ T := pt (yoneda.obj T) c.snd
        have hth : P_O.prop ⟨op b⟩ ((t.app ⟨op b⟩).toFunctor.obj c.snd) :=
          haveI := hPO_iso.isClosedUnderIsomorphisms ⟨op b⟩
          (P_O.prop ⟨op b⟩).prop_of_iso c.iso c.fst.property
        have hrange : Set.range h ⊆ Set.range V.ι := by
          rintro _ ⟨s, rfl⟩
          rw [Scheme.Opens.range_ι]
          have hcs : c.snd = mkT (b := op b) h := pt_injective (P := yoneda.obj T) rfl
          have hs := hth s
          rw [hcs] at hs
          change StackPoints.ofObj ((t.app (.mk (op b))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b ⟶ T)) from ⟨⟨h⟩⟩)) s ∈ O at hs
          rw [hofObj_ofScheme t h s] at hs
          exact hs
        let g : b ⟶ (V : Scheme.{u}) := IsOpenImmersion.lift V.ι h hrange
        have hg : g ≫ V.ι = h := IsOpenImmersion.lift_fac V.ι h hrange
        have hcs : mkT (b := op b) (g ≫ V.ι) = c.snd :=
          pt_injective (P := yoneda.obj T) hg
        refine ⟨mkV (b := op b) g, ⟨Limits.CategoricalPullback.mkIso ?_ ?_ ?_⟩⟩
        · exact ObjectProperty.isoMk _
            (eqToIso (congrArg (t.app ⟨op b⟩).toFunctor.obj hcs) ≪≫ c.iso.symm)
        · exact eqToIso hcs
        · change (eqToHom (congrArg (t.app ⟨op b⟩).toFunctor.obj hcs) ≫ c.iso.inv) ≫
              c.iso.hom = 𝟙 _ ≫ (t.app ⟨op b⟩).toFunctor.map (eqToHom hcs)
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp, eqToHom_map]⟩
      exact { }
    have hnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (V : Scheme.{u}))).map u.toLoc).toFunctor ⋙ E b' ≅
          E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P_O.ι t u := by
      intro b b' u
      refine NatIso.ofComponents (fun g => ?_) (fun {g₁ g₂} m => by
        have hm : g₁ = g₂ :=
          pt_injective (P := yoneda.obj (V : Scheme.{u})) (hom_eq (yoneda.obj (V : Scheme.{u})) m)
        subst hm
        have hm' : m = 𝟙 g₁ := hdisc_sub _ _
        subst hm'
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id])
      let g0 : unop b ⟶ (V : Scheme.{u}) := pt (yoneda.obj (V : Scheme.{u})) g
      have hassoc : mkT (b := b') ((u.unop ≫ g0) ≫ V.ι) =
          ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (mkT (b := b) (g0 ≫ V.ι)) :=
        pt_injective (P := yoneda.obj T) (Category.assoc u.unop g0 V.ι)
      refine Limits.CategoricalPullback.mkIso ?_ ?_ ?_
      · exact ObjectProperty.isoMk _
          (eqToIso (congrArg (t.app ⟨b'⟩).toFunctor.obj hassoc) ≪≫
            (Cat.Hom.toNatIso (t.naturality u.toLoc)).app (mkT (b := b) (g0 ≫ V.ι)))
      · exact eqToIso hassoc
      · change (eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj hassoc) ≫
            (t.naturality u.toLoc).hom.toNatTrans.app (mkT (b := b) (g0 ≫ V.ι))) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P_O.ι t u).obj ((E b).obj g)).iso.hom =
          𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (eqToHom hassoc)
        have hiso_tfp : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P_O.ι t u).obj ((E b).obj g)).iso.hom =
            (t.naturality u.toLoc).inv.toNatTrans.app (mkT (b := b) (g0 ≫ V.ι)) := by
          rw [h2fp]
          change 𝟙 _ ≫ (W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app (mkT (b := b) (g0 ≫ V.ι)) = _
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
        rw [hiso_tfp]
        have hcancel : (t.naturality u.toLoc).hom.toNatTrans.app (mkT (b := b) (g0 ≫ V.ι)) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app (mkT (b := b) (g0 ≫ V.ι)) = 𝟙 _ :=
          ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app (mkT (b := b) (g0 ≫ V.ι))).hom_inv_id
        exact (Category.assoc _ _ _).trans ((congrArg _ hcancel).trans
          ((Category.comp_id _).trans (by rw [Category.id_comp, eqToHom_map])))
    let R : SpaceRep P_O.ι t :=
      { space := yoneda.obj (V : Scheme.{u})
        isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
        equiv := E
        isEquivalence := hE_equiv
        naturality := hnat }
    refine ⟨R, Iso.refl _, ?_⟩
    ext b g
    simp [R, SpaceRep.toBase, E, pt]; rfl
  have h_rep_open :
      representableOpenImmersion W.toStack.toSchPseudofunctor U.X.toSchPseudofunctor i.left := by
    refine ⟨fun S => U.X.isGroupoid S, fun S => W.toStack.isGroupoid S, fun T t => ?_⟩
    obtain ⟨hVopen, R, e, he⟩ := h_rep_open_witness T t
    let V : T.Opens := ⟨(fun s : T => StackPoints.ofScheme t s) ⁻¹' O, hVopen⟩
    refine ⟨R, V, e, ?_⟩
    have hpre : yoneda.preimage (e.inv ≫ R.toBase) = V.ι := by
      rw [he]
      exact yoneda.preimage_map V.ι
    exact hpre.symm ▸ (inferInstance : IsOpenImmersion V.ι)
  -- Step 4 & 5: `W` inherits DM, separated, finite type from `X`
  have hW_props : IsDeligneMumford W.toStack ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.toStackOver X) := by
    let PW : X.X.toSchPseudofunctor.ObjectProperty := W.objects
    have : PW.IsClosedUnderIsomorphisms := W.isClosedUnderIsomorphisms
    have : PW.IsClosedUnderMapObj := W.isClosedUnderMapObj
    let hStackW : PW.fullsubcategory.IsStack Scheme.fppfTopology :=
      W.isStack
    have hclosed : IsClosedImmersion (X := W.toStack) (Y := X.X) PW.ι :=
      W.isClosedImmersion
    obtain ⟨hW_diag, hW_sep_of_alg⟩ := fullSubstack_diag_and_separated (Z := X) PW hStackW hsep
    obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hdm.exists_etale_atlas
    obtain ⟨R₀, hR₀⟩ := hclosed.2.2 U₀ p₀
    obtain ⟨U_W, j₀, fst₀, hpb₀⟩ := hR₀.1 (𝟙 (yoneda.obj U₀))
    have hfst₀ : IsIso fst₀ := hpb₀.isIso_fst_of_isIso
    obtain ⟨pW, _, hrepW⟩ := fullSubstack_pullback_atlas (Z := X) PW hStackW p₀ j₀ R₀
      (asIso fst₀).symm (hpb₀.w.trans (Category.comp_id _))
    have hEtW : IsRepresentableWith (HoldsViaSome @Etale) pW := hrepW _ hEt₀
    have hSurjW : IsRepresentableWith (HoldsViaSome @Surjective) pW := hrepW _ hSurj₀
    have hAlgW : IsAlgebraicStack W.toStack :=
      ⟨hW_diag, ⟨{
        U := U_W
        map := pW
        isSmooth := ⟨hEtW.1, hEtW.2.1, fun T t => by
          obtain ⟨R, π, hπ⟩ := hEtW.2.2 T t
          exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
        isSurjective := hSurjW }⟩⟩
    have hdmW : IsDeligneMumford W.toStack := ⟨hAlgW, U_W, pW, hEtW, hSurjW⟩
    have hsepW : dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) :=
      hW_sep_of_alg hAlgW
    obtain ⟨_, A, hqcA, hlftA⟩ := hft
    obtain ⟨R₁, hR₁⟩ := hclosed.2.2 A.U A.map
    obtain ⟨U_A, j₁, fst₁, hpb₁⟩ := hR₁.1 (𝟙 (yoneda.obj A.U))
    have hj₁ : AlgebraicGeometry.IsClosedImmersion j₁ :=
      hR₁.2 (𝟙 (yoneda.obj A.U)) fst₁ j₁ hpb₁
    have hfst₁ : IsIso fst₁ := hpb₁.isIso_fst_of_isIso
    obtain ⟨pAW, hstrAW, hrepAW⟩ := fullSubstack_pullback_atlas (Z := X) PW hStackW A.map j₁ R₁
      (asIso fst₁).symm (hpb₁.w.trans (Category.comp_id _))
    let AW : SmoothAtlas W.toStack.toSchPseudofunctor :=
      { U := U_A
        map := pAW
        isSmooth := hrepAW _ A.isSmooth
        isSurjective := hrepAW _ A.isSurjective }
    have hstrAW' : (W.toStackOver X).str ((pAW.app (.mk (op U_A))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U_A ⟶ U_A)) from ⟨⟨𝟙 U_A⟩⟩)) =
        j₁ ≫ X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := hstrAW
    have hftW : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.toStackOver X) := by
      refine ⟨hAlgW, AW, ?_, ?_⟩
      · change QuasiCompact ((W.toStackOver X).str ((pAW.app (.mk (op U_A))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U_A ⟶ U_A)) from ⟨⟨𝟙 U_A⟩⟩)))
        rw [hstrAW']
        have : AlgebraicGeometry.IsClosedImmersion j₁ := hj₁
        have : QuasiCompact (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hqcA
        infer_instance
      · change LocallyOfFiniteType ((W.toStackOver X).str ((pAW.app (.mk (op U_A))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U_A ⟶ U_A)) from ⟨⟨𝟙 U_A⟩⟩)))
        rw [hstrAW']
        have : AlgebraicGeometry.IsClosedImmersion j₁ := hj₁
        have : LocallyOfFiniteType (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
        infer_instance
    exact ⟨hdmW, hsepW, hftW⟩
  -- Step 6: `U` inherits DM, separated, finite type from `W`
  have hU_props : IsDeligneMumford U.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack U ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack U := by
    obtain ⟨hU_diag, hU_sep_of_alg⟩ :=
      @fullSubstack_diag_and_separated B (W.toStackOver X) P_O hPO_iso hPO_map hPO_stack hW_props.2.1
    obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hW_props.1.exists_etale_atlas
    obtain ⟨hV₀open, R₀, e₀, he₀⟩ := h_rep_open_witness U₀ p₀
    let V₀ : U₀.Opens := ⟨(fun s : U₀ => StackPoints.ofScheme p₀ s) ⁻¹' O, hV₀open⟩
    obtain ⟨pU, _, hrepU⟩ := @fullSubstack_pullback_atlas B (W.toStackOver X) P_O hPO_iso hPO_map
      hPO_stack U₀ V₀ p₀ V₀.ι R₀ e₀ he₀
    have hEtU : IsRepresentableWith (HoldsViaSome @Etale) pU := hrepU _ hEt₀
    have hSurjU : IsRepresentableWith (HoldsViaSome @Surjective) pU := hrepU _ hSurj₀
    have hAlgU : IsAlgebraicStack U.X :=
      ⟨hU_diag, ⟨{
        U := V₀
        map := pU
        isSmooth := ⟨hEtU.1, hEtU.2.1, fun T t => by
          obtain ⟨R, π, hπ⟩ := hEtU.2.2 T t
          exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
        isSurjective := hSurjU }⟩⟩
    have hdmU : IsDeligneMumford U.X := ⟨hAlgU, V₀, pU, hEtU, hSurjU⟩
    have hsepU : dmFiniteTypeProperStacks.IsSeparatedStack U := hU_sep_of_alg hAlgU
    obtain ⟨_, A, hqcA, hlftA⟩ := hW_props.2.2
    obtain ⟨hV₁open, R₁, e₁, he₁⟩ := h_rep_open_witness A.U A.map
    let V₁ : A.U.Opens := ⟨(fun s : A.U => StackPoints.ofScheme A.map s) ⁻¹' O, hV₁open⟩
    obtain ⟨pAU, hstrAU, hrepAU⟩ := @fullSubstack_pullback_atlas B (W.toStackOver X) P_O hPO_iso
      hPO_map hPO_stack A.U V₁ A.map V₁.ι R₁ e₁ he₁
    let AU : SmoothAtlas U.X.toSchPseudofunctor :=
      { U := V₁
        map := pAU
        isSmooth := hrepAU _ A.isSmooth
        isSurjective := hrepAU _ A.isSurjective }
    have hstrAU' : U.str ((pAU.app (.mk (op (V₁ : Scheme.{u})))).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((V₁ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)) =
        V₁.ι ≫ (W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := hstrAU
    have hqcV₁ : QuasiCompact V₁.ι := ⟨fun S hS_open hS_comp => by
      have hret : IsRetrocompact (V₁ : Set A.U) := hretro A.U A.map
      have hind : Topology.IsInducing V₁.ι.base :=
        (inferInstance : IsOpenImmersion V₁.ι).base_open.isInducing
      rw [hind.isCompact_iff]
      have himg : V₁.ι '' (V₁.ι ⁻¹' S) = (V₁ : Set A.U) ∩ S := by
        rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm]
      rw [himg]
      exact hret hS_comp hS_open⟩
    have hftU : dmFiniteTypeProperStacks.IsFiniteTypeStack U := by
      refine ⟨hAlgU, AU, ?_, ?_⟩
      · change QuasiCompact (U.str ((pAU.app (.mk (op (V₁ : Scheme.{u})))).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((V₁ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)))
        rw [hstrAU']
        have : QuasiCompact V₁.ι := hqcV₁
        have : QuasiCompact ((W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hqcA
        infer_instance
      · change LocallyOfFiniteType (U.str ((pAU.app (.mk (op (V₁ : Scheme.{u})))).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((V₁ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)))
        rw [hstrAU']
        have : LocallyOfFiniteType V₁.ι := inferInstance
        have : LocallyOfFiniteType ((W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
        infer_instance
    exact ⟨hdmU, hsepU, hftU⟩
  -- Step 7: map `f : |U| → |W|` and remaining properties
  let f : StackPoints U.X → StackPoints W.toStack :=
    Quot.map (fun a => ⟨a.S, a.isSpecOfField, a.x.obj⟩) (by
      rintro a b ⟨L, hL, j₁, j₂, ⟨e⟩⟩
      exact ⟨L, hL, j₁, j₂, ⟨(P_O.prop _).ι.mapIso e⟩⟩)
  refine ⟨U, i, f, ⟨hW_props.1, hU_props.1, hW_props.2.1, hU_props.2.1,
    hW_props.2.2, hU_props.2.2, h_rep_open⟩, ?_, ?_, ?_⟩
  · intro T t s
    rfl
  · ext w
    constructor
    · rintro ⟨q, rfl⟩
      refine Quot.inductionOn q ?_
      rintro ⟨S, hS, y⟩
      obtain ⟨K, hK, ⟨eS⟩⟩ := hS
      let _ := hK.toField
      let s₀ : S := eS.inv (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
      have hEq := hofObj_field (Z := W.toStack) ⟨K, hK, ⟨eS⟩⟩ y.obj s₀
      change Quot.mk _ ⟨S, ⟨K, hK, ⟨eS⟩⟩, y.obj⟩ ∈ O
      rw [← hEq]
      exact y.property s₀
    · intro hw
      revert hw
      refine Quot.inductionOn w ?_
      rintro ⟨S, hS, x⟩ hw
      have hx : P_O.prop (.mk (op S)) x := by
        intro s
        rw [hofObj_field hS x s]
        exact hw
      exact ⟨Quot.mk _ ⟨S, hS, ⟨x, hx⟩⟩, rfl⟩
  · intro K _ x
    let s₀ : Spec (.of K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
    have hEq : (show dmFiniteTypeProperStacks.points W.toStack from
        Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
          (i.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x⟩) =
        StackPoints.ofObj x.obj s₀ :=
      (hofObj_field (Z := W.toStack) ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩ x.obj s₀).symm
    rw [hEq]
    exact x.property s₀

end HodgeAtoms.Stack.IntegralSubstack
