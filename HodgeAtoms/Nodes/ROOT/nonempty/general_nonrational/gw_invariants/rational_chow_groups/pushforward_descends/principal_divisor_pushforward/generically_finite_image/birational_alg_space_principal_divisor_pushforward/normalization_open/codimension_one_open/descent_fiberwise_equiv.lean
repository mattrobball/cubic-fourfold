module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Constructible
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful
import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma exists_field_iso_of_stackPoints_eq' {Z : StackInGroupoids.{u}}
    {U₁ U₂ : Scheme.{u}}
    (a₁ : StackInGroupoids.Hom (schemeStack U₁) Z)
    (a₂ : StackInGroupoids.Hom (schemeStack U₂) Z)
    {z₁ : U₁} {z₂ : U₂}
    (heq : StackPoints.ofScheme a₁ z₁ = StackPoints.ofScheme a₂ z₂) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (g₁ : L ⟶ U₁) (g₂ : L ⟶ U₂),
      (∀ l : L, g₁ l = z₁) ∧ (∀ l : L, g₂ l = z₂) ∧
      Nonempty ((a₁.app ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ U₁)) from ⟨⟨g₁⟩⟩) ≅
        (a₂.app ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ U₂)) from ⟨⟨g₂⟩⟩)) := by
  have hEqv : Equivalence (StackPoints.Rel (X := Z)) :=
    ⟨fun z => StackPoints.rel_iff.mpr ⟨z.S, z.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
      fun {a b} h => by
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
      fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
  have hRel := hEqv.eqvGen_iff.mp
    (Relation.EqvGen.mono (fun c d hab => StackPoints.rel_iff.mpr hab) _ _
      (Quot.eqvGen_exact heq))
  obtain ⟨L, hL, f₁, f₂, ⟨e⟩⟩ := StackPoints.rel_iff.mp hRel
  let g₁ : L ⟶ U₁ := f₁ ≫ U₁.fromSpecResidueField z₁
  let g₂ : L ⟶ U₂ := f₂ ≫ U₂.fromSpecResidueField z₂
  refine ⟨L, hL, g₁, g₂,
    fun l => Scheme.fromSpecResidueField_apply z₁ (f₁ l),
    fun l => Scheme.fromSpecResidueField_apply z₂ (f₂ l), ⟨?_⟩⟩
  have e₁ : (a₁.app ⟨op L⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅
      (Z.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
        ((Z.toSchPseudofunctor.map (U₁.fromSpecResidueField z₁).op.toLoc).toFunctor.obj
          ((a₁.app ⟨op U₁⟩).toFunctor.obj ⟨⟨𝟙 U₁⟩⟩)) :=
    (a₁.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨g₁⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ U₁))) = ⟨⟨g₁ ≫ 𝟙 U₁⟩⟩
        simp)) ≪≫
      (Cat.Hom.toNatIso (a₁.naturality g₁.op.toLoc)).app ⟨⟨𝟙 U₁⟩⟩ ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp
        (U₁.fromSpecResidueField z₁).op.toLoc f₁.op.toLoc)).app
        ((a₁.app ⟨op U₁⟩).toFunctor.obj ⟨⟨𝟙 U₁⟩⟩)
  have e₂ : (a₂.app ⟨op L⟩).toFunctor.obj ⟨⟨g₂⟩⟩ ≅
      (Z.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
        ((Z.toSchPseudofunctor.map (U₂.fromSpecResidueField z₂).op.toLoc).toFunctor.obj
          ((a₂.app ⟨op U₂⟩).toFunctor.obj ⟨⟨𝟙 U₂⟩⟩)) :=
    (a₂.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨g₂⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ U₂))) = ⟨⟨g₂ ≫ 𝟙 U₂⟩⟩
        simp)) ≪≫
      (Cat.Hom.toNatIso (a₂.naturality g₂.op.toLoc)).app ⟨⟨𝟙 U₂⟩⟩ ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp
        (U₂.fromSpecResidueField z₂).op.toLoc f₂.op.toLoc)).app
        ((a₂.app ⟨op U₂⟩).toFunctor.obj ⟨⟨𝟙 U₂⟩⟩)
  exact e₁ ≪≫ e ≪≫ e₂.symm

/-- Over the descended open `V ⟶ Y` cutting out the isomorphism locus, the second projection
`X ×_Y V ⟶ V` is an equivalence on every fibre. -/
@[blueprint "birational_alg_space.codimension_one_open.descent_fiberwise_equiv"]
theorem birational_algSpace_codimension_one_open_descentFiberwiseEquiv
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    {X Y : StackOver (Spec (.of K))}
    (XW : IntegralClosedSubstack X) (hXW : XW.W.objects.prop = ⊤)
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (hDim : YW.dimension = ((k + 1).toNat : WithBot ℕ∞))
    (p : StackOver.Hom X Y)
    (n : ℕ) {U U' : Fin n → Scheme.{u}}
    {a : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) Y.X}
    {q : ∀ i, StackInGroupoids.Hom (schemeStack (U' i)) X.X}
    {h : ∀ i, U' i ⟶ U i}
    {W : ∀ i, (U i).Opens}
    (ha_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (a i))
    (hCover : ∀ y : StackPoints Y.X,
      ∃ i : Fin n, ∃ z : U i, StackPoints.ofScheme (a i) z = y)
    (hCart : ∀ i, HodgeAtoms.Stack.IsTwoCartesian (q i)
      (HodgeAtoms.schemeStackMap (h i)) p.left (a i))
    (hW_iso : ∀ i, IsIso ((h i) ∣_ (W i)))
    (hlift : ∀ (E : IntegralClosedSubstack Y),
      E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
        IsGenericPoint (StackPoints.ofScheme (a i) z) (Set.range E.W.pointsMap))
    (V : StackOver (Spec (.of K))) (j : StackOver.Hom V Y)
    (hRep : representableOpenImmersion _ _ j.left)
    (hRange : Set.range (HodgeAtoms.Stack.stackPointsMap j.left) =
      {y : dmFiniteTypeProperStacks.points Y.X |
        ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
          StackPoints.ofScheme (a i) z = y}) :
    TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
      (StackOver.twoFibreProductSnd p j).left := by
  classical
  have _ := hk; have _ := hXW; have _ := hYW; have _ := hDim
  have _ := hCover; have _ := hlift; have _ := hRep
  let YSt : StackInGroupoids.{u} := Y.X
  let pL : StackInGroupoids.Hom X.X Y.X := p.left
  let jL : StackInGroupoids.Hom V.X Y.X := j.left
  let FSt : StackInGroupoids.{u} := (StackOver.twoFibreProduct p j).X
  let F : SchPseudofunctor.{u} := FSt.toSchPseudofunctor
  let G : SchPseudofunctor.{u} := V.X.toSchPseudofunctor
  let η : Pseudofunctor.StrongTrans F G := (StackOver.twoFibreProductSnd p j).left
  have _ : F.IsStack Scheme.fppfTopology := FSt.isStack
  have _ : G.IsStack Scheme.fppfTopology := V.X.isStack
  -- Step 1: Uniqueness & existence of lifts into `U' i` over `W i`, and categorical pullback
  -- contractibility over morphisms factoring through `W i`.
  have hLiftW : ∀ (i : Fin n) {S : Scheme.{u}} (gW : S ⟶ (W i : Scheme.{u})),
      (∃ u' : S ⟶ U' i, u' ≫ h i = gW ≫ (W i).ι) ∧
      ∀ (u'₁ u'₂ : S ⟶ U' i),
        u'₁ ≫ h i = gW ≫ (W i).ι → u'₂ ≫ h i = gW ≫ (W i).ι → u'₁ = u'₂ := by
    intro i S gW
    have _ : IsIso ((h i) ∣_ (W i)) := hW_iso i
    constructor
    · refine ⟨gW ≫ inv ((h i) ∣_ (W i)) ≫ (h i ⁻¹ᵁ W i).ι, ?_⟩
      rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
        IsIso.inv_hom_id_assoc]
    · intro u'₁ u'₂ h1 h2
      have h1r : Set.range u'₁.base ⊆ ((h i ⁻¹ᵁ W i) : Set (U' i)) := by
        rintro _ ⟨s, rfl⟩
        change (h i) (u'₁ s) ∈ (W i).carrier
        have : (h i) (u'₁ s) = (u'₁ ≫ h i) s := rfl
        rw [this, h1]
        exact (gW s).2
      have h2r : Set.range u'₂.base ⊆ ((h i ⁻¹ᵁ W i) : Set (U' i)) := by
        rintro _ ⟨s, rfl⟩
        change (h i) (u'₂ s) ∈ (W i).carrier
        have : (h i) (u'₂ s) = (u'₂ ≫ h i) s := rfl
        rw [this, h2]
        exact (gW s).2
      let v₁ : S ⟶ ((h i ⁻¹ᵁ W i) : Scheme.{u}) :=
        IsOpenImmersion.lift (h i ⁻¹ᵁ W i).ι u'₁ (by simpa [Scheme.Opens.range_ι] using h1r)
      let v₂ : S ⟶ ((h i ⁻¹ᵁ W i) : Scheme.{u}) :=
        IsOpenImmersion.lift (h i ⁻¹ᵁ W i).ι u'₂ (by simpa [Scheme.Opens.range_ι] using h2r)
      have hv₁ : v₁ ≫ (h i ⁻¹ᵁ W i).ι = u'₁ := IsOpenImmersion.lift_fac _ _ _
      have hv₂ : v₂ ≫ (h i ⁻¹ᵁ W i).ι = u'₂ := IsOpenImmersion.lift_fac _ _ _
      have hW_eq : v₁ ≫ ((h i) ∣_ (W i)) = v₂ ≫ ((h i) ∣_ (W i)) := by
        rw [← cancel_mono (W i).ι, Category.assoc, Category.assoc,
          morphismRestrict_ι, ← Category.assoc, ← Category.assoc, hv₁, hv₂, h1, h2]
      have hv_eq : v₁ = v₂ := (cancel_mono ((h i) ∣_ (W i))).1 hW_eq
      rw [← hv₁, ← hv₂, hv_eq]
  -- Over any `gW : S ⟶ W i`, any two objects of `X(S) ×_{Y(S)} {a_i(gW ≫ (W i).ι)}` have a unique
  -- morphism between them, and there exists at least one such object.
  have hFiberContractible : ∀ (i : Fin n) {S : Scheme.{u}} (gW : S ⟶ (W i : Scheme.{u})),
      (∃ x : X.X.toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty ((pL.app ⟨op S⟩).toFunctor.obj x ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩)) ∧
      ∀ (x₁ x₂ : X.X.toSchPseudofunctor.obj ⟨op S⟩)
        (e₁ : (pL.app ⟨op S⟩).toFunctor.obj x₁ ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩)
        (e₂ : (pL.app ⟨op S⟩).toFunctor.obj x₂ ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩),
        ∃! α : x₁ ⟶ x₂, (pL.app ⟨op S⟩).toFunctor.map α ≫ e₂.hom = e₁.hom := by
    intro i S gW
    have hCart_i : HodgeAtoms.Stack.IsTwoCartesian (q i)
        (HodgeAtoms.schemeStackMap (h i)) pL (a i) := hCart i
    obtain ⟨sq, hApex, hFst, hSnd⟩ := hCart_i
    rcases sq with ⟨_, _, _, apex, fst, snd, comm, hEqv'⟩
    dsimp only at hApex hFst hSnd
    subst hApex
    cases hFst
    cases hSnd
    let K0 : (schemeStack (U' i)).toSchPseudofunctor.obj ⟨op S⟩ ⥤
        CategoricalPullback (pL.app ⟨op S⟩).toFunctor ((a i).app ⟨op S⟩).toFunctor :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (pL.app ⟨op S⟩).toFunctor ((a i).app ⟨op S⟩).toFunctor
        ((schemeStack (U' i)).toSchPseudofunctor.obj ⟨op S⟩)).obj
        { fst := ((q i).app ⟨op S⟩).toFunctor
          snd := ((HodgeAtoms.schemeStackMap (h i)).app ⟨op S⟩).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨op S⟩) }
    have _ : K0.IsEquivalence := hEqv' (op S)
    constructor
    · obtain ⟨u', hu'⟩ := (hLiftW i gW).1
      let obj_u := K0.obj ⟨⟨u'⟩⟩
      have h_snd : obj_u.snd = ⟨⟨gW ≫ (W i).ι⟩⟩ := by
        change (⟨⟨u' ≫ h i⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U i))) = ⟨⟨gW ≫ (W i).ι⟩⟩
        rw [hu']
      refine ⟨obj_u.fst, ⟨obj_u.iso ≪≫ ((a i).app ⟨op S⟩).toFunctor.mapIso (eqToIso h_snd)⟩⟩
    · intro x₁ x₂ e₁ e₂
      let c₁ : CategoricalPullback (pL.app ⟨op S⟩).toFunctor ((a i).app ⟨op S⟩).toFunctor :=
        { fst := x₁, snd := ⟨⟨gW ≫ (W i).ι⟩⟩, iso := e₁ }
      let c₂ : CategoricalPullback (pL.app ⟨op S⟩).toFunctor ((a i).app ⟨op S⟩).toFunctor :=
        { fst := x₂, snd := ⟨⟨gW ≫ (W i).ι⟩⟩, iso := e₂ }
      let z₁ := K0.asEquivalence.inverse.obj c₁
      let z₂ := K0.asEquivalence.inverse.obj c₂
      have ez₁ : K0.obj z₁ ≅ c₁ := K0.asEquivalence.counitIso.app c₁
      have ez₂ : K0.obj z₂ ≅ c₂ := K0.asEquivalence.counitIso.app c₂
      have hz₁_h : z₁.down.as ≫ h i = gW ≫ (W i).ι :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ez₁.hom.snd
      have hz₂_h : z₂.down.as ≫ h i = gW ≫ (W i).ι :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ez₂.hom.snd
      have hz_eq : z₁ = z₂ := by
        have h_as : z₁.down.as = z₂.down.as := (hLiftW i gW).2 _ _ hz₁_h hz₂_h
        cases hz1 : z₁ with | up d₁ => cases d₁ with | mk f₁ =>
        cases hz2 : z₂ with | up d₂ => cases d₂ with | mk f₂ =>
        rw [hz1, hz2] at h_as
        change f₁ = f₂ at h_as
        subst h_as; rfl
      let e12 : c₁ ≅ c₂ := ez₁.symm ≪≫ K0.mapIso (eqToIso hz_eq) ≪≫ ez₂
      refine ⟨e12.hom.fst, ?_, ?_⟩
      · have hw := e12.hom.w
        have hsnd : e12.hom.snd = 𝟙 _ := by
          rcases e12.hom.snd with ⟨⟨_⟩⟩
          rfl
        rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
        exact hw
      · intro α hα
        let m : c₁ ⟶ c₂ :=
          { fst := α
            snd := 𝟙 _
            w := by rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact hα }
        have hm_eq : m = e12.hom := by
          have h1 : K0.asEquivalence.inverse.map m = K0.asEquivalence.inverse.map e12.hom := by
            have hsub : ∀ {x y : (schemeStack (U' i)).toSchPseudofunctor.obj ⟨op S⟩}
                (f g : x ⟶ y), f = g := fun f g => by
              cases f; cases g; congr 1
            exact hsub _ _
          exact K0.asEquivalence.inverse.map_injective h1
        exact congrArg CategoricalPullback.Hom.fst hm_eq
  -- Step 2: For any `T : Scheme` and `v : V(T)`, construct an fppf covering sieve of `T`
  -- on every arrow of which `j(v)` lifts to `a i` over `W i`.
  have hCoverW : ∀ {T : Scheme.{u}} (v : G.obj ⟨op T⟩),
      ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃S : Scheme.{u}⦄ (f : S ⟶ T), R f →
        ∃ (i : Fin n) (gW : S ⟶ (W i : Scheme.{u})),
          Nonempty ((j.left.app ⟨op S⟩).toFunctor.obj
            ((G.map f.op.toLoc).toFunctor.obj v) ≅
            ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩) := by
    intro T v
    let tV : StackInGroupoids.Hom (schemeStack T) V.X :=
      (StackInGroupoids.yonedaEquiv T V.X).inverse.obj v
    let t : StackInGroupoids.Hom (schemeStack T) Y.X := tV.vcomp j.left
    choose R_i hEt_i using fun i : Fin n => (ha_etale i).2.2 T t
    choose π_i hEtale_i using hEt_i
    let q_i : ∀ i : Fin n, (π_i i).U ⟶ T := fun i =>
      yoneda.preimage ((π_i i).a ≫ (R_i i).toBase)
    let p_i : ∀ i : Fin n, (π_i i).U ⟶ U i := fun i =>
      yoneda.preimage ((π_i i).a ≫ (R_i i).toSource)
    let O_i : ∀ i : Fin n, ((π_i i).U).Opens := fun i => (p_i i) ⁻¹ᵁ (W i)
    let g_i : ∀ i : Fin n, ((O_i i) : Scheme.{u}) ⟶ T := fun i => (O_i i).ι ≫ q_i i
    have hg_surj : ∀ s : T, ∃ i : Fin n, ∃ x : (O_i i : Scheme.{u}), g_i i x = s := by
      intro s
      have hs_mem : (StackPoints.ofScheme t s : dmFiniteTypeProperStacks.points Y.X) ∈
          Set.range (HodgeAtoms.Stack.stackPointsMap j.left) := by
        refine ⟨StackPoints.ofScheme tV s, ?_⟩
        change HodgeAtoms.Stack.stackPointsMap j.left (Quot.mk _ _) = Quot.mk _ _
        erw [stackPointsMap_mk]
        refine Quot.sound ⟨Spec (T.residueField s),
          ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
            (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
          (Cat.Hom.toNatIso (j.left.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
            (.mk (op (Spec (T.residueField s)))))).symm.app _
      erw [hRange] at hs_mem
      rcases hs_mem with ⟨i, z, hzW, hEq⟩
      obtain ⟨L, hL, g₁, g₂, hg₁, hg₂, ⟨e⟩⟩ :=
        exists_field_iso_of_stackPoints_eq' (a i) t hEq
      let c : CategoricalPullback ((a i).app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
        { fst := ⟨⟨g₁⟩⟩, snd := ⟨⟨g₂⟩⟩, iso := e }
      have _ := (R_i i).isEquivalence (op L)
      let y_obj := ((R_i i).equiv (op L)).asEquivalence.inverse.obj c
      let y : (R_i i).space.obj (op L) := y_obj.down.as
      have ey : ((R_i i).equiv (op L)).obj ⟨⟨y⟩⟩ ≅ c :=
        ((R_i i).equiv (op L)).asEquivalence.counitIso.app c
      have hy_src : (R_i i).toSource.app (op L) y = g₁ :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ey.hom.fst
      have hy_base : (R_i i).toBase.app (op L) y = g₂ :=
        CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ey.hom.snd
      let gL : yoneda.obj L ⟶ (R_i i).space := yonedaEquiv.symm y
      have hrep := (π_i i).isEtaleAtlas.relativelyRepresentable
      let Z : Scheme.{u} := hrep.pullback gL
      let lift : Z ⟶ (π_i i).U := yoneda.preimage (hrep.fst gL)
      let proj : Z ⟶ L := hrep.snd gL
      have hsurj := (π_i i).isEtaleAtlas.surjective_snd gL
      have hsq : yoneda.map lift ≫ (π_i i).a = yoneda.map proj ≫ gL := by
        rw [yoneda.map_preimage]; exact hrep.w gL
      let l₀ : L := Classical.choice (isSpecOfField_subsingleton hL).2
      obtain ⟨w, _⟩ := hsurj.surj l₀
      have hlift_p : lift ≫ p_i i = proj ≫ g₁ := by
        apply yoneda.map_injective
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          show yoneda.map (p_i i) = (π_i i).a ≫ (R_i i).toSource from yoneda.map_preimage _,
          ← Category.assoc, hsq, Category.assoc]
        congr 1
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hy_src
      have hlift_q : lift ≫ q_i i = proj ≫ g₂ := by
        apply yoneda.map_injective
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          show yoneda.map (q_i i) = (π_i i).a ≫ (R_i i).toBase from yoneda.map_preimage _,
          ← Category.assoc, hsq, Category.assoc]
        congr 1
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hy_base
      have hxO : lift w ∈ (O_i i).carrier := by
        change (p_i i) (lift w) ∈ (W i).carrier
        have h1 : (p_i i) (lift w) = (lift ≫ p_i i) w := rfl
        rw [h1, hlift_p]
        change g₁ (proj w) ∈ (W i).carrier
        rw [hg₁]
        exact hzW
      refine ⟨i, ⟨lift w, hxO⟩, ?_⟩
      change (q_i i) (lift w) = s
      have h1 : (q_i i) (lift w) = (lift ≫ q_i i) w := rfl
      rw [h1, hlift_q]
      change g₂ (proj w) = s
      exact hg₂ (proj w)
    have hcov_mem : Presieve.ofArrows (fun i : Fin n => (O_i i : Scheme.{u})) g_i ∈
        Scheme.fppfPrecoverage T := by
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨hg_surj, fun i => ?_⟩
      have _ : Etale (q_i i) := hEtale_i i
      have _ : Etale (g_i i) := inferInstance
      exact ⟨inferInstance, inferInstance⟩
    refine ⟨Sieve.generate (Presieve.ofArrows (fun i : Fin n => (O_i i : Scheme.{u})) g_i),
      Precoverage.generate_mem_toGrothendieck hcov_mem, ?_⟩
    rintro S f ⟨_, k, _, ⟨i⟩, rfl⟩
    let gW : S ⟶ (W i : Scheme.{u}) := k ≫ ((p_i i) ∣_ (W i))
    have hgW_eq : gW ≫ (W i).ι = (k ≫ (O_i i).ι) ≫ p_i i := by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
    refine ⟨i, gW, ⟨?_⟩⟩
    -- Build the isomorphism `(jL)(f^* v) ≅ (a i)(gW ≫ (W i).ι)` by pulling back `obj₀.iso`.
    let m : S ⟶ (π_i i).U := k ≫ (O_i i).ι
    let x₀ := (π_i i).a.app (op (π_i i).U) (𝟙 (π_i i).U)
    let obj₀ := ((R_i i).equiv (op (π_i i).U)).obj ⟨⟨x₀⟩⟩
    have hp_eq : obj₀.fst.down.as = p_i i := by
      have h1 := congrArg (fun φ : yoneda.obj (π_i i).U ⟶ yoneda.obj (U i) =>
        φ.app (op (π_i i).U) (𝟙 (π_i i).U)) (yoneda.map_preimage ((π_i i).a ≫ (R_i i).toSource))
      exact h1.symm.trans (Category.id_comp (p_i i))
    have hq_eq : obj₀.snd.down.as = q_i i := by
      have h1 := congrArg (fun φ : yoneda.obj (π_i i).U ⟶ yoneda.obj T =>
        φ.app (op (π_i i).U) (𝟙 (π_i i).U)) (yoneda.map_preimage ((π_i i).a ≫ (R_i i).toBase))
      exact h1.symm.trans (Category.id_comp (q_i i))
    have hp_obj : (⟨⟨p_i i⟩⟩ : ULift.{u + 1} (Discrete ((π_i i).U ⟶ U i))) = obj₀.fst := by
      cases hfst : obj₀.fst with | up d => cases d with | mk φ =>
      change (⟨⟨p_i i⟩⟩ : ULift.{u + 1} (Discrete ((π_i i).U ⟶ U i))) = ⟨⟨φ⟩⟩
      have hφ : φ = p_i i := by rw [← hp_eq, hfst]
      rw [hφ]
    have hq_obj : obj₀.snd = (⟨⟨q_i i⟩⟩ : ULift.{u + 1} (Discrete ((π_i i).U ⟶ T))) := by
      cases hsnd : obj₀.snd with | up d => cases d with | mk φ =>
      change (⟨⟨φ⟩⟩ : ULift.{u + 1} (Discrete ((π_i i).U ⟶ T))) = ⟨⟨q_i i⟩⟩
      have hφ : φ = q_i i := by rw [← hq_eq, hsnd]
      rw [hφ]
    have e₀ : ((a i).app ⟨op (π_i i).U⟩).toFunctor.obj ⟨⟨p_i i⟩⟩ ≅
        (t.app ⟨op (π_i i).U⟩).toFunctor.obj ⟨⟨q_i i⟩⟩ :=
      ((a i).app ⟨op (π_i i).U⟩).toFunctor.mapIso (eqToIso hp_obj) ≪≫
        obj₀.iso ≪≫
        (t.app ⟨op (π_i i).U⟩).toFunctor.mapIso (eqToIso hq_obj)
    have e_m : (t.app ⟨op S⟩).toFunctor.obj ⟨⟨m ≫ q_i i⟩⟩ ≅
        ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨m ≫ p_i i⟩⟩ :=
      (Cat.Hom.toNatIso (t.naturality m.op.toLoc)).app ⟨⟨q_i i⟩⟩ ≪≫
        (YSt.toSchPseudofunctor.map m.op.toLoc).toFunctor.mapIso e₀.symm ≪≫
        (Cat.Hom.toNatIso ((a i).naturality m.op.toLoc)).symm.app ⟨⟨p_i i⟩⟩
    have hmq : m ≫ q_i i = k ≫ g_i i := Category.assoc k (O_i i).ι (q_i i)
    have e_t : (j.left.app ⟨op S⟩).toFunctor.obj ((G.map (k ≫ g_i i).op.toLoc).toFunctor.obj v) ≅
        (t.app ⟨op S⟩).toFunctor.obj ⟨⟨m ≫ q_i i⟩⟩ := by
      change (t.app ⟨op S⟩).toFunctor.obj ⟨⟨k ≫ g_i i⟩⟩ ≅ _
      exact (t.app ⟨op S⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨k ≫ g_i i⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ T))) = ⟨⟨m ≫ q_i i⟩⟩
        rw [hmq]))
    exact e_t ≪≫ e_m ≪≫ ((a i).app ⟨op S⟩).toFunctor.mapIso (eqToIso (by
      change (⟨⟨m ≫ p_i i⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U i))) = ⟨⟨gW ≫ (W i).ι⟩⟩
      rw [hgW_eq]))
  -- Step 3: `η` is locally faithful, locally full, and locally essentially surjective for `fppfTopology`.
  have _ : η.IsLocallyFaithful Scheme.fppfTopology := {
    exists_covering_map_eq := fun {T M N} y y' h => by
      obtain ⟨R, hR, hW⟩ := hCoverW M.snd
      refine ⟨R, hR, fun S f hf => ?_⟩
      obtain ⟨i, gW, ⟨eY⟩⟩ := hW f hf
      let Mf : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (jL.app ⟨op S⟩).toFunctor :=
        (F.map f.op.toLoc).toFunctor.obj M
      let Nf : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (jL.app ⟨op S⟩).toFunctor :=
        (F.map f.op.toLoc).toFunctor.obj N
      let yf : Mf ⟶ Nf := (F.map f.op.toLoc).toFunctor.map y
      let y'f : Mf ⟶ Nf := (F.map f.op.toLoc).toFunctor.map y'
      have hsnd_eq : yf.snd = y'f.snd := congrArg (G.map f.op.toLoc).toFunctor.map h
      let eM : (pL.app ⟨op S⟩).toFunctor.obj Mf.fst ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩ := Mf.iso ≪≫ eY
      let eN : (pL.app ⟨op S⟩).toFunctor.obj Nf.fst ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩ :=
        Nf.iso ≪≫ ((jL.app ⟨op S⟩).toFunctor.mapIso (asIso yf.snd)).symm ≪≫ eY
      have huniq := (hFiberContractible i gW).2 Mf.fst Nf.fst eM eN
      have hy_ok : (pL.app ⟨op S⟩).toFunctor.map yf.fst ≫ eN.hom = eM.hom := by
        change (pL.app ⟨op S⟩).toFunctor.map yf.fst ≫
            (Nf.iso.hom ≫ (((jL.app ⟨op S⟩).toFunctor.mapIso (asIso yf.snd)).inv ≫ eY.hom)) =
          Mf.iso.hom ≫ eY.hom
        erw [← Category.assoc, yf.w, Category.assoc,
          ← Category.assoc ((jL.app ⟨op S⟩).toFunctor.map yf.snd),
          ((jL.app ⟨op S⟩).toFunctor.mapIso (asIso yf.snd)).hom_inv_id, Category.id_comp]
      have hy'_ok : (pL.app ⟨op S⟩).toFunctor.map y'f.fst ≫ eN.hom = eM.hom := by
        change (pL.app ⟨op S⟩).toFunctor.map y'f.fst ≫
            (Nf.iso.hom ≫ (((jL.app ⟨op S⟩).toFunctor.mapIso (asIso yf.snd)).inv ≫ eY.hom)) =
          Mf.iso.hom ≫ eY.hom
        erw [← Category.assoc, y'f.w, ← hsnd_eq, Category.assoc,
          ← Category.assoc ((jL.app ⟨op S⟩).toFunctor.map yf.snd),
          ((jL.app ⟨op S⟩).toFunctor.mapIso (asIso yf.snd)).hom_inv_id, Category.id_comp]
      have hfst_eq : yf.fst = y'f.fst := (huniq.unique hy_ok hy'_ok)
      exact CategoricalPullback.Hom.ext hfst_eq hsnd_eq }
  have _ : η.IsLocallyFull Scheme.fppfTopology := {
    exists_covering_lift := fun {T M N} z => by
      obtain ⟨R, hR, hW⟩ := hCoverW M.snd
      refine ⟨R, hR, fun S f hf => ?_⟩
      obtain ⟨i, gW, ⟨eY⟩⟩ := hW f hf
      let Mf : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (jL.app ⟨op S⟩).toFunctor :=
        (F.map f.op.toLoc).toFunctor.obj M
      let Nf : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (jL.app ⟨op S⟩).toFunctor :=
        (F.map f.op.toLoc).toFunctor.obj N
      let β : Mf.snd ⟶ Nf.snd :=
        (η.naturality f.op.toLoc).hom.toNatTrans.app M ≫
          (G.map f.op.toLoc).toFunctor.map z ≫
          (η.naturality f.op.toLoc).inv.toNatTrans.app N
      let eM : (pL.app ⟨op S⟩).toFunctor.obj Mf.fst ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩ := Mf.iso ≪≫ eY
      let eN : (pL.app ⟨op S⟩).toFunctor.obj Nf.fst ≅
          ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩ :=
        Nf.iso ≪≫ ((jL.app ⟨op S⟩).toFunctor.mapIso (asIso β)).symm ≪≫ eY
      obtain ⟨α, hα, _⟩ := (hFiberContractible i gW).2 Mf.fst Nf.fst eM eN
      have hw : (pL.app ⟨op S⟩).toFunctor.map α ≫ Nf.iso.hom =
          Mf.iso.hom ≫ (jL.app ⟨op S⟩).toFunctor.map β := by
        let 𝒞 := Y.X.toSchPseudofunctor.obj ⟨op S⟩
        let x1 : 𝒞 := (pL.app ⟨op S⟩).toFunctor.obj Mf.fst
        let x2 : 𝒞 := (pL.app ⟨op S⟩).toFunctor.obj Nf.fst
        let x3 : 𝒞 := (jL.app ⟨op S⟩).toFunctor.obj Nf.snd
        let x4 : 𝒞 := (jL.app ⟨op S⟩).toFunctor.obj Mf.snd
        let x5 : 𝒞 := ((a i).app ⟨op S⟩).toFunctor.obj ⟨⟨gW ≫ (W i).ι⟩⟩
        let A : x1 ⟶ x2 := (pL.app ⟨op S⟩).toFunctor.map α
        let B : x2 ⟶ x3 := Nf.iso.hom
        let C : x3 ⟶ x4 := ((jL.app ⟨op S⟩).toFunctor.mapIso (asIso β)).inv
        let D : x4 ⟶ x3 := (jL.app ⟨op S⟩).toFunctor.map β
        let E : x4 ⟶ x5 := eY.hom
        let E' : x5 ⟶ x4 := eY.inv
        let Mh : x1 ⟶ x4 := Mf.iso.hom
        have hCD : C ≫ D = 𝟙 x3 := ((jL.app ⟨op S⟩).toFunctor.mapIso (asIso β)).inv_hom_id
        have hEE' : E ≫ E' = 𝟙 x4 := eY.hom_inv_id
        have hα' : A ≫ (B ≫ (C ≫ E)) = Mh ≫ E := hα
        change A ≫ B = Mh ≫ D
        calc A ≫ B
            = (A ≫ B) ≫ 𝟙 x3 := (Category.comp_id _).symm
          _ = (A ≫ B) ≫ (C ≫ D) := by rw [hCD]
          _ = ((A ≫ B) ≫ C) ≫ D := (Category.assoc _ _ _).symm
          _ = (((A ≫ B) ≫ C) ≫ 𝟙 x4) ≫ D := by rw [Category.comp_id]
          _ = (((A ≫ B) ≫ C) ≫ (E ≫ E')) ≫ D := by rw [hEE']
          _ = ((A ≫ (B ≫ (C ≫ E))) ≫ E') ≫ D := by simp only [Category.assoc]
          _ = ((Mh ≫ E) ≫ E') ≫ D := by rw [hα']
          _ = (Mh ≫ (E ≫ E')) ≫ D := by simp only [Category.assoc]
          _ = Mh ≫ D := by rw [hEE', Category.comp_id]
      let y : Mf ⟶ Nf := { fst := α, snd := β, w := hw }
      refine ⟨y, ?_⟩
      erw [Pseudofunctor.StrongTrans.mapPullHom_def]
      change (η.naturality f.op.toLoc).inv.toNatTrans.app M ≫
          β ≫ (η.naturality f.op.toLoc).hom.toNatTrans.app N =
        (G.map f.op.toLoc).toFunctor.map z
      have hL : (η.naturality f.op.toLoc).inv.toNatTrans.app M ≫
          (η.naturality f.op.toLoc).hom.toNatTrans.app M = 𝟙 _ :=
        (Cat.Hom.toNatIso (η.naturality f.op.toLoc)).inv_hom_id_app M
      have hR : (η.naturality f.op.toLoc).inv.toNatTrans.app N ≫
          (η.naturality f.op.toLoc).hom.toNatTrans.app N = 𝟙 _ :=
        (Cat.Hom.toNatIso (η.naturality f.op.toLoc)).inv_hom_id_app N
      dsimp only [β]
      erw [Category.assoc, Category.assoc, hR, Category.comp_id, ← Category.assoc, hL,
        Category.id_comp] }
  have _ : η.IsLocallyEssSurj Scheme.fppfTopology := {
    exists_covering_lift := fun {T} v => by
      obtain ⟨R, hR, hW⟩ := hCoverW v
      refine ⟨R, hR, fun S f hf => ?_⟩
      obtain ⟨i, gW, ⟨eY⟩⟩ := hW f hf
      obtain ⟨x, ⟨ex⟩⟩ := (hFiberContractible i gW).1
      exact ⟨{ fst := x, snd := (G.map f.op.toLoc).toFunctor.obj v, iso := ex ≪≫ eY.symm },
        ⟨Iso.refl _⟩⟩ }
  -- Step 4: Locally fully faithful between prestacks → fully faithful components;
  -- locally essentially surjective + fully faithful between stacks → fibrewise equivalence!
  have hFF : ∀ T : Scheme.{u}, (η.app (.mk (op T))).toFunctor.FullyFaithful := by
    intro T
    let idF : Pseudofunctor.StrongTrans F F := Pseudofunctor.StrongTrans.id F
    have _ : ∀ a, (idF.app a).toFunctor.Full := fun _ => inferInstanceAs (𝟭 _).Full
    have _ : ∀ a, (idF.app a).toFunctor.Faithful := fun _ => inferInstanceAs (𝟭 _).Faithful
    have _ : idF.IsLocallyFull Scheme.fppfTopology :=
      Pseudofunctor.StrongTrans.isLocallyFull_of_full Scheme.fppfTopology idF
    have _ : idF.IsLocallyFaithful Scheme.fppfTopology :=
      Pseudofunctor.StrongTrans.isLocallyFaithful_of_faithful Scheme.fppfTopology idF
    exact
      { preimage := fun {M N} z => η.liftHom Scheme.fppfTopology idF z
        map_preimage := fun {M N} z => by
          have h1 := (η.liftHomEquiv Scheme.fppfTopology idF M N).symm_apply_apply z
          rw [Pseudofunctor.StrongTrans.liftHomEquiv_apply,
            Pseudofunctor.StrongTrans.liftHomEquiv_symm_apply] at h1
          exact (idF.liftHom_map Scheme.fppfTopology η _).symm.trans h1
        preimage_map := fun {M N} y => η.liftHom_map Scheme.fppfTopology idF y }
  exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T =>
    Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj
      (J := Scheme.fppfTopology) η hFF T

end HodgeAtoms.Stack
