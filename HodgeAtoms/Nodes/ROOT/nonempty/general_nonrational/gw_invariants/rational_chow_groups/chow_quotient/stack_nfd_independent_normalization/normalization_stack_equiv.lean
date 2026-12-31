module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.scheme_normalization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.HodgeAtoms.Stack.IntegralSubstack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory


private lemma fppf_sheaf (P : SchemePresheaf.{u}) (hP : IsAlgebraicSpace P)
    {V' V : Scheme.{u}} (f : V' ⟶ V) [Etale f] [Surjective f] :
    Presieve.IsSheafFor P (Presieve.singleton f) := by
  have hSh : Presieve.IsSheaf Scheme.fppfTopology P :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology P).1 hP.isSheaf
  have hMem : Sieve.generate (Presieve.singleton f) ∈ Scheme.fppfTopology V :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage f)
  exact (Presieve.isSheafFor_iff_generate (Presieve.singleton f)).2 (hSh _ hMem)

private lemma fppf_glue (P : SchemePresheaf.{u}) (hP : IsAlgebraicSpace P)
    {V' V : Scheme.{u}} (f : V' ⟶ V) [Etale f] [Surjective f]
    (x : P.obj (op V'))
    (h : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ V'), p₁ ≫ f = p₂ ≫ f → P.map p₁.op x = P.map p₂.op x) :
    ∃! y : P.obj (op V), P.map f.op y = x :=
  (Presieve.isSheafFor_singleton (P := P) (f := f)).1 (fppf_sheaf P hP f) x h

private lemma fppf_sep (P : SchemePresheaf.{u}) (hP : IsAlgebraicSpace P)
    {V' V : Scheme.{u}} (f : V' ⟶ V) [Etale f] [Surjective f]
    {y₁ y₂ : P.obj (op V)} (h : P.map f.op y₁ = P.map f.op y₂) : y₁ = y₂ := by
  have huniq := fppf_glue P hP f (P.map f.op y₁) (fun {Z} p₁ p₂ hp => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hp])
  exact huniq.unique rfl h.symm

private noncomputable def cpFstIso {C₁ C₂ C₃ : Type (u + 1)}
    [Category.{u} C₁] [Category.{u} C₂] [Category.{u} C₃]
    {F : C₁ ⥤ C₃} {G : C₂ ⥤ C₃} {c d : CategoricalPullback F G} (e : c ≅ d)
    {x y : C₁} (hx : c.fst = x := by rfl) (hy : d.fst = y := by rfl) : x ≅ y := by
  subst hx; subst hy
  exact (CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso e

private noncomputable def cpSndIso {C₁ C₂ C₃ : Type (u + 1)}
    [Category.{u} C₁] [Category.{u} C₂] [Category.{u} C₃]
    {F : C₁ ⥤ C₃} {G : C₂ ⥤ C₃} {c d : CategoricalPullback F G} (e : c ≅ d)
    {x y : C₂} (hx : c.snd = x := by rfl) (hy : d.snd = y := by rfl) : x ≅ y := by
  subst hx; subst hy
  exact (CategoryTheory.Limits.CategoricalPullback.π₂ F G).mapIso e

private noncomputable abbrev nuMap {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B) (W : IntegralClosedSubstack X)
    (M : normalizationDatum X W) : StackInGroupoids.Hom M.source.X W.W.toStack :=
  M.nu.left

private noncomputable def discIso {C : Type u} [Category.{v} C]
    {F : Cᵒᵖ ⥤ Type w} {b : Cᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨b⟩}
    (h : pt F (T := b.unop) x = pt F (T := b.unop) y) : x ≅ y :=
  eqToIso (pt_injective h)

private lemma strongTrans_natId {𝓑 : Type*} [Bicategory 𝓑] {F G : Pseudofunctor 𝓑 Cat}
    (η : F.StrongTrans G) (a : 𝓑) (s : F.obj a) :
    (η.naturality (𝟙 a)).hom.toNatTrans.app s ≫
      (G.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj s) =
    (η.app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app s) := by
  have h := congrArg (· ≫ (G.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj s))
    (Pseudofunctor.StrongTrans.naturality_id_hom_app η a s)
  simpa [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] using h

private theorem chart_unique_iso {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (M₁ M₂ : normalizationDatum X W)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q) :
    ∃ e : R₁.space ≅ R₂.space, e.hom ≫ R₂.toBase = R₁.toBase ∧
      ∀ g : R₁.space ⟶ R₂.space, g ≫ R₂.toBase = R₁.toBase → g = e.hom := by
  classical
  have representableFlatLfp {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) Z)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
      IsRepresentableWith
        (HoldsViaSome (fun {V W : Scheme.{u}} (f : V ⟶ W) =>
          Flat f ∧ LocallyOfFinitePresentation f)) t := by
    rcases ht with ⟨hSource, hTarget, hRepresentations⟩
    refine ⟨hSource, hTarget, ?_⟩
    intro S p
    obtain ⟨R, hEtale⟩ := hRepresentations S p
    obtain ⟨π, hπ⟩ := hEtale
    refine ⟨R, ⟨π, ?_⟩⟩
    exact ⟨(Etale.iff_flat_and_formallyUnramified.mp hπ).1,
      (Etale.iff_flat_and_formallyUnramified.mp hπ).2.2⟩
  -- Locally Noetherian `U` via `chart_locallyOfFiniteType`
  let strU : U ⟶ B :=
    (W.W.toStackOver X).str ((q.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have : LocallyOfFiniteType strU :=
    chart_locallyOfFiniteType (W.W.toStackOver X) (closedSubstack_is_finite_type X W) U q hq
  have : IsLocallyNoetherian B := inferInstance
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian strU
  -- Represent `R₁` and `R₂` by finite schemes `U₁, U₂ ⟶ U`
  obtain ⟨R₁', hR₁'⟩ := M₁.finite.2.2 U q
  obtain ⟨R₂', hR₂'⟩ := M₂.finite.2.2 U q
  obtain ⟨U₁, e₁', hfin₁⟩ := (finite_presheaf_iff R₁'.toBase).mp hR₁'
  obtain ⟨U₂, e₂', hfin₂⟩ := (finite_presheaf_iff R₂'.toBase).mp hR₂'
  obtain ⟨iso₁, hiso₁⟩ := space_representation_iso_over_base R₁' R₁
  obtain ⟨iso₂, hiso₂⟩ := space_representation_iso_over_base R₂' R₂
  let e₁ : yoneda.obj U₁ ≅ R₁.space := e₁' ≪≫ iso₁
  let e₂ : yoneda.obj U₂ ≅ R₂.space := e₂' ≪≫ iso₂
  let f₁ : U₁ ⟶ U := yoneda.preimage (e₁.hom ≫ R₁.toBase)
  let f₂ : U₂ ⟶ U := yoneda.preimage (e₂.hom ≫ R₂.toBase)
  have hf₁_eq : f₁ = yoneda.preimage (e₁'.hom ≫ R₁'.toBase) := by
    apply yoneda.map_injective
    simp only [f₁, e₁, Iso.trans_hom, Category.assoc, yoneda.map_preimage]
    exact congrArg (e₁'.hom ≫ ·) hiso₁
  have hf₂_eq : f₂ = yoneda.preimage (e₂'.hom ≫ R₂'.toBase) := by
    apply yoneda.map_injective
    simp only [f₂, e₂, Iso.trans_hom, Category.assoc, yoneda.map_preimage]
    exact congrArg (e₂'.hom ≫ ·) hiso₂
  have : IsFinite f₁ := hf₁_eq ▸ hfin₁
  have : IsFinite f₂ := hf₂_eq ▸ hfin₂
  -- Show `U₁` and `U₂` are normal schemes, and extract birational open `Oᵢ : U.Opens`
  have hNormOpen : ∀ (ν : normalizationDatum X W) (R : SpaceRep ν.nu.left q)
      (V : Scheme.{u}) (eV : yoneda.obj V ≅ R.space)
      (fV : V ⟶ U) (hfV : yoneda.map fV = eV.hom ≫ R.toBase) [IsFinite fV],
      IsNormalScheme V ∧
      ∃ O : U.Opens, Dense (O : Set U) ∧ Dense (fV ⁻¹ᵁ O : Set V) ∧ IsIso (fV ∣_ O) := by
    intro ν R V eV fV hfV _
    -- 1. Build the étale chart `qV : h_V ⟶ ν.source.X` and prove `IsNormalScheme V`
    let mV : (schemeStack V).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      HodgeAtoms.Stack.ofPresheafHom eV.hom
    have hmV_eqv : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (mV.app a).toFunctor.IsEquivalence := by
      intro ⟨b⟩
      let e_b : (yoneda.obj V).obj b ≃ R.space.obj b := (eV.app b).toEquiv
      refine
        { faithful := ⟨fun {x y} k₁ k₂ _ => by
            obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
            rcases k₁ with ⟨⟨_⟩⟩; rcases k₂ with ⟨⟨_⟩⟩; rfl⟩
          full := ⟨fun {x y} k => by
            obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
            have hxy : e_b px = e_b py := hom_eq R.space (T := b.unop) k
            have hpxy : px = py := e_b.injective hxy
            subst hpxy
            exact ⟨𝟙 _, Discrete.hom_eq⟩⟩
          essSurj := ⟨fun y => by
            obtain ⟨⟨py⟩⟩ := y
            refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
              (e_b.apply_symm_apply py)⟩ }
    let eB : Bicategory.Equivalence (schemeStack V).toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence mV
    have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
        (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left q)) :=
      R.firstProjection_isRepresentableWith ν.source.X.isGroupoid hq
    let qV : StackInGroupoids.Hom (schemeStack V) ν.source.X :=
      eB.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left q))
    have hqV_et : IsRepresentableWith (HoldsViaSome @Etale) qV :=
      IsRepresentableWith.comp_equivalence eB hfstEt
    have hNormV : IsNormalScheme V := ν.normal_etale_chart V qV hqV_et
    -- 2. Extract the birational open `O : U.Opens` from `ν.birationalOpenImmersion`
    let jBir : StackInGroupoids.Hom ν.birationalOpen.X W.W.toStack := ν.birationalOpenMap.left
    let nuMap : StackInGroupoids.Hom ν.source.X W.W.toStack := ν.nu.left
    obtain ⟨Ro, V₀, eo, hι_open⟩ := ν.birationalOpenImmersion.2.2.2.2.2.2.2.2 U q
    let ι : V₀ ⟶ U := yoneda.preimage (eo.inv ≫ Ro.toBase)
    have : IsOpenImmersion ι := hι_open
    let O : U.Opens := ι.opensRange
    let f_dense :=
      Classical.choose (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)
    have hf_pt :=
      (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
        ν.birationalOpenMap.left)).2
    have hf_dense := ν.birationalDense
    -- Helper: `StackPoints.ofScheme q ⁻¹' Set.range f_dense = Set.range ι`
    have hkey : StackPoints.ofScheme q ⁻¹' Set.range f_dense = Set.range ι := by
      have hgen := points_map_ofObj jBir f_dense hf_pt
      have hlift := representableOpenImmersion_lift_field_point jBir
        ν.birationalOpenImmersion.2.2.2.2.2.2 f_dense hf_pt
      have ofObj_iso : ∀ {T : Scheme.{u}} {z z' : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩}
          (_ : z ≅ z') (s : T), StackPoints.ofObj z s = StackPoints.ofObj z' s := by
        intro T z z' i s
        apply Quot.sound
        exact ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, 𝟙 _, ⟨(W.W.toStack.toSchPseudofunctor.map
            (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
            ((W.W.toStack.toSchPseudofunctor.map
              (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso i)⟩⟩
      have mapComp : ∀ {A B T : Scheme.{u}} (g₁ : A ⟶ B) (g₂ : B ⟶ T)
          (z : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
          (W.W.toStack.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj z) ≅
            (W.W.toStack.toSchPseudofunctor.map (g₁ ≫ g₂).op.toLoc).toFunctor.obj z :=
        fun g₁ g₂ z =>
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp g₂.op.toLoc g₁.op.toLoc)).app z).symm
      have ofObj_map : ∀ {A T : Scheme.{u}} (g : A ⟶ T)
          (z : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) (a : A),
          StackPoints.ofObj ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z) a =
            StackPoints.ofObj z (g a) := by
        intro A T g z a
        apply Quot.sound
        refine ⟨Spec (A.residueField a), ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map (g.residueFieldMap a), ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
          mapComp _ _ _ ≪≫
          eqToIso (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
          (mapComp _ _ _).symm
      have discIso : ∀ {A : Scheme.{u}}
          {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op A⟩},
          pt (yoneda.obj U) M = pt (yoneda.obj U) N → (M ≅ N) := fun h =>
        ⟨homOfEq (yoneda.obj U) h, homOfEq (yoneda.obj U) h.symm, Subsingleton.elim _ _,
          Subsingleton.elim _ _⟩
      have pnat : ∀ {A : Scheme.{u}} (g : A ⟶ U),
          (q.app ⟨op A⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (A ⟶ U)) from ⟨⟨g⟩⟩) ≅
            (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((q.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
        fun g => (q.app _).toFunctor.mapIso (discIso (by exact Category.comp_id g)) ≪≫
          (Cat.Hom.toNatIso (q.naturality g.op.toLoc)).app _
      have hιapp : ∀ {A : Scheme.{u}} (x : Ro.space.obj (op A)),
          eo.hom.app (op A) x ≫ ι = Ro.toBase.app (op A) x := by
        intro A x
        rw [show eo.hom.app (op A) x ≫ ι = (yoneda.map ι).app (op A) (eo.hom.app (op A) x) from rfl,
          Functor.map_preimage]
        simp
      ext s
      constructor
      · rintro ⟨ξ, hξ⟩
        let c := U.fromSpecResidueField s
        let b : Scheme.{u}ᵒᵖ := op (Spec (U.residueField s))
        let wObj : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (U.residueField s))⟩ :=
          (W.W.toStack.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
        obtain ⟨x, ⟨hx⟩⟩ := hlift (U.residueField s) wObj ⟨ξ, hξ⟩
        let P : CategoricalPullback (jBir.app ⟨b⟩).toFunctor
            (q.app ⟨b⟩).toFunctor :=
          ⟨x, (show ULift.{u + 1} (Discrete (Spec (U.residueField s) ⟶ U)) from ⟨⟨c⟩⟩),
            hx ≪≫ (pnat c).symm⟩
        have := Ro.isEquivalence b
        let r0 := (Ro.equiv b).objPreimage P
        have hr : Ro.toBase.app b r0.down.as = c :=
          hom_eq (yoneda.obj U) ((Ro.equiv b).objObjPreimageIso P).hom.snd
        let g : Spec (U.residueField s) ⟶ V₀ := eo.hom.app b r0.down.as
        refine ⟨g (IsLocalRing.closedPoint _), ?_⟩
        have hc : g ≫ ι = c := (hιapp _).trans hr
        rw [show ι (g (IsLocalRing.closedPoint _)) = (g ≫ ι) (IsLocalRing.closedPoint _) from rfl, hc]
        exact Scheme.fromSpecResidueField_apply _ _
      · rintro ⟨v, rfl⟩
        let b : Scheme.{u}ᵒᵖ := op V₀
        let r0 : Ro.space.obj b := eo.inv.app b (𝟙 V₀)
        let P := Ro.objOf r0
        have hsnd : pt (yoneda.obj U) P.snd = pt (yoneda.obj U)
            (show (schemeStack U).toSchPseudofunctor.obj ⟨op V₀⟩ from
              (show ULift.{u + 1} (Discrete (V₀ ⟶ U)) from ⟨⟨ι⟩⟩)) := by
          have h2 : eo.hom.app b r0 = 𝟙 V₀ := by
            simp only [r0]
            rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
            rfl
          have := hιapp r0
          rw [h2, Category.id_comp] at this
          exact this.symm
        refine ⟨StackPoints.ofObj (X := ν.birationalOpen.X) P.fst v, ?_⟩
        rw [hgen V₀ P.fst v,
          ofObj_iso (P.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso (discIso hsnd) ≪≫ pnat ι) v,
          ofObj_map]
        rfl
    -- 3. `O` is dense in `U`
    have hDenseO : Dense (O : Set U) := by
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      have hq_open : IsOpenMap (StackPoints.ofScheme q) :=
        etaleAtlas_isOpenMap q (representableFlatLfp q hq)
      rw [dense_iff_inter_open]
      intro A hA hAne
      obtain ⟨_, ⟨a, haA, haEq⟩, ⟨v, hvEq⟩⟩ :=
        hf_dense.inter_open_nonempty _ (hq_open A hA) (hAne.image _)
      have haO : a ∈ Set.range ι := by
        rw [← hkey]
        exact ⟨v, hvEq.trans haEq.symm⟩
      exact ⟨a, haA, haO⟩
    -- 4. `fV ⁻¹ᵁ O` is dense in `V`
    have hDensePre : Dense (fV ⁻¹ᵁ O : Set V) := by
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology ν.source.X
      obtain ⟨g_ν, hg_cont, hg_pt⟩ := points_map_continuous nuMap
      -- Show `g_ν (StackPoints.ofScheme qV v) = StackPoints.ofScheme q (fV v)`
      have hgqV : ∀ v : V, g_ν (StackPoints.ofScheme qV v) = StackPoints.ofScheme q (fV v) := by
        intro v
        change g_ν (dmFiniteTypeProperStacks.pointOfScheme ν.source.X V qV v) =
          StackPoints.ofScheme q (fV v)
        rw [hg_pt V qV v]
        let cV := R.objOf (eV.hom.app (op V) (𝟙 V))
        have hcV_snd : pt (yoneda.obj U) cV.snd = fV := by
          have h1 := congrFun (congrArg (fun η => η.app (op V)) hfV.symm) (𝟙 V)
          exact h1.trans (Category.id_comp fV)
        have hIsoV : ((qV.vcomp nuMap).app ⟨op V⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩) ≅
            (W.W.toStack.toSchPseudofunctor.map fV.op.toLoc).toFunctor.obj
              ((q.app ⟨op U⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
          have hdisc : cV.snd ≅
              (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨fV⟩⟩) :=
            ⟨homOfEq (yoneda.obj U) hcV_snd, homOfEq (yoneda.obj U) hcV_snd.symm,
              Discrete.hom_eq, Discrete.hom_eq⟩
          have hnat : (q.app ⟨op V⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨fV⟩⟩) ≅
              (W.W.toStack.toSchPseudofunctor.map fV.op.toLoc).toFunctor.obj
                ((q.app ⟨op U⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
            (q.app _).toFunctor.mapIso
              (eqToIso (congrArg (fun r => (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ U))))
                (Category.comp_id fV).symm)) ≪≫
              (Cat.Hom.toNatIso (q.naturality fV.op.toLoc)).app
                (show (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ from ⟨⟨𝟙 U⟩⟩)
          exact cV.iso ≪≫ (q.app ⟨op V⟩).toFunctor.mapIso hdisc ≪≫ hnat
        apply Quot.sound
        refine ⟨Spec (V.residueField v), ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map (fV.residueFieldMap v), ⟨?_⟩⟩
        let G := W.W.toStack.toSchPseudofunctor
        have hSpecComm : fV.op.toLoc ≫ (V.fromSpecResidueField v).op.toLoc =
            (U.fromSpecResidueField (fV v)).op.toLoc ≫ (Spec.map (fV.residueFieldMap v)).op.toLoc := by
          change Quiver.Hom.toLoc (V.fromSpecResidueField v ≫ fV).op =
            Quiver.Hom.toLoc (Spec.map (fV.residueFieldMap v) ≫ U.fromSpecResidueField (fV v)).op
          rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        exact (Cat.Hom.toNatIso (G.mapId _)).app _ ≪≫
          (G.map (V.fromSpecResidueField v).op.toLoc).toFunctor.mapIso hIsoV ≪≫
          ((Cat.Hom.toNatIso (G.mapComp fV.op.toLoc (V.fromSpecResidueField v).op.toLoc)).app _).symm ≪≫
          eqToIso (congrArg (fun m => (G.map m).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ from
                (⟨⟨𝟙 U⟩⟩ : ULift.{u + 1} (Discrete (U ⟶ U)))))) hSpecComm) ≪≫
          (Cat.Hom.toNatIso (G.mapComp (U.fromSpecResidueField (fV v)).op.toLoc
            (Spec.map (fV.residueFieldMap v)).op.toLoc)).app _
      -- `g_ν ⁻¹' Set.range f_dense` is open and nonempty in `|ν.source.X|`
      have hOpenRange : IsOpen (Set.range f_dense) :=
        representableOpenImmersion_points_range_isOpen jBir
          ν.birationalOpenImmersion.2.2.2.2.2.2 f_dense hf_pt
      have hOpenPre : IsOpen (g_ν ⁻¹' Set.range f_dense) :=
        hOpenRange.preimage hg_cont
      have hPreNe : (g_ν ⁻¹' Set.range f_dense).Nonempty := by
        have hWne : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible.toNonempty
        obtain ⟨wpt⟩ := hWne
        obtain ⟨_, -, ⟨vpt, rfl⟩⟩ := hf_dense.inter_open_nonempty Set.univ isOpen_univ ⟨wpt, trivial⟩
        induction vpt using Quot.ind with
        | _ a =>
        let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuMap jBir).app ⟨op a.S⟩).toFunctor
        have : Snd.IsEquivalence :=
          (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
            ν.birationalProjectionEquivalence a.S
        let c := Snd.objPreimage a.x
        have hcIso : c.snd ≅ a.x := Snd.objObjPreimageIso a.x
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, c.fst⟩, Quot.mk _ a, ?_⟩
        have hgen1 := points_map_ofObj jBir f_dense hf_pt
        have hgen2 := points_map_ofObj nuMap g_ν hg_pt
        have hEqPt : ∀ (S : Scheme.{u}) (hS : IsSpecOfField S)
            (x : ν.birationalOpen.X.toSchPseudofunctor.obj ⟨op S⟩)
            (s : ν.source.X.toSchPseudofunctor.obj ⟨op S⟩),
            Nonempty ((nuMap.app ⟨op S⟩).toFunctor.obj s ≅
              (jBir.app ⟨op S⟩).toFunctor.obj x) →
            g_ν (Quot.mk _ ⟨S, hS, s⟩) = f_dense (Quot.mk _ ⟨S, hS, x⟩) := by
          intro S hS x s ⟨hiso⟩
          obtain ⟨L, hL, ⟨eL⟩⟩ := hS
          let _ : Field L := hL.toField
          let ptS : S := eL.inv (IsLocalRing.closedPoint L)
          have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
              (z : Z.toSchPseudofunctor.obj ⟨op S⟩),
              StackPoints.ofObj z ptS = Quot.mk _ ⟨S, ⟨L, hL, ⟨eL⟩⟩, z⟩ := by
            intro Z z
            apply Quot.sound
            refine ⟨Spec (S.residueField ptS),
              ⟨S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              𝟙 _, S.fromSpecResidueField ptS, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
          erw [← hptS_eq s, ← hptS_eq x, hgen1, hgen2]
          apply Quot.sound
          exact ⟨Spec (S.residueField ptS),
            ⟨S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, 𝟙 _, ⟨(W.W.toStack.toSchPseudofunctor.map
              (𝟙 (Spec (S.residueField ptS))).op.toLoc).toFunctor.mapIso
              ((W.W.toStack.toSchPseudofunctor.map
                (S.fromSpecResidueField ptS).op.toLoc).toFunctor.mapIso hiso)⟩⟩
        exact (hEqPt a.S a.isSpecOfField a.x c.fst
          ⟨c.iso ≪≫ (jBir.app ⟨op a.S⟩).toFunctor.mapIso hcIso⟩).symm
      -- `|ν.source.X|` is preirreducible since `ν.sourceWhole.W.val = ⊤`
      have hPreIrred : PreirreducibleSpace (dmFiniteTypeProperStacks.points ν.source.X) := by
        let incWhole : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
        obtain ⟨h_inc, h_inc_cont, h_inc_pt⟩ := points_map_continuous incWhole
        have hSurj : Function.Surjective h_inc := by
          refine Quot.ind fun a => ?_
          have hmem : ν.sourceWhole.W.objects.prop ⟨op a.S⟩ a.x := by
            rw [ν.source_is_whole]; trivial
          let aW : ν.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op a.S⟩ := ⟨a.x, hmem⟩
          refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, aW⟩, ?_⟩
          obtain ⟨L, hL, ⟨eL⟩⟩ := a.isSpecOfField
          let _ : Field L := hL.toField
          let ptS : a.S := eL.inv (IsLocalRing.closedPoint L)
          have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
              (z : Z.toSchPseudofunctor.obj ⟨op a.S⟩),
              StackPoints.ofObj z ptS = Quot.mk _ ⟨a.S, a.isSpecOfField, z⟩ := by
            intro Z z
            apply Quot.sound
            refine ⟨Spec (a.S.residueField ptS),
              ⟨a.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              𝟙 _, a.S.fromSpecResidueField ptS, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
          rw [← hptS_eq (Z := ν.sourceWhole.W.toStack) aW,
            points_map_ofObj incWhole h_inc h_inc_pt]
          exact hptS_eq (Z := ν.source.X) a.x
        let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
        have : IrreducibleSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
          ν.sourceWhole.irreducible
        exact ⟨by
          rw [← hSurj.range_eq, ← Set.image_univ]
          exact IsPreirreducible.image PreirreducibleSpace.isPreirreducible_univ
            h_inc h_inc_cont.continuousOn⟩
      -- Intersect the image of any nonempty open `A ⊆ V` with `g_ν ⁻¹' Set.range f_dense`
      have hqV_open : IsOpenMap (StackPoints.ofScheme qV) :=
        etaleAtlas_isOpenMap qV (representableFlatLfp qV hqV_et)
      rw [dense_iff_inter_open]
      intro A hA hAne
      have hImgNe : (Set.univ ∩ (StackPoints.ofScheme qV '' A)).Nonempty := by
        rw [Set.univ_inter]
        exact hAne.image (StackPoints.ofScheme qV)
      have hPreNe' : (Set.univ ∩ (g_ν ⁻¹' Set.range f_dense)).Nonempty := by
        rw [Set.univ_inter]
        exact hPreNe
      obtain ⟨wPt, -, ⟨a, haA, haEq⟩, haPre⟩ :=
        hPreIrred.isPreirreducible_univ (StackPoints.ofScheme qV '' A)
          (g_ν ⁻¹' Set.range f_dense) (hqV_open A hA) hOpenPre hImgNe hPreNe'
      have haO : fV a ∈ O := by
        change fV a ∈ Set.range ι
        rw [← hkey]
        show StackPoints.ofScheme q (fV a) ∈ Set.range f_dense
        rw [← hgqV a]
        change g_ν (StackPoints.ofScheme qV a) ∈ Set.range f_dense
        rw [haEq]
        exact haPre
      exact ⟨a, haA, haO⟩
    -- 5. `fV ∣_ O` is an isomorphism (via Yoneda + `ν.birationalProjectionEquivalence`)
    have hIsoO : IsIso (fV ∣_ O) := by
      have hIsoYon : IsIso (yoneda.map (fV ∣_ O)) := by
        have : ∀ b : Scheme.{u}ᵒᵖ, IsIso ((yoneda.map (fV ∣_ O)).app b) := by
          intro b
          rw [isIso_iff_bijective]
          have hLiftO : ∀ (s : b.unop ⟶ O.toScheme),
              ∃ s₀ : b.unop ⟶ V₀, s₀ ≫ ι = s ≫ O.ι := by
            intro s
            refine ⟨IsOpenImmersion.lift ι (s ≫ O.ι) (by
              rintro _ ⟨x, rfl⟩
              exact (s x).2), IsOpenImmersion.lift_fac _ _ _⟩
          have hToBase_V : ∀ (t : b.unop ⟶ V),
              R.toBase.app b (eV.hom.app b t) = t ≫ fV := by
            intro t
            have h1 := congrFun (congrArg (fun η => η.app b) hfV) t
            simpa using h1.symm
          have hToBase_O : ∀ (s₀ : b.unop ⟶ V₀),
              Ro.toBase.app b (eo.inv.app b s₀) = s₀ ≫ ι := by
            intro s₀
            have h1 : (eo.inv ≫ Ro.toBase).app b s₀ = (yoneda.map ι).app b s₀ :=
              congrFun (congrArg (fun η => η.app b)
                (yoneda.map_preimage (eo.inv ≫ Ro.toBase)).symm) s₀
            simpa using h1
          constructor
          · -- Injective
            intro (t₁ : b.unop ⟶ (fV ⁻¹ᵁ O).toScheme) (t₂ : b.unop ⟶ (fV ⁻¹ᵁ O).toScheme) ht
            let s : b.unop ⟶ O.toScheme := t₁ ≫ (fV ∣_ O)
            obtain ⟨s₀, hs₀⟩ := hLiftO s
            let vObj := Ro.objOf (eo.inv.app b s₀)
            have hvSnd : pt (yoneda.obj U) vObj.snd = s ≫ O.ι :=
              (hToBase_O s₀).trans hs₀
            let p₁ := R.objOf (eV.hom.app b (t₁ ≫ (fV ⁻¹ᵁ O).ι))
            let p₂ := R.objOf (eV.hom.app b (t₂ ≫ (fV ⁻¹ᵁ O).ι))
            have hp₁Snd : pt (yoneda.obj U) p₁.snd = s ≫ O.ι := by
              change R.toBase.app b (eV.hom.app b (t₁ ≫ (fV ⁻¹ᵁ O).ι)) = s ≫ O.ι
              rw [hToBase_V, Category.assoc, ← morphismRestrict_ι]
              rfl
            have hp₂Snd : pt (yoneda.obj U) p₂.snd = s ≫ O.ι := by
              change R.toBase.app b (eV.hom.app b (t₂ ≫ (fV ⁻¹ᵁ O).ι)) = s ≫ O.ι
              rw [hToBase_V, Category.assoc, ← morphismRestrict_ι, ← Category.assoc]
              exact congrArg (· ≫ O.ι) ht.symm
            have hSndIso₁ : p₁.snd ≅ vObj.snd :=
              ⟨homOfEq (yoneda.obj U) (hp₁Snd.trans hvSnd.symm),
               homOfEq (yoneda.obj U) (hvSnd.trans hp₁Snd.symm),
               Discrete.hom_eq, Discrete.hom_eq⟩
            have hSndIso₂ : p₂.snd ≅ vObj.snd :=
              ⟨homOfEq (yoneda.obj U) (hp₂Snd.trans hvSnd.symm),
               homOfEq (yoneda.obj U) (hvSnd.trans hp₂Snd.symm),
               Discrete.hom_eq, Discrete.hom_eq⟩
            let c₁ : CategoricalPullback (nuMap.app ⟨b⟩).toFunctor (jBir.app ⟨b⟩).toFunctor :=
              ⟨p₁.fst, vObj.fst, p₁.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso hSndIso₁ ≪≫ vObj.iso.symm⟩
            let c₂ : CategoricalPullback (nuMap.app ⟨b⟩).toFunctor (jBir.app ⟨b⟩).toFunctor :=
              ⟨p₂.fst, vObj.fst, p₂.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso hSndIso₂ ≪≫ vObj.iso.symm⟩
            let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuMap jBir).app ⟨b⟩).toFunctor
            have : Snd.IsEquivalence :=
              (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
                ν.birationalProjectionEquivalence b.unop
            let γIso : c₁ ≅ c₂ := Snd.preimageIso (Iso.refl vObj.fst)
            have hγSnd : γIso.hom.snd = 𝟙 vObj.fst := by
              change Snd.map γIso.hom = (Iso.refl vObj.fst).hom
              exact Snd.map_preimage _
            have hγW : (nuMap.app ⟨b⟩).toFunctor.map γIso.hom.fst ≫ c₂.iso.hom = c₁.iso.hom := by
              have hw := γIso.hom.w
              rw [hγSnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
              exact hw
            have hpIso : p₁ ≅ p₂ := CategoricalPullback.mkIso
              ((CategoricalPullback.π₁ (nuMap.app ⟨b⟩).toFunctor (jBir.app ⟨b⟩).toFunctor).mapIso γIso)
              (hSndIso₁ ≪≫ hSndIso₂.symm) (by
                change (nuMap.app ⟨b⟩).toFunctor.map γIso.hom.fst ≫ p₂.iso.hom =
                  p₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (hSndIso₁.hom ≫ hSndIso₂.inv)
                apply (cancel_mono ((q.app ⟨b⟩).toFunctor.map hSndIso₂.hom)).1
                have hR : (p₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (hSndIso₁.hom ≫ hSndIso₂.inv)) ≫
                    (q.app ⟨b⟩).toFunctor.map hSndIso₂.hom =
                    p₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map hSndIso₁.hom := by
                  erw [Category.assoc, ← (q.app ⟨b⟩).toFunctor.map_comp, Category.assoc,
                    Iso.inv_hom_id, Category.comp_id]
                erw [hR]
                apply (cancel_mono vObj.iso.inv).1
                dsimp only [c₁, c₂, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom] at hγW
                erw [Category.assoc, Category.assoc, Category.assoc]
                exact hγW)
            have hptEq : eV.hom.app b (t₁ ≫ (fV ⁻¹ᵁ O).ι) = eV.hom.app b (t₂ ≫ (fV ⁻¹ᵁ O).ι) := by
              have := R.pointOf_eq_iff.2 ⟨hpIso⟩
              rwa [R.pointOf_objOf, R.pointOf_objOf] at this
            have hcompEq : t₁ ≫ (fV ⁻¹ᵁ O).ι = t₂ ≫ (fV ⁻¹ᵁ O).ι :=
              (ConcreteCategory.bijective_of_isIso (eV.hom.app b)).1 hptEq
            exact (cancel_mono (fV ⁻¹ᵁ O).ι).1 hcompEq
          · -- Surjective
            intro (s : b.unop ⟶ O.toScheme)
            obtain ⟨s₀, hs₀⟩ := hLiftO s
            let vObj := Ro.objOf (eo.inv.app b s₀)
            have hvSnd : pt (yoneda.obj U) vObj.snd = s ≫ O.ι :=
              (hToBase_O s₀).trans hs₀
            let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuMap jBir).app ⟨b⟩).toFunctor
            have : Snd.IsEquivalence :=
              (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
                ν.birationalProjectionEquivalence b.unop
            let c := Snd.objPreimage vObj.fst
            let hcIso : c.snd ≅ vObj.fst := Snd.objObjPreimageIso vObj.fst
            let pObj : CategoricalPullback (nuMap.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
              ⟨c.fst, vObj.snd,
                c.iso ≪≫ (jBir.app ⟨b⟩).toFunctor.mapIso hcIso ≪≫ vObj.iso⟩
            let tV : b.unop ⟶ V := eV.inv.app b (R.pointOf pObj)
            have htVfV : tV ≫ fV = s ≫ O.ι := by
              rw [← hToBase_V tV]
              have hinv : eV.hom.app b tV = R.pointOf pObj := by
                simp only [tV]
                rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
                rfl
              rw [hinv]
              obtain ⟨ep⟩ := R.pointOf_eq_iff.1 (R.pointOf_objOf (R.pointOf pObj))
              exact (hom_eq (yoneda.obj U) ep.hom.snd).trans hvSnd
            have htV_mem : Set.range tV ⊆ Set.range (fV ⁻¹ᵁ O).ι := by
              rintro _ ⟨x, rfl⟩
              have hx : fV (tV x) = O.ι (s x) := by
                rw [← Scheme.Hom.comp_apply, htVfV, Scheme.Hom.comp_apply]
              exact ⟨⟨tV x, by show fV (tV x) ∈ O; rw [hx]; exact (s x).2⟩, rfl⟩
            let t : b.unop ⟶ (fV ⁻¹ᵁ O).toScheme :=
              IsOpenImmersion.lift (fV ⁻¹ᵁ O).ι tV htV_mem
            have ht_ι : t ≫ (fV ⁻¹ᵁ O).ι = tV := IsOpenImmersion.lift_fac _ _ _
            refine ⟨t, ?_⟩
            change t ≫ (fV ∣_ O) = s
            apply (cancel_mono O.ι).1
            rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, ht_ι, htVfV]
        exact NatIso.isIso_of_isIso_app _
      exact isIso_of_fully_faithful yoneda (fV ∣_ O)
    exact ⟨hNormV, O, hDenseO, hDensePre, hIsoO⟩
  obtain ⟨hNorm₁, O₁, hDenseO₁, hDensePre₁, hIsoO₁⟩ :=
    hNormOpen M₁ R₁ U₁ e₁ f₁ (yoneda.map_preimage _)
  obtain ⟨hNorm₂, O₂, hDenseO₂, hDensePre₂, hIsoO₂⟩ :=
    hNormOpen M₂ R₂ U₂ e₂ f₂ (yoneda.map_preimage _)
  let W₀ : U.Opens := O₁ ⊓ O₂
  have hDenseW₀ : Dense (W₀ : Set U) := by
    have : (W₀ : Set U) = (O₁ : Set U) ∩ (O₂ : Set U) := rfl
    rw [this]
    exact hDenseO₁.inter_of_isOpen_left hDenseO₂ O₁.isOpen
  have hSubDense : ∀ {V : Scheme.{u}} (fV : V ⟶ U) (O : U.Opens)
      (_hDensePre : Dense (fV ⁻¹ᵁ O : Set V)) (_hIsoO : IsIso (fV ∣_ O))
      (hW₀le : W₀ ≤ O),
      Dense (fV ⁻¹ᵁ W₀ : Set V) ∧ IsIso (fV ∣_ W₀) := by
    intro V fV O hDensePre hIsoO hW₀le
    let inc : W₀.toScheme ⟶ O.toScheme := U.homOfLE hW₀le
    have hinc_ι : inc ≫ O.ι = W₀.ι := U.homOfLE_ι hW₀le
    let invMap : W₀.toScheme ⟶ (fV ⁻¹ᵁ O).toScheme := inc ≫ inv (fV ∣_ O)
    have hinvMap_fV : invMap ≫ (fV ⁻¹ᵁ O).ι ≫ fV = W₀.ι := by
      dsimp [invMap]
      rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hinc_ι]
    let g : W₀.toScheme ⟶ (fV ⁻¹ᵁ W₀).toScheme :=
      IsOpenImmersion.lift (fV ⁻¹ᵁ W₀).ι (invMap ≫ (fV ⁻¹ᵁ O).ι) (by
        rintro _ ⟨x, rfl⟩
        have hx : fV ((invMap ≫ (fV ⁻¹ᵁ O).ι) x) = W₀.ι x := by
          rw [← Scheme.Hom.comp_apply, Category.assoc, hinvMap_fV]
        exact ⟨⟨(invMap ≫ (fV ⁻¹ᵁ O).ι) x, by show fV _ ∈ W₀; rw [hx]; exact x.2⟩, rfl⟩)
    have hg_ι : g ≫ (fV ⁻¹ᵁ W₀).ι = invMap ≫ (fV ⁻¹ᵁ O).ι := IsOpenImmersion.lift_fac _ _ _
    have hIsoW₀ : IsIso (fV ∣_ W₀) := by
      refine ⟨⟨g, ?_, ?_⟩⟩
      · apply (cancel_mono (fV ⁻¹ᵁ W₀).ι).1
        rw [Category.id_comp, Category.assoc, hg_ι]
        have hpreLe : fV ⁻¹ᵁ W₀ ≤ fV ⁻¹ᵁ O := fun _ hx => hW₀le hx
        have hLift_inc : (fV ∣_ W₀) ≫ inc =
            V.homOfLE hpreLe ≫ (fV ∣_ O) := by
          apply (cancel_mono O.ι).1
          rw [Category.assoc, hinc_ι, morphismRestrict_ι, Category.assoc, morphismRestrict_ι,
            ← Category.assoc, V.homOfLE_ι]
        have h1 : ((fV ∣_ W₀) ≫ invMap) ≫ (fV ⁻¹ᵁ O).ι = (fV ⁻¹ᵁ W₀).ι := by
          dsimp [invMap]
          rw [← Category.assoc, hLift_inc, Category.assoc, Category.assoc,
            IsIso.hom_inv_id_assoc, V.homOfLE_ι]
        simpa [Category.assoc] using h1
      · apply (cancel_mono W₀.ι).1
        rw [Category.id_comp, Category.assoc, morphismRestrict_ι, ← Category.assoc, hg_ι,
          Category.assoc, hinvMap_fV]
    have hDenseW₀V : Dense (fV ⁻¹ᵁ W₀ : Set V) := by
      rw [dense_iff_inter_open]
      intro A hA hAne
      obtain ⟨x, hxA, hxO⟩ := hDensePre.inter_open_nonempty A hA hAne
      let A₀ : Set (fV ⁻¹ᵁ O).toScheme := (fV ⁻¹ᵁ O).ι ⁻¹' A
      have hA₀_open : IsOpen A₀ := hA.preimage (fV ⁻¹ᵁ O).ι.continuous
      have hA₀_ne : A₀.Nonempty := ⟨⟨x, hxO⟩, hxA⟩
      let B₀ : Set O.toScheme := inv (fV ∣_ O) ⁻¹' A₀
      have hB₀_open : IsOpen B₀ := hA₀_open.preimage (inv (fV ∣_ O)).continuous
      have hB₀_ne : B₀.Nonempty := by
        refine ⟨(fV ∣_ O) ⟨x, hxO⟩, ?_⟩
        show inv (fV ∣_ O) ((fV ∣_ O) ⟨x, hxO⟩) ∈ A₀
        have : inv (fV ∣_ O) ((fV ∣_ O) ⟨x, hxO⟩) = ⟨x, hxO⟩ :=
          Scheme.hom_inv_apply (asIso (fV ∣_ O)) ⟨x, hxO⟩
        rw [this]
        exact hxA
      let BU : Set U := O.ι '' B₀
      have hBU_open : IsOpen BU := O.isOpenEmbedding.isOpenMap B₀ hB₀_open
      obtain ⟨u, ⟨y, hyB₀, rfl⟩, huW₀⟩ := hDenseW₀.inter_open_nonempty BU hBU_open (hB₀_ne.image _)
      let z : (fV ⁻¹ᵁ O).toScheme := inv (fV ∣_ O) y
      refine ⟨(fV ⁻¹ᵁ O).ι z, hyB₀, ?_⟩
      show fV ((fV ⁻¹ᵁ O).ι z) ∈ W₀
      have hfz : fV ((fV ⁻¹ᵁ O).ι z) = O.ι y := by
        rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
        change O.ι ((asIso (fV ∣_ O)).hom ((asIso (fV ∣_ O)).inv y)) = O.ι y
        rw [Scheme.inv_hom_apply (asIso (fV ∣_ O)) y]
      rw [hfz]
      exact huW₀
    exact ⟨hDenseW₀V, hIsoW₀⟩
  obtain ⟨hDenseW₁, hIsoW₁⟩ := hSubDense f₁ O₁ hDensePre₁ hIsoO₁ inf_le_left
  obtain ⟨hDenseW₂, hIsoW₂⟩ := hSubDense f₂ O₂ hDensePre₂ hIsoO₂ inf_le_right
  obtain ⟨eSch, heSch, hUniqSch⟩ :=
    scheme_normalization_unique f₁ f₂ W₀ hDenseW₁ hDenseW₂
  let e : R₁.space ≅ R₂.space := e₁.symm ≪≫ yoneda.mapIso eSch ≪≫ e₂
  refine ⟨e, ?_, ?_⟩
  · rw [← cancel_epi e₁.hom]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    have h2 : e₂.hom ≫ R₂.toBase = yoneda.map f₂ := (yoneda.map_preimage _).symm
    have h1 : e₁.hom ≫ R₁.toBase = yoneda.map f₁ := (yoneda.map_preimage _).symm
    rw [h2, h1]
    simp only [Functor.mapIso_hom, ← Functor.map_comp, heSch]
  · intro g hg
    let gSch : U₁ ⟶ U₂ := yoneda.preimage (e₁.hom ≫ g ≫ e₂.inv)
    have hgSch : gSch ≫ f₂ = f₁ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      have h2 : yoneda.map f₂ = e₂.hom ≫ R₂.toBase := yoneda.map_preimage _
      have h1 : yoneda.map f₁ = e₁.hom ≫ R₁.toBase := yoneda.map_preimage _
      rw [h2, h1, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hg]
    have hEq : gSch = eSch.hom := hUniqSch gSch hgSch
    rw [← cancel_epi e₁.hom, ← cancel_mono e₂.inv]
    have : e₁.hom ≫ g ≫ e₂.inv = yoneda.map gSch := (yoneda.map_preimage _).symm
    rw [Category.assoc, this, hEq]
    simp [e]

private lemma normalization_faithful {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (M : normalizationDatum X W) (V : Scheme.{u})
    {s₁ s₂ : M.source.X.toSchPseudofunctor.obj ⟨op V⟩} (γ₁ γ₂ : s₁ ⟶ s₂)
    (h : ((nuMap X W M).app ⟨op V⟩).toFunctor.map γ₁ =
      ((nuMap X W M).app ⟨op V⟩).toFunctor.map γ₂) : γ₁ = γ₂ := by
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M).app ⟨op V⟩).toFunctor.obj s₂)
  obtain ⟨Rw0, -⟩ := M.finite.2.2 V w
  let Rw : SpaceRep (nuMap X W M) w := Rw0
  let c : CategoricalPullback ((nuMap X W M).app ⟨op V⟩).toFunctor (w.app ⟨op V⟩).toFunctor :=
    ⟨s₂, (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩),
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
  exact Rw.map_injective_of_groupoid M.source.X.isGroupoid c γ₁ γ₂ h

private lemma atlas_cover {B : Scheme.{u}}
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hq_surj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (V : Scheme.{u})
    (w : (schemeStack V).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor) :
    ∃ (V' : Scheme.{u}) (π : V' ⟶ V) (_ : Etale π) (_ : Surjective π) (a : V' ⟶ U),
      Nonempty ((w.app ⟨op V'⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V' ⟶ V)) from ⟨⟨π⟩⟩) ≅
        (q.app ⟨op V'⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V' ⟶ U)) from ⟨⟨a⟩⟩)) := by
  obtain ⟨Re, πe, hπe_et⟩ := hq_et.2.2 V w
  obtain ⟨Rs, πs, hπs_surj⟩ := hq_surj.2.2 V w
  obtain ⟨isoES, hisoES⟩ := space_representation_iso_over_base Re Rs
  let V' : Scheme.{u} := πe.U
  let π : V' ⟶ V := yoneda.preimage (πe.a ≫ Re.toBase)
  have hπ_et : Etale π := hπe_et
  let fs : πs.U ⟶ V := yoneda.preimage (πs.a ≫ Rs.toBase)
  have hfs_surj : Surjective fs := hπs_surj
  have hπ_surj : Surjective π := by
    let τ : yoneda.obj πs.U ⟶ Re.space := πs.a ≫ isoES.inv
    let hr := πe.isEtaleAtlas.relativelyRepresentable
    let p₁ : hr.pullback τ ⟶ V' := hr.fst' τ
    let p₂ : hr.pullback τ ⟶ πs.U := hr.snd τ
    have hp₂_surj : Surjective p₂ := πe.isEtaleAtlas.surjective_snd τ
    have hpEq : p₁ ≫ π = p₂ ≫ fs := by
      apply yoneda.map_injective
      dsimp only [p₁, p₂, π, fs]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        yoneda.map_preimage, yoneda.map_preimage, ← Category.assoc]
      rw [hr.w τ, Category.assoc]
      dsimp [τ]
      rw [Category.assoc, ← hisoES, Iso.inv_hom_id_assoc, yoneda.map_preimage]
    refine ⟨fun v => ?_⟩
    obtain ⟨u, hu⟩ := hfs_surj.surj v
    obtain ⟨z, hz⟩ := hp₂_surj.surj u
    refine ⟨p₁ z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hpEq, Scheme.Hom.comp_apply, hz, hu]
  let c0 := Re.objOf (πe.a.app (op V') (𝟙 V'))
  let a : V' ⟶ U := pt (yoneda.obj U) c0.fst
  have hc0_snd : pt (yoneda.obj V) c0.snd = π := by
    change Re.toBase.app (op V') (πe.a.app (op V') (𝟙 V')) = π
    have h1 : (πe.a ≫ Re.toBase).app (op V') (𝟙 V') = (yoneda.map π).app (op V') (𝟙 V') :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (yoneda.map_preimage (πe.a ≫ Re.toBase)).symm (op V')) (𝟙 V')
    exact h1.trans (Category.id_comp π)
  refine ⟨V', π, hπ_et, hπ_surj, a, ⟨?_⟩⟩
  exact (w.app ⟨op V'⟩).toFunctor.mapIso
    (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V'⟩ from ⟨⟨π⟩⟩)) hc0_snd.symm) ≪≫
    c0.iso.symm ≪≫ (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (x := c0.fst) (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from ⟨⟨a⟩⟩)) rfl)

private lemma scheme_hom_etale_rep {R' U : Scheme.{u}} (pr₂ : R' ⟶ U) [hpr₂_et : Etale pr₂] :
    IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.schemeStackMap pr₂) :=
  HodgeAtoms.Stack.schemeMap_isRepresentableWith pr₂ hpr₂_et

private lemma phi_snd_eq {F₁ F₂ G : SchPseudofunctor.{u}}
    {f₁ : F₁.StrongTrans G} {f₂ : F₂.StrongTrans G}
    {U : Scheme.{u}}
    (q : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    {R₁ : SpaceRep f₁ q} {R₂ : SpaceRep f₂ q}
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor) :
    pt (yoneda.obj U) (T := b.unop) (R₂.objOf (φ.app b (R₁.pointOf c))).snd =
      pt (yoneda.obj U) (T := b.unop) c.snd := by
  change R₂.toBase.app b (φ.app b (R₁.pointOf c)) = pt (yoneda.obj U) c.snd
  have h1 : R₂.toBase.app b (φ.app b (R₁.pointOf c)) = R₁.toBase.app b (R₁.pointOf c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hφ b) (R₁.pointOf c)
  rw [h1]
  obtain ⟨ec⟩ := R₁.pointOf_eq_iff.1 (R₁.pointOf_objOf (R₁.pointOf c))
  exact hom_eq (yoneda.obj U) ec.hom.snd

private lemma cocycle_hr_base {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} {U : Scheme.{u}}
    {q : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f q) {V : Scheme.{u}} (a : yoneda.obj V ⟶ R.space)
    (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ V) :
    pt (yoneda.obj U) (T := b.unop) (R.objOf (a.app b h)).snd =
      h ≫ yoneda.preimage (a ≫ R.toBase) := by
  change (a ≫ R.toBase).app b h = (yoneda.map (yoneda.preimage (a ≫ R.toBase))).app b h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (yoneda.map_preimage (a ≫ R.toBase)).symm b) h

private lemma cocycle_qR'_nat {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X : StackOver B} {W : IntegralClosedSubstack X}
    {U R' : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (pr₂ : R' ⟶ U) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
    (h : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩) :
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂) :
        StackInGroupoids.Hom (schemeStack R') (schemeStack U)).vcomp q).naturality v.toLoc).hom.toNatTrans.app h =
      (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop (pt (yoneda.obj R') h) pr₂)))).hom ≫
        (q.naturality v.toLoc).hom.toNatTrans.app
          (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨pt (yoneda.obj R') h ≫ pr₂⟩⟩) := by
  let m_pr₂ : StackInGroupoids.Hom (schemeStack R') (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂)
  have h1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app m_pr₂ q v.toLoc h
  refine h1.trans ?_
  congr 1

private noncomputable def cocycle_g2Obj {F₁ F₂ G : SchPseudofunctor.{u}}
    {f₁ : F₁.StrongTrans G} {f₂ : F₂.StrongTrans G}
    {U R' : Scheme.{u}} (q : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (pr₂ : R' ⟶ U)
    (R₁ : SpaceRep f₁ q) (R₂ : SpaceRep f₂ q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (R₁R' : SpaceRep f₁
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q))
    (b : Scheme.{u}ᵒᵖ) (x : R₁R'.space.obj b) :
    CategoricalPullback (f₂.app ⟨b⟩).toFunctor
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q).app ⟨b⟩).toFunctor :=
  let c := R₁R'.objOf x
  let h : b.unop ⟶ R' := pt (yoneda.obj R') c.snd
  let c₁U : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
    ⟨c.fst, (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨h ≫ pr₂⟩⟩), c.iso⟩
  let c₂U := R₂.objOf (φ.app b (R₁.pointOf c₁U))
  ⟨c₂U.fst, c.snd, c₂U.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁U))⟩

private noncomputable def cocycle_g1Obj {F₁ F₂ G : SchPseudofunctor.{u}}
    {f₁ : F₁.StrongTrans G} {f₂ : F₂.StrongTrans G}
    {U R' : Scheme.{u}} (q : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (R_UU : SpaceRep q q) (a : yoneda.obj R' ⟶ R_UU.space)
    (R₁ : SpaceRep f₁ q) (R₂ : SpaceRep f₂ q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (R₁R' : SpaceRep f₁
      ((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (a ≫ R_UU.toBase))) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q))
    (b : Scheme.{u}ᵒᵖ) (x : R₁R'.space.obj b) :
    CategoricalPullback (f₂.app ⟨b⟩).toFunctor
      (((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (a ≫ R_UU.toBase))) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q).app ⟨b⟩).toFunctor :=
  let c := R₁R'.objOf x
  let h : b.unop ⟶ R' := pt (yoneda.obj R') c.snd
  let pr₂ : R' ⟶ U := yoneda.preimage (a ≫ R_UU.toBase)
  let u_h := R_UU.objOf (a.app b h)
  let hbase : pt (yoneda.obj U) (T := b.unop) (R_UU.objOf (a.app b h)).snd = h ≫ pr₂ := by
    change (a ≫ R_UU.toBase).app b h = (yoneda.map pr₂).app b h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (yoneda.map_preimage (a ≫ R_UU.toBase)).symm b) h
  let c₁U : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
    ⟨c.fst, u_h.fst,
      c.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso
        (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩))
          hbase.symm) ≪≫ u_h.iso.symm⟩
  let c₂U := R₂.objOf (φ.app b (R₁.pointOf c₁U))
  ⟨c₂U.fst, c.snd,
    c₂U.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁U)) ≪≫
      u_h.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso
        (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩))
          hbase)⟩

private noncomputable def cocycle_g2 {F₁ F₂ G : SchPseudofunctor.{u}}
    {f₁ : F₁.StrongTrans G} {f₂ : F₂.StrongTrans G}
    {U R' : Scheme.{u}} (q : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (pr₂ : R' ⟶ U)
    (R₁ : SpaceRep f₁ q) (R₂ : SpaceRep f₂ q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (R₁R' : SpaceRep f₁
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q))
    (R₂R' : SpaceRep f₂
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q)) :
    R₁R'.space ⟶ R₂R'.space :=
  let m_pr₂ : (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂)
  let q_R' : (schemeStack R').toSchPseudofunctor.StrongTrans G := m_pr₂.vcomp q
  let hqR'_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (h : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((q_R'.naturality v.toLoc).hom.toNatTrans.app h) =
        (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop (pt (yoneda.obj R') h) pr₂)))).hom ≫
          (q.naturality v.toLoc).hom.toNatTrans.app
            (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨pt (yoneda.obj R') h ≫ pr₂⟩⟩) :=
    fun v h => (Pseudofunctor.StrongTrans.comp_naturality_hom_app m_pr₂ q v.toLoc h).trans (by congr 1)
  let g₂Obj := cocycle_g2Obj q pr₂ R₁ R₂ φ hφ R₁R'
  { app := fun b => TypeCat.ofHom fun x => R₂R'.pointOf (g₂Obj b x)
    naturality := by
      intro b b' v
      ext x
      change R₂R'.pointOf (g₂Obj b' (R₁R'.space.map v x)) =
        R₂R'.space.map v (R₂R'.pointOf (g₂Obj b x))
      rw [← R₂R'.pointOf_restrict v (g₂Obj b x)]
      erw [R₂R'.pointOf_eq_iff]
      let c := R₁R'.objOf x
      let c' := R₁R'.objOf (R₁R'.space.map v x)
      let ic : c' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ q_R' v).obj c :=
        ((R₁R'.naturality v).app (show ULift.{u + 1} (Discrete (R₁R'.space.obj b)) from ⟨⟨x⟩⟩))
      let h : b.unop ⟶ R' := pt (yoneda.obj R') c.snd
      let h' : b'.unop ⟶ R' := pt (yoneda.obj R') c'.snd
      have hh' : h' = v.unop ≫ h := hom_eq (yoneda.obj R') ic.hom.snd
      let c₁U : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
        ⟨c.fst, ⟨⟨h ≫ pr₂⟩⟩, c.iso⟩
      let c₁U' : CategoricalPullback (f₁.app ⟨b'⟩).toFunctor (q.app ⟨b'⟩).toFunctor :=
        ⟨c'.fst, ⟨⟨h' ≫ pr₂⟩⟩, c'.iso⟩
      have hc₁Iso : Nonempty (c₁U' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ q v).obj c₁U) := by
        refine ⟨CategoricalPullback.mkIso
          (cpFstIso ic)
          (((ULift.upFunctor).mapIso (Discrete.eqToIso' (by
            show h' ≫ pr₂ = v.unop ≫ (h ≫ pr₂)
            rw [hh', Category.assoc])))) ?_⟩
        have hw := ic.hom.w
        change (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f₁ q_R').map v.toLoc).toFunctor.obj c).iso.hom =
          c'.iso.hom ≫ (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd at hw
        rw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}
          (f := f₁) (g := q_R') v c] at hw
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
          ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hw
        change (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom ≫
          (G.map v.toLoc).toFunctor.map c.iso.hom ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
          c'.iso.hom ≫ (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd at hw
        dsimp only [CategoricalPullback.mkIso, Iso.trans_hom, Iso.symm_hom]
        erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := f₁) (g := q) v c₁U]
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
          ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
        change (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom ≫
          (G.map v.toLoc).toFunctor.map c.iso.hom ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv =
          c'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map _
        have hqinv : (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv ≫
              (q.app ⟨b'⟩).toFunctor.map
                (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv := by
          apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).hom).1
          have h1 : ((Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv ≫
              (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv) ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).hom = 𝟙 _ := by
            rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            rw [hqR'_nat v c.snd]
            erw [Category.assoc ((Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv),
              ← (q.app ⟨b'⟩).toFunctor.map_comp_assoc,
              show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv ≫
                (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop (pt (yoneda.obj R') c.snd) pr₂)))).hom = 𝟙 _ from Discrete.hom_eq,
              (q.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
            erw [← Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            exact (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv_hom_id
          exact (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv_hom_id.trans h1.symm
        rw [hqinv] at hw
        apply (cancel_mono ((q.app ⟨b'⟩).toFunctor.mapIso
          (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂))))).inv).1
        have hdisc : (((ULift.upFunctor).mapIso (Discrete.eqToIso' (by show h' ≫ pr₂ = v.unop ≫ (h ≫ pr₂); rw [hh', Category.assoc])))).hom ≫ (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv = (m_pr₂.app ⟨b'⟩).toFunctor.map ic.hom.snd := Discrete.hom_eq
        erw [Category.assoc c'.iso.hom, ← (q.app ⟨b'⟩).toFunctor.map_comp, hdisc]
        erw [Category.assoc ((f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst),
          Category.assoc ((Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom),
          Category.assoc ((G.map v.toLoc).toFunctor.map c.iso.hom)]
        exact hw
      have hptEq : φ.app b' (R₁.pointOf c₁U') =
          R₂.space.map v (φ.app b (R₁.pointOf c₁U)) := by
        rw [R₁.pointOf_eq_iff.2 hc₁Iso, R₁.pointOf_restrict]
        exact NatTrans.naturality_apply φ v (R₁.pointOf c₁U)
      let c₂U := R₂.objOf (φ.app b (R₁.pointOf c₁U))
      let c₂U' := R₂.objOf (φ.app b' (R₁.pointOf c₁U'))
      have hc₂Iso : Nonempty (c₂U' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₂ q v).obj c₂U) := by
        rw [← R₂.pointOf_eq_iff, R₂.pointOf_restrict, R₂.pointOf_objOf, R₂.pointOf_objOf]
        exact hptEq
      obtain ⟨i₂⟩ := hc₂Iso
      refine ⟨CategoricalPullback.mkIso (cpFstIso i₂)
        (cpSndIso ic) ?_⟩
      have hw2 := i₂.hom.w
      repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hw2
      simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hw2
      change (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
        (G.map v.toLoc).toFunctor.map c₂U.iso.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv =
        c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map i₂.hom.snd at hw2
      have hqNat : (G.map v.toLoc).toFunctor.map
          ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫
            (q.app ⟨b'⟩).toFunctor.map
              ((schemeStack U).toSchPseudofunctor.map v.toLoc |>.toFunctor.map
                (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
            (q.app ⟨b'⟩).toFunctor.map
              (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv := by
        have h1 := (Cat.Hom.toNatIso (q.naturality v.toLoc)).inv.naturality
          (discIso (phi_snd_eq q φ hφ c₁U)).hom
        have hqinv : (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv ≫
              (q.app ⟨b'⟩).toFunctor.map
                (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv := by
          apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).hom).1
          have h1 : ((Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv ≫
              (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv) ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).hom = 𝟙 _ := by
            rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            rw [hqR'_nat v c.snd]
            erw [Category.assoc ((Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv),
              ← (q.app ⟨b'⟩).toFunctor.map_comp_assoc,
              show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv ≫
                (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop (pt (yoneda.obj R') c.snd) pr₂)))).hom = 𝟙 _ from Discrete.hom_eq,
              (q.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
            erw [← Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            exact (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv_hom_id
          exact (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv_hom_id.trans h1.symm
        rw [hqinv]
        have h1' : (G.map v.toLoc).toFunctor.map ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫ (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv = (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫ (q.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) := by
          erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
          exact h1
        calc (G.map v.toLoc).toFunctor.map
              ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv ≫
              (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv
            = ((G.map v.toLoc).toFunctor.map
              ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₁U.snd).inv) ≫
              (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv :=
                (Category.assoc _ _ _).symm
          _ = _ := by rw [h1']; exact Category.assoc _ _ _
      dsimp only [CategoricalPullback.mkIso, Iso.trans_hom]
      change (f₂.app ⟨b'⟩).toFunctor.map (cpFstIso i₂).hom ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ q_R').map v.toLoc).toFunctor.obj (g₂Obj b x)).iso.hom =
        (g₂Obj b' (R₁R'.space.map v x)).iso.hom ≫
          (q_R'.app ⟨b'⟩).toFunctor.map (cpSndIso ic).hom
      rw [twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := f₂) (g := q_R') v (g₂Obj b x)]
      simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
      change (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
        (G.map v.toLoc).toFunctor.map
          (c₂U.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
        (c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U')).hom) ≫
          (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd
      rw [CategoryTheory.Functor.map_comp]
      repeat erw [Category.assoc]
      rw [hqNat]
      have hStep : (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
          (G.map v.toLoc).toFunctor.map c₂U.iso.hom ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv =
          c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map i₂.hom.snd := hw2
      have hStep' : ∀ {Y : G.obj ⟨b'⟩}
          (k : (q.app ⟨b'⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map v.toLoc |>.toFunctor.obj c₂U.snd) ⟶ Y),
          (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
            (G.map v.toLoc).toFunctor.map c₂U.iso.hom ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫ k =
          c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map i₂.hom.snd ≫ k := by
        intro Y k
        have := congrArg (· ≫ k) hStep
        repeat erw [Category.assoc] at this
        exact this
      repeat erw [Category.assoc]
      erw [hStep']
      congr 1
      erw [← (q.app ⟨b'⟩).toFunctor.map_comp, ← (q.app ⟨b'⟩).toFunctor.map_comp,
        ← (q.app ⟨b'⟩).toFunctor.map_comp]
      apply congrArg (q.app ⟨b'⟩).toFunctor.map
      exact Discrete.hom_eq }

private noncomputable def cocycle_g1 {F₁ F₂ G : SchPseudofunctor.{u}}
    {f₁ : F₁.StrongTrans G} {f₂ : F₂.StrongTrans G}
    {U R' : Scheme.{u}} (q : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (R_UU : SpaceRep q q) (a : yoneda.obj R' ⟶ R_UU.space)
    (R₁ : SpaceRep f₁ q) (R₂ : SpaceRep f₂ q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (R₁R' : SpaceRep f₁
      ((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (a ≫ R_UU.toBase))) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q))
    (R₂R' : SpaceRep f₂
      ((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (a ≫ R_UU.toBase))) :
        (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor).vcomp q)) :
    R₁R'.space ⟶ R₂R'.space :=
  let r_UU : yoneda.obj R' ⟶ R_UU.space := a
  let pr₂ : R' ⟶ U := yoneda.preimage (r_UU ≫ R_UU.toBase)
  let m_pr₂ : (schemeStack R').toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂)
  let q_R' : (schemeStack R').toSchPseudofunctor.StrongTrans G := m_pr₂.vcomp q
  let hr_base : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ R'), pt (yoneda.obj U) (T := b.unop) (R_UU.objOf (r_UU.app b h)).snd = h ≫ pr₂ := fun b h => by
    change (r_UU ≫ R_UU.toBase).app b h = (yoneda.map pr₂).app b h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (yoneda.map_preimage (r_UU ≫ R_UU.toBase)).symm b) h
  let hqR'_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (h : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).obj ⟨b⟩),
      ((q_R'.naturality v.toLoc).hom.toNatTrans.app h) =
        (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop (pt (yoneda.obj R') h) pr₂)))).hom ≫
          (q.naturality v.toLoc).hom.toNatTrans.app
            (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨pt (yoneda.obj R') h ≫ pr₂⟩⟩) :=
    fun v h => (Pseudofunctor.StrongTrans.comp_naturality_hom_app m_pr₂ q v.toLoc h).trans (by congr 1)
  let g₁Obj := cocycle_g1Obj q R_UU a R₁ R₂ φ hφ R₁R'
  { app := fun b => TypeCat.ofHom fun x => R₂R'.pointOf (g₁Obj b x)
    naturality := by
      intro b b' v
      ext x
      change R₂R'.pointOf (g₁Obj b' (R₁R'.space.map v x)) =
        R₂R'.space.map v (R₂R'.pointOf (g₁Obj b x))
      rw [← R₂R'.pointOf_restrict v (g₁Obj b x)]
      erw [R₂R'.pointOf_eq_iff]
      let c := R₁R'.objOf x
      let c' := R₁R'.objOf (R₁R'.space.map v x)
      let ic : c' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ q_R' v).obj c :=
        ((R₁R'.naturality v).app (show ULift.{u + 1} (Discrete (R₁R'.space.obj b)) from ⟨⟨x⟩⟩))
      let h : b.unop ⟶ R' := pt (yoneda.obj R') c.snd
      let h' : b'.unop ⟶ R' := pt (yoneda.obj R') c'.snd
      have hh' : h' = v.unop ≫ h := hom_eq (yoneda.obj R') ic.hom.snd
      let u_h := R_UU.objOf (r_UU.app b h)
      let u_h' := R_UU.objOf (r_UU.app b' h')
      have hrEq : r_UU.app b' h' = R_UU.space.map v (r_UU.app b h) := by
        rw [hh']
        exact NatTrans.naturality_apply r_UU v h
      have huIso : Nonempty (u_h' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q q v).obj u_h) := by
        rw [← R_UU.pointOf_eq_iff, R_UU.pointOf_restrict, R_UU.pointOf_objOf, R_UU.pointOf_objOf]
        exact hrEq
      obtain ⟨iu⟩ := huIso
      let c₁U : CategoricalPullback (f₁.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
        ⟨c.fst, u_h.fst,
          c.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h).symm) ≪≫ u_h.iso.symm⟩
      let c₁U' : CategoricalPullback (f₁.app ⟨b'⟩).toFunctor (q.app ⟨b'⟩).toFunctor :=
        ⟨c'.fst, u_h'.fst,
          c'.iso ≪≫ (q.app ⟨b'⟩).toFunctor.mapIso (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b'⟩ from ⟨⟨h' ≫ pr₂⟩⟩)) (hr_base b' h').symm) ≪≫ u_h'.iso.symm⟩
      have hqinv : (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc
            (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)).inv ≫
            (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv := by
        apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).hom).1
        have h1 : ((Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc
            (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)).inv ≫
            (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv) ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).hom = 𝟙 _ := by
          rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
          rw [hqR'_nat v c.snd]
          erw [Category.assoc ((Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc
              (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)).inv),
            ← (q.app ⟨b'⟩).toFunctor.map_comp_assoc,
            show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv ≫
              (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop (pt (yoneda.obj R') c.snd) pr₂)))).hom = 𝟙 _ from Discrete.hom_eq,
            (q.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
          erw [← Pseudofunctor.StrongTrans.naturalityObjIso_hom]
          exact (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc _).inv_hom_id
        exact (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv_hom_id.trans h1.symm
      have hc₁Iso : Nonempty (c₁U' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ q v).obj c₁U) := by
        refine ⟨CategoricalPullback.mkIso (cpFstIso ic)
          (cpFstIso iu) ?_⟩
        have hwc := ic.hom.w
        change (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f₁ q_R').map v.toLoc).toFunctor.obj c).iso.hom =
          c'.iso.hom ≫ (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd at hwc
        rw [twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := f₁) (g := q_R') v c] at hwc
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
          ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hwc
        change (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom ≫
          (G.map v.toLoc).toFunctor.map c.iso.hom ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
          c'.iso.hom ≫ (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd at hwc
        have hwu := iu.hom.w
        repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hwu
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
          ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hwu
        change (q.app ⟨b'⟩).toFunctor.map iu.hom.fst ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).hom ≫
          (G.map v.toLoc).toFunctor.map u_h.iso.hom ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv =
          u_h'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map iu.hom.snd at hwu
        repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
          ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
        change (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom ≫
          (G.map v.toLoc).toFunctor.map
            (c.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h).symm).hom ≫
              u_h.iso.inv) ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).inv =
          (c'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b'⟩ from ⟨⟨h' ≫ pr₂⟩⟩)) (hr_base b' h').symm).hom ≫
            u_h'.iso.inv) ≫ (q.app ⟨b'⟩).toFunctor.map iu.hom.fst
        apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).hom).1
        apply (cancel_mono ((G.map v.toLoc).toFunctor.map u_h.iso.hom)).1
        apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv).1
        repeat erw [CategoryTheory.Functor.map_comp]
        repeat erw [Category.assoc]
        erw [Iso.inv_hom_id_assoc]
        rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
        erw [hwu, Iso.inv_hom_id_assoc]
        have hnatD := (Cat.Hom.toNatIso (q.naturality v.toLoc)).inv.naturality
          (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h).symm).hom
        erw [show (G.map v.toLoc).toFunctor.map
            ((q.app ⟨b⟩).toFunctor.map (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h).symm).hom) ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv =
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc
              (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)).inv ≫
            (q.app ⟨b'⟩).toFunctor.map _ from by
              erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
              exact hnatD]
        rw [hqinv] at hwc
        have hwc' : (f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom ≫
            (G.map v.toLoc).toFunctor.map c.iso.hom ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc
              (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)).inv =
            c'.iso.hom ≫ (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd ≫
              (q.app ⟨b'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).hom := by
          apply (cancel_mono (((q.app ⟨b'⟩).toFunctor.mapIso
            (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))))).inv).1
          erw [Category.assoc ((f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst),
            Category.assoc (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom,
            Category.assoc ((G.map v.toLoc).toFunctor.map c.iso.hom)]
          refine hwc.trans ?_
          erw [Category.assoc c'.iso.hom,
            Category.assoc ((q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd),
            ← (q.app ⟨b'⟩).toFunctor.map_comp,
            show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).hom ≫
              (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.assoc v.unop h pr₂)))).inv = 𝟙 _ from Discrete.hom_eq,
            (q.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
          rfl
        have hwc'' := fun {Y : G.obj ⟨b'⟩}
            (k : (q.app ⟨b'⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.obj
                (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) ⟶ Y) => by
          have t := congrArg (· ≫ k) hwc'
          erw [Category.assoc ((f₁.app ⟨b'⟩).toFunctor.map ic.hom.fst),
            Category.assoc (Pseudofunctor.StrongTrans.naturalityObjIso f₁ v.toLoc c.fst).hom,
            Category.assoc ((G.map v.toLoc).toFunctor.map c.iso.hom),
            Category.assoc c'.iso.hom,
            Category.assoc ((q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd)] at t
          exact t
        erw [hwc'']
        apply congrArg (c'.iso.hom ≫ ·)
        erw [← (q.app ⟨b'⟩).toFunctor.map_comp, ← (q.app ⟨b'⟩).toFunctor.map_comp,
          ← (q.app ⟨b'⟩).toFunctor.map_comp]
        apply congrArg (q.app ⟨b'⟩).toFunctor.map
        exact Discrete.hom_eq
      have hptEq : φ.app b' (R₁.pointOf c₁U') =
          R₂.space.map v (φ.app b (R₁.pointOf c₁U)) := by
        rw [R₁.pointOf_eq_iff.2 hc₁Iso, R₁.pointOf_restrict]
        exact NatTrans.naturality_apply φ v (R₁.pointOf c₁U)
      let c₂U := R₂.objOf (φ.app b (R₁.pointOf c₁U))
      let c₂U' := R₂.objOf (φ.app b' (R₁.pointOf c₁U'))
      have hc₂Iso : Nonempty (c₂U' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₂ q v).obj c₂U) := by
        rw [← R₂.pointOf_eq_iff, R₂.pointOf_restrict, R₂.pointOf_objOf, R₂.pointOf_objOf]
        exact hptEq
      obtain ⟨i₂⟩ := hc₂Iso
      refine ⟨CategoricalPullback.mkIso (cpFstIso i₂)
        (cpSndIso ic) ?_⟩
      have hw2 := i₂.hom.w
      repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hw2
      simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hw2
      change (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
        (G.map v.toLoc).toFunctor.map c₂U.iso.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv =
        c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map i₂.hom.snd at hw2
      have hwu := iu.hom.w
      repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hwu
      simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hwu
      change (q.app ⟨b'⟩).toFunctor.map iu.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).hom ≫
        (G.map v.toLoc).toFunctor.map u_h.iso.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv =
        u_h'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map iu.hom.snd at hwu
      dsimp only [CategoricalPullback.mkIso, Iso.trans_hom]
      change (f₂.app ⟨b'⟩).toFunctor.map (cpFstIso i₂).hom ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f₂ q_R').map v.toLoc).toFunctor.obj (g₁Obj b x)).iso.hom =
        (g₁Obj b' (R₁R'.space.map v x)).iso.hom ≫
          (q_R'.app ⟨b'⟩).toFunctor.map (cpSndIso ic).hom
      rw [twoFibreProduct_map_obj_iso_hom.{u, u + 1} (f := f₂) (g := q_R') v (g₁Obj b x)]
      simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
      change (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
        (G.map v.toLoc).toFunctor.map
          (c₂U.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom ≫
            u_h.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h)).hom) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q_R' v.toLoc c.snd).inv =
        (c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U')).hom ≫
          u_h'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b'⟩ from ⟨⟨h' ≫ pr₂⟩⟩)) (hr_base b' h')).hom) ≫
          (q_R'.app ⟨b'⟩).toFunctor.map ic.hom.snd
      repeat rw [CategoryTheory.Functor.map_comp]
      have hnat1 := (Cat.Hom.toNatIso (q.naturality v.toLoc)).inv.naturality
        (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h)).hom
      rw [hqinv]
      have hnat1' : (G.map v.toLoc).toFunctor.map ((q.app ⟨b⟩).toFunctor.map (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h)).hom) ≫ (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)).inv = (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv ≫ (q.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.map (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ from ⟨⟨h ≫ pr₂⟩⟩)) (hr_base b h)).hom) := by
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
        exact hnat1
      repeat erw [Category.assoc]
      erw [reassoc_of% hnat1']
      have hMid : (G.map v.toLoc).toFunctor.map
          ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
          (G.map v.toLoc).toFunctor.map u_h.iso.hom ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv =
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫
            (q.app ⟨b'⟩).toFunctor.map
              (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.map
                (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).hom ≫
            (G.map v.toLoc).toFunctor.map u_h.iso.hom ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv := by
        have hnat2' := (Cat.Hom.toNatIso (q.naturality v.toLoc)).inv.naturality
          (discIso (phi_snd_eq q φ hφ c₁U)).hom
        rw [← Category.assoc]
        have hStep : (G.map v.toLoc).toFunctor.map
            ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) =
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫
              (q.app ⟨b'⟩).toFunctor.map
                (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.map
                  (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).hom := by
          apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).inv).1
          repeat erw [Category.assoc]
          erw [Iso.hom_inv_id, Category.comp_id]
          erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
          exact hnat2'
        rw [hStep]
        repeat erw [Category.assoc]
      have hw2' : ∀ {Y : G.obj ⟨b'⟩}
          (k : (q.app ⟨b'⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map v.toLoc |>.toFunctor.obj c₂U.snd) ⟶ Y),
          (f₂.app ⟨b'⟩).toFunctor.map i₂.hom.fst ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso f₂ v.toLoc c₂U.fst).hom ≫
            (G.map v.toLoc).toFunctor.map c₂U.iso.hom ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫ k =
          c₂U'.iso.hom ≫ (q.app ⟨b'⟩).toFunctor.map i₂.hom.snd ≫ k := by
        intro Y k
        have := congrArg (· ≫ k) hw2
        repeat erw [Category.assoc] at this
        exact this
      have hMid' : ∀ {Y : G.obj ⟨b'⟩}
          (k : (q.app ⟨b'⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map v.toLoc |>.toFunctor.obj u_h.snd) ⟶ Y),
          (G.map v.toLoc).toFunctor.map
              ((q.app ⟨b⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
            (G.map v.toLoc).toFunctor.map u_h.iso.hom ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv ≫ k =
          (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc c₂U.snd).inv ≫
            (q.app ⟨b'⟩).toFunctor.map
              (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.map
                (discIso (phi_snd_eq q φ hφ c₁U)).hom) ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.fst).hom ≫
            (G.map v.toLoc).toFunctor.map u_h.iso.hom ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso q v.toLoc u_h.snd).inv ≫ k := by
        intro Y k
        have := congrArg (· ≫ k) hMid
        repeat erw [Category.assoc] at this
        exact this
      erw [hMid', hw2']
      erw [Category.assoc c₂U'.iso.hom]
      apply congrArg (c₂U'.iso.hom ≫ ·)
      have hdiscEq : i₂.hom.snd ≫
          ((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.map
            (discIso (phi_snd_eq q φ hφ c₁U)).hom =
          (discIso (phi_snd_eq q φ hφ c₁U')).hom ≫ iu.hom.fst := Discrete.hom_eq
      have hwu' := fun {Y : G.obj ⟨b'⟩}
          (k : (q.app ⟨b'⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map v.toLoc |>.toFunctor.obj u_h.snd) ⟶ Y) => by
        have h := congrArg (· ≫ k) hwu
        repeat erw [Category.assoc] at h
        exact h
      erw [← (q.app ⟨b'⟩).toFunctor.map_comp_assoc, hdiscEq,
        (q.app ⟨b'⟩).toFunctor.map_comp_assoc, hwu']
      erw [Category.assoc ((q.app ⟨b'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U')).hom),
        Category.assoc u_h'.iso.hom]
      apply congrArg ((q.app ⟨b'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U')).hom ≫ ·)
      apply congrArg (u_h'.iso.hom ≫ ·)
      erw [← (q.app ⟨b'⟩).toFunctor.map_comp, ← (q.app ⟨b'⟩).toFunctor.map_comp,
        ← (q.app ⟨b'⟩).toFunctor.map_comp]
      apply congrArg (q.app ⟨b'⟩).toFunctor.map
      exact Discrete.hom_eq }

private theorem cocycle_g1_eq_g2 {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (R_UU : SpaceRep q q) (π_UU : EtalePresentation R_UU.space)
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))) :
        StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U)).vcomp q))
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (R₁R' : SpaceRep (nuMap X W M₁)
      ((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))) :
        StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U)).vcomp q))
    (R₂R' : SpaceRep (nuMap X W M₂)
      ((HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))) :
        StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U)).vcomp q)) :
    ∀ (b : Scheme.{u}ᵒᵖ) (x : R₁R'.space.obj b),
      R₂R'.pointOf (cocycle_g1Obj q R_UU π_UU.a R₁ R₂ φ hφ R₁R' b x) =
        R₂R'.pointOf (cocycle_g2Obj q (yoneda.preimage (π_UU.a ≫ R_UU.toBase)) R₁ R₂ φ hφ R₁R' b x) := by
  classical
  let R' : Scheme.{u} := π_UU.U
  let pr₂ : R' ⟶ U := yoneda.preimage (π_UU.a ≫ R_UU.toBase)
  let m_pr₂ : StackInGroupoids.Hom (schemeStack R') (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂)
  let q_R' : StackInGroupoids.Hom (schemeStack R') W.W.toStack := m_pr₂.vcomp q
  let g₁ := cocycle_g1 q R_UU π_UU.a R₁ R₂ φ hφ R₁R' R₂R'
  let g₂ := cocycle_g2 q pr₂ R₁ R₂ φ hφ R₁R' R₂R'
  obtain ⟨e, -, uniq⟩ := chart_unique_iso X W M₁ M₂ R' q_R' hq_R' R₁R' R₂R'
  -- Both constructions keep the second leg, so each induces the unique map over R'.
  have over_base (g : R₁R'.space ⟶ R₂R'.space)
      (obj : ∀ b : Scheme.{u}ᵒᵖ, R₁R'.space.obj b →
        CategoricalPullback ((nuMap X W M₂).app ⟨b⟩).toFunctor (q_R'.app ⟨b⟩).toFunctor)
      (happ : ∀ b x, g.app b x = R₂R'.pointOf (obj b x))
      (hsnd : ∀ b x, (obj b x).snd = (R₁R'.objOf x).snd) :
      ∀ b x, R₂R'.pointOf (obj b x) = e.hom.app b x := by
    have hb : g ≫ R₂R'.toBase = R₁R'.toBase := by
      ext b x
      change R₂R'.toBase.app b (g.app b x) = R₁R'.toBase.app b x
      rw [happ]
      obtain ⟨i⟩ := R₂R'.pointOf_eq_iff.1 (R₂R'.pointOf_objOf (R₂R'.pointOf (obj b x)))
      exact (hom_eq (yoneda.obj R') i.hom.snd).trans
        (congrArg (pt (yoneda.obj R')) (hsnd b x))
    intro b x
    exact (happ b x).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (uniq g hb) b) x)
  intro b x
  exact (over_base g₁ (cocycle_g1Obj q R_UU π_UU.a R₁ R₂ φ hφ R₁R')
    (fun _ _ => rfl) (fun _ _ => rfl) b x).trans
    (over_base g₂ (cocycle_g2Obj q pr₂ R₁ R₂ φ hφ R₁R')
      (fun _ _ => rfl) (fun _ _ => rfl) b x).symm

private theorem cocycle_compat {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (R_UU : SpaceRep q q) (π_UU : EtalePresentation R_UU.space)
    (hπ_UU_et : Etale (yoneda.preimage (π_UU.a ≫ R_UU.toBase)))
    (m_pr₂ : StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U))
    (hm_pr₂_eq : m_pr₂ = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))))
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) (m_pr₂.vcomp q))
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (a₁ a₂ : V ⟶ U)
    (e₁ : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ ≅
      (q.app ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a₁⟩⟩))
    (e₂ : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ ≅
      (q.app ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a₂⟩⟩)) :
    let c₂₁ := R₂.objOf (φ.app (op V) (R₁.pointOf
      (⟨s₁, (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a₁⟩⟩), e₁⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)))
    let c₂₂ := R₂.objOf (φ.app (op V) (R₁.pointOf
      (⟨s₁, (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a₂⟩⟩), e₂⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)))
    ∃ (δ : c₂₁.fst ≅ c₂₂.fst),
      ((nuMap X W M₂).app ⟨op V⟩).toFunctor.map δ.hom ≫
        c₂₂.iso.hom ≫ (q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ _)).hom ≫ e₂.inv =
        c₂₁.iso.hom ≫ (q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ _)).hom ≫ e₁.inv := by
  classical
  subst hm_pr₂_eq
  let R' : Scheme.{u} := π_UU.U
  let r_UU : yoneda.obj R' ⟶ R_UU.space := π_UU.a
  let pr₂ : R' ⟶ U := yoneda.preimage (r_UU ≫ R_UU.toBase)
  let m_pr₂ : StackInGroupoids.Hom (schemeStack R') (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂)
  let q_R' : StackInGroupoids.Hom (schemeStack R') W.W.toStack := m_pr₂.vcomp q
  obtain ⟨R₁R'0, -⟩ := M₁.finite.2.2 R' q_R'
  let R₁R' : SpaceRep (nuMap X W M₁) q_R' := R₁R'0
  obtain ⟨R₂R'0, -⟩ := M₂.finite.2.2 R' q_R'
  let R₂R' : SpaceRep (nuMap X W M₂) q_R' := R₂R'0
  have hr_base := cocycle_hr_base R_UU π_UU.a
  let g₂Obj := cocycle_g2Obj q pr₂ R₁ R₂ φ hφ R₁R'
  let g₁Obj := cocycle_g1Obj q R_UU π_UU.a R₁ R₂ φ hφ R₁R'
  -- Now compare `c₂₁` and `c₂₂` over `V` by pulling back along the étale cover `V' → V`
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  obtain ⟨R₂w0, -⟩ := M₂.finite.2.2 V w
  let R₂w : SpaceRep (nuMap X W M₂) w := R₂w0
  let c₁₁ : CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor :=
    ⟨s₁, ⟨⟨a₁⟩⟩, e₁⟩
  let c₁₂ : CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor :=
    ⟨s₁, ⟨⟨a₂⟩⟩, e₂⟩
  let c₂₁ := R₂.objOf (φ.app (op V) (R₁.pointOf c₁₁))
  let c₂₂ := R₂.objOf (φ.app (op V) (R₁.pointOf c₁₂))
  let d₁ : CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (w.app ⟨op V⟩).toFunctor :=
    ⟨c₂₁.fst, ⟨⟨𝟙 V⟩⟩,
      c₂₁.iso ≪≫ (q.app ⟨op V⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁₁)) ≪≫ e₁.symm ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
  let d₂ : CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (w.app ⟨op V⟩).toFunctor :=
    ⟨c₂₂.fst, ⟨⟨𝟙 V⟩⟩,
      c₂₂.iso ≪≫ (q.app ⟨op V⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁₂)) ≪≫ e₂.symm ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
  suffices hptD : R₂w.pointOf d₁ = R₂w.pointOf d₂ by
    obtain ⟨iD⟩ := R₂w.pointOf_eq_iff.1 hptD
    refine ⟨cpFstIso iD, ?_⟩
    have hwD := iD.hom.w
    have hsnd : iD.hom.snd = 𝟙 _ := Discrete.hom_eq
    rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hwD
    change ((nuMap X W M₂).app ⟨op V⟩).toFunctor.map iD.hom.fst ≫
      c₂₂.iso.hom ≫ (q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₂)).hom ≫
      e₂.inv ≫ ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv =
      c₂₁.iso.hom ≫ (q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₁)).hom ≫
      e₁.inv ≫ ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv at hwD
    apply (cancel_mono (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app
      (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).inv)).1
    repeat rw [Category.assoc]
    exact hwD
  -- Pull back `r_UU : h_{R'} ⟶ R_UU.space` along `uV := ⟨⟨⟨a₁⟩⟩, ⟨⟨a₂⟩⟩, e₁.symm ≪≫ e₂⟩`
  let uV : CategoricalPullback (q.app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor :=
    ⟨⟨⟨a₁⟩⟩, ⟨⟨a₂⟩⟩, e₁.symm ≪≫ e₂⟩
  let τ : yoneda.obj V ⟶ R_UU.space := yonedaEquiv.symm (R_UU.pointOf uV)
  let hr := π_UU.isEtaleAtlas.relativelyRepresentable
  let V' : Scheme.{u} := hr.pullback τ
  let h : V' ⟶ R' := hr.fst' τ
  let π : V' ⟶ V := hr.snd τ
  have : Etale π := π_UU.isEtaleAtlas.etale_snd τ
  have : Surjective π := π_UU.isEtaleAtlas.surjective_snd τ
  apply fppf_sep R₂w.space R₂w.isAlgebraicSpace π
  rw [← R₂w.pointOf_restrict π.op d₁, ← R₂w.pointOf_restrict π.op d₂, R₂w.pointOf_eq_iff]
  -- Over `V'`, `u_h := R_UU.objOf (r_UU.app (op V') h)` is isomorphic to `map_π uV`
  let u_h := R_UU.objOf (r_UU.app (op V') h)
  have hrτ : r_UU.app (op V') h = R_UU.space.map π.op (R_UU.pointOf uV) := by
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (hr.isPullback' τ).w (op V')) (𝟙 V')
    change r_UU.app (op V') (𝟙 V' ≫ h) = τ.app (op V') (𝟙 V' ≫ π) at hw
    rw [Category.id_comp, Category.id_comp] at hw
    exact hw
  have huIso : Nonempty (u_h ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q q π.op).obj uV) := by
    rw [← R_UU.pointOf_eq_iff, R_UU.pointOf_restrict, R_UU.pointOf_objOf]
    exact hrτ
  obtain ⟨iu⟩ := huIso
  have hh_pr₂ : h ≫ pr₂ = π ≫ a₂ :=
    (hr_base (op V') h).symm.trans (hom_eq (yoneda.obj U) iu.hom.snd)
  -- Evaluate `g₁.app (op V') = g₂.app (op V')` on `x'`
  let s₁' := (M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁
  let e₂' : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.obj s₁' ≅
      (q_R'.app ⟨op V'⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V' ⟶ R')) from ⟨⟨h⟩⟩) :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.mapIso e₂ ≪≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).symm ≪≫
      (q.app ⟨op V'⟩).toFunctor.mapIso (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm)))
  let c' : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q_R'.app ⟨op V'⟩).toFunctor :=
    ⟨s₁', ⟨⟨h⟩⟩, e₂'⟩
  let x' : R₁R'.space.obj (op V') := R₁R'.pointOf c'
  have hgApp : R₂R'.pointOf (g₁Obj (op V') x') = R₂R'.pointOf (g₂Obj (op V') x') :=
    cocycle_g1_eq_g2 X W U q R_UU π_UU hq_R' M₁ M₂ R₁ R₂ φ hφ R₁R' R₂R' (op V') x'
  obtain ⟨iG⟩ := R₂R'.pointOf_eq_iff.1 hgApp
  -- Compare `g₁Obj (op V') x'` with `map_π d₁` and `g₂Obj (op V') x'` with `map_π d₂`
  obtain ⟨ic'⟩ := R₁R'.pointOf_eq_iff.1 (R₁R'.pointOf_objOf x')
  have hc'Snd : pt (yoneda.obj R') (R₁R'.objOf x').snd = h :=
    hom_eq (yoneda.obj R') ic'.hom.snd
  let c₁U_1 : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
    ⟨(R₁R'.objOf x').fst, (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).fst,
      (R₁R'.objOf x').iso ≪≫
        (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩)) (hr_base (op V') _).symm) ≪≫
        (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).iso.symm⟩
  let c₁U_2 : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
    ⟨(R₁R'.objOf x').fst, ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩, (R₁R'.objOf x').iso⟩
  have hc₁_2_iso : Nonempty (c₁U_2 ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₁) q π.op).obj c₁₂) := by
    refine ⟨CategoricalPullback.mkIso (cpFstIso ic')
      (((ULift.upFunctor).mapIso (Discrete.eqToIso' (by show pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂ = π ≫ a₂; rw [hc'Snd, hh_pr₂])))) ?_⟩
    have hwc' := ic'.hom.w
    change ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map ic'.hom.fst ≫ e₂'.hom =
      (R₁R'.objOf x').iso.hom ≫ (q_R'.app ⟨op V'⟩).toFunctor.map ic'.hom.snd at hwc'
    dsimp only [e₂'] at hwc'
    simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at hwc'
    repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
    simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    apply (cancel_mono ((q.app ⟨op V'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm))).hom)).1
    change (((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map ic'.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁).hom ≫
        (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map e₂.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv) ≫
        (q.app ⟨op V'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm))).hom =
      ((R₁R'.objOf x').iso.hom ≫ (q.app ⟨op V'⟩).toFunctor.map _) ≫
        (q.app ⟨op V'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm))).hom
    repeat erw [Category.assoc]
    erw [← (q.app ⟨op V'⟩).toFunctor.map_comp]
    have hdeq : (((ULift.upFunctor).mapIso (Discrete.eqToIso' (by show pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂ = π ≫ a₂; rw [hc'Snd, hh_pr₂])))).hom ≫
        (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm))).hom = (m_pr₂.app ⟨op V'⟩).toFunctor.map ic'.hom.snd := Discrete.hom_eq
    erw [hdeq]
    exact hwc'
  have hc₁_1_iso : Nonempty (c₁U_1 ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₁) q π.op).obj c₁₁) := by
    have huEq : R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd)) = u_h :=
      congrArg (fun k => R_UU.objOf (r_UU.app (op V') k)) hc'Snd
    let iu' : R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q q π.op).obj uV := eqToIso huEq ≪≫ iu
    refine ⟨CategoricalPullback.mkIso (cpFstIso ic')
      (cpFstIso iu') ?_⟩
    have hwc' := ic'.hom.w
    change ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map ic'.hom.fst ≫ e₂'.hom =
      (R₁R'.objOf x').iso.hom ≫ (q_R'.app ⟨op V'⟩).toFunctor.map ic'.hom.snd at hwc'
    have hwu' := iu'.hom.w
    repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hwu'
    simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hwu'
    change (q.app ⟨op V'⟩).toFunctor.map iu'.hom.fst ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map (e₁.inv ≫ e₂.hom) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv =
      (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).iso.hom ≫
        (q.app ⟨op V'⟩).toFunctor.map iu'.hom.snd at hwu'
    repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
    simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    change ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map ic'.hom.fst ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map e₁.hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).inv =
      ((R₁R'.objOf x').iso.hom ≫
        (q.app ⟨op V'⟩).toFunctor.map (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩)) (hr_base (op V') _).symm).hom ≫
        (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).iso.inv) ≫
        (q.app ⟨op V'⟩).toFunctor.map iu'.hom.fst
    apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).hom).1
    apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      (e₁.inv ≫ e₂.hom))).1
    apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv).1
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hwu' ⊢
    rw [← CategoryTheory.Functor.map_comp_assoc, ← Category.assoc e₁.hom e₁.inv e₂.hom,
      Iso.hom_inv_id, Category.id_comp]
    repeat erw [Category.assoc]
    erw [hwu', Iso.inv_hom_id_assoc]
    dsimp only [e₂'] at hwc'
    simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at hwc'
    apply (cancel_mono ((q.app ⟨op V'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm))).hom)).1
    repeat erw [Category.assoc]
    erw [← (q.app ⟨op V'⟩).toFunctor.map_comp, ← (q.app ⟨op V'⟩).toFunctor.map_comp]
    have hdeq : (discIso (x := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩)) (hr_base (op V') _).symm).hom ≫
        iu'.hom.snd ≫ (((ULift.upFunctor).mapIso (Discrete.eqToIso' hh_pr₂.symm))).hom = (m_pr₂.app ⟨op V'⟩).toFunctor.map ic'.hom.snd := Discrete.hom_eq
    erw [hdeq]
    exact hwc'
  have hIso2 : Nonempty (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_2)) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₂) q π.op).obj c₂₂) := by
    rw [← R₂.pointOf_eq_iff, R₂.pointOf_restrict, R₂.pointOf_objOf, R₂.pointOf_objOf,
      R₁.pointOf_eq_iff.2 hc₁_2_iso, R₁.pointOf_restrict]
    exact NatTrans.naturality_apply φ π.op (R₁.pointOf c₁₂)
  have hIso1 : Nonempty (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_1)) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₂) q π.op).obj c₂₁) := by
    rw [← R₂.pointOf_eq_iff, R₂.pointOf_restrict, R₂.pointOf_objOf, R₂.pointOf_objOf,
      R₁.pointOf_eq_iff.2 hc₁_1_iso, R₁.pointOf_restrict]
    exact NatTrans.naturality_apply φ π.op (R₁.pointOf c₁₁)
  obtain ⟨j₁⟩ := hIso1
  obtain ⟨j₂⟩ := hIso2
  have huEq : R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd)) = u_h :=
    congrArg (fun k => R_UU.objOf (r_UU.app (op V') k)) hc'Snd
  let iu' : R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd)) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q q π.op).obj uV := eqToIso huEq ≪≫ iu
  -- Combine `j₁.symm ≪≫ iG ≪≫ j₂` into an isomorphism `map_π d₁ ≅ map_π d₂`
  refine ⟨CategoricalPullback.mkIso
    ((cpFstIso j₁).symm ≪≫
      (cpFstIso iG) ≪≫
      (cpFstIso j₂))
    (Iso.refl _) ?_⟩
  have hwG := iG.hom.w
  have hw1 := j₁.hom.w
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hw1
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hw1
  have hw2 := j₂.hom.w
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hw2
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hw2
  have hwu' := iu'.hom.w
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hwu'
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hwu'
  have hG_snd : iG.hom.snd = 𝟙 _ := Discrete.hom_eq
  rw [hG_snd] at hwG
  erw [(q_R'.app ⟨op V'⟩).toFunctor.map_id, Category.comp_id] at hwG
  -- Check the `w` equation for `map_π d₁ ≅ map_π d₂`
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  change ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map (j₁.inv.fst ≫ iG.hom.fst ≫ j₂.hom.fst) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc c₂₂.fst).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      (c₂₂.iso.hom ≫ (q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₂)).hom ≫ e₂.inv ≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso w π.op.toLoc ⟨⟨𝟙 V⟩⟩).inv =
    ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc c₂₁.fst).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        (c₂₁.iso.hom ≫ (q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₁)).hom ≫ e₁.inv ≫
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso w π.op.toLoc ⟨⟨𝟙 V⟩⟩).inv) ≫ (w.app ⟨op V'⟩).toFunctor.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- Cancel common right factors `Pseudofunctor.StrongTrans.naturalityObjIso w.inv` and `map π (mapId.inv)`
  apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso w π.op.toLoc ⟨⟨𝟙 V⟩⟩).hom).1
  repeat erw [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  repeat erw [CategoryTheory.Functor.map_comp]
  apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
    ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom)).1
  repeat erw [Category.assoc]
  erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  -- Cancel `map π e₂.inv` by multiplying on the right by `map π e₂.hom ≫ Pseudofunctor.StrongTrans.naturalityObjIso q.inv`
  apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map e₂.hom)).1
  apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv).1
  repeat erw [Category.assoc]
  erw [← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp_assoc e₂.inv e₂.hom,
    Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
    Category.id_comp]
  -- Multiply on the left by `M₂.nu(j₁.hom.fst)`
  apply (cancel_epi (((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map j₁.hom.fst)).1
  repeat erw [Category.assoc]
  erw [← ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map_comp_assoc,
    show j₁.hom.fst ≫ j₁.inv.fst = 𝟙 _ from congrArg CategoricalPullback.Hom.fst j₁.hom_inv_id,
    ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map_id, Category.id_comp]
  -- Use `hw2` on LHS and `hw1` on RHS
  have hnat2 := (Cat.Hom.toNatIso (q.naturality π.op.toLoc)).inv.naturality
    (discIso (phi_snd_eq q φ hφ c₁₂)).hom
  have hnat1 := (Cat.Hom.toNatIso (q.naturality π.op.toLoc)).inv.naturality
    (discIso (phi_snd_eq q φ hφ c₁₁)).hom
  rw [show (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      ((q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₂)).hom) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv =
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc c₂₂.snd).inv ≫ (q.app ⟨op V'⟩).toFunctor.map _ from by
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
        exact hnat2]
  change _ ≫ ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map j₂.hom.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc c₂₂.fst).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map c₂₂.iso.hom ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc c₂₂.snd).inv ≫ _ = _
  change ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map j₂.hom.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc c₂₂.fst).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map c₂₂.iso.hom ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc c₂₂.snd).inv =
    (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_2))).iso.hom ≫
      (q.app ⟨op V'⟩).toFunctor.map j₂.hom.snd at hw2
  change ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map j₁.hom.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc c₂₁.fst).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map c₂₁.iso.hom ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc c₂₁.snd).inv =
    (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_1))).iso.hom ≫
      (q.app ⟨op V'⟩).toFunctor.map j₁.hom.snd at hw1
  change ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map iG.hom.fst ≫
    (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_2))).iso.hom ≫
    (q.app ⟨op V'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U_2)).hom =
    (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_1))).iso.hom ≫
    (q.app ⟨op V'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U_1)).hom ≫
    (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).iso.hom ≫
    (q.app ⟨op V'⟩).toFunctor.map (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩)) (hr_base (op V') _)).hom at hwG
  change (q.app ⟨op V'⟩).toFunctor.map iu'.hom.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map (e₁.inv ≫ e₂.hom) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv =
    (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).iso.hom ≫
      (q.app ⟨op V'⟩).toFunctor.map iu'.hom.snd at hwu'
  have hw2' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V'⟩}
      (k : (q.app ⟨op V'⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map π.op.toLoc |>.toFunctor.obj c₂₂.snd) ⟶ Y) => by
    have h := congrArg (· ≫ k) hw2
    repeat erw [Category.assoc] at h
    exact h
  erw [hw2']
  have hL : ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map iG.hom.fst ≫
      (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_2))).iso.hom ≫
      (q.app ⟨op V'⟩).toFunctor.map j₂.hom.snd ≫
      (q.app ⟨op V'⟩).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.map π.op.toLoc).toFunctor.map
          (discIso (phi_snd_eq q φ hφ c₁₂)).hom) =
      (R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_1))).iso.hom ≫
      (q.app ⟨op V'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁U_1)).hom ≫
      (R_UU.objOf (r_UU.app (op V') (pt (yoneda.obj R') (R₁R'.objOf x').snd))).iso.hom ≫
      (q.app ⟨op V'⟩).toFunctor.map iu'.hom.snd := by
    have hdiscL : j₂.hom.snd ≫
        ((schemeStack U).toSchPseudofunctor.map π.op.toLoc).toFunctor.map
          (discIso (phi_snd_eq q φ hφ c₁₂)).hom =
        (discIso (phi_snd_eq q φ hφ c₁U_2)).hom ≫
          (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩)) (hr_base (op V') _)).inv ≫ iu'.hom.snd := Discrete.hom_eq
    erw [← (q.app ⟨op V'⟩).toFunctor.map_comp, hdiscL,
      (q.app ⟨op V'⟩).toFunctor.map_comp, (q.app ⟨op V'⟩).toFunctor.map_comp]
    have hwG' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V'⟩}
        (k : (q.app ⟨op V'⟩).toFunctor.obj
          (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op V'⟩ from
            ⟨⟨pt (yoneda.obj R') (R₁R'.objOf x').snd ≫ pr₂⟩⟩) ⟶ Y) => by
      have t := congrArg (· ≫ k) hwG
      repeat erw [Category.assoc] at t
      exact t
    erw [hwG']
    repeat erw [Category.assoc]
    erw [← (q.app ⟨op V'⟩).toFunctor.map_comp_assoc, Iso.hom_inv_id,
      (q.app ⟨op V'⟩).toFunctor.map_id, Category.id_comp]
    rfl
  erw [Category.id_comp,
    ← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp_assoc
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv,
    Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
    Category.id_comp]
  erw [hL, ← hwu']
  have hR : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      ((q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₁)).hom) ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map e₁.inv ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map e₂.hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv =
      (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc c₂₁.snd).inv ≫
        (q.app ⟨op V'⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.map π.op.toLoc).toFunctor.map
            (discIso (phi_snd_eq q φ hφ c₁₁)).hom) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).hom ≫
        (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map (e₁.inv ≫ e₂.hom) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₂⟩⟩).inv := by
    have hStep : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((q.app ⟨op V⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁₁)).hom) =
        (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc c₂₁.snd).inv ≫
          (q.app ⟨op V'⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.map π.op.toLoc).toFunctor.map
              (discIso (phi_snd_eq q φ hφ c₁₁)).hom) ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).hom := by
      apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q π.op.toLoc ⟨⟨a₁⟩⟩).inv).1
      erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
      exact hnat1
    rw [hStep, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
  erw [hR]
  have hw1' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V'⟩}
      (k : (q.app ⟨op V'⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map π.op.toLoc |>.toFunctor.obj c₂₁.snd) ⟶ Y) => by
    have t := congrArg (· ≫ k) hw1
    repeat erw [Category.assoc] at t
    exact t
  erw [hw1']
  have hdiscR : j₁.hom.snd ≫
      ((schemeStack U).toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        (discIso (phi_snd_eq q φ hφ c₁₁)).hom =
      (discIso (phi_snd_eq q φ hφ c₁U_1)).hom ≫ iu'.hom.fst := Discrete.hom_eq
  repeat erw [Category.assoc]
  erw [← (q.app ⟨op V'⟩).toFunctor.map_comp_assoc j₁.hom.snd, hdiscR,
    (q.app ⟨op V'⟩).toFunctor.map_comp_assoc]
  erw [← (q.app ⟨op V'⟩).toFunctor.map_comp_assoc, ← (q.app ⟨op V'⟩).toFunctor.map_comp_assoc]
  apply congrArg ((R₂.objOf (φ.app (op V') (R₁.pointOf c₁U_1))).iso.hom ≫ ·)
  apply congrArg (· ≫ _)
  apply congrArg (q.app ⟨op V'⟩).toFunctor.map
  exact Discrete.hom_eq

private theorem glue_pull_d2 {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (R₂w : SpaceRep (nuMap X W M₂)
      (pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)))
    (V' : Scheme.{u}) (π : V' ⟶ V) (a₀ : V' ⟶ U)
    (e₀ : ((pointTrans W.W.toStack.toSchPseudofunctor V
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op V'⟩).toFunctor.obj ⟨⟨π⟩⟩ ≅
      (q.app ⟨op V'⟩).toFunctor.obj ⟨⟨a₀⟩⟩)
    {Z : Scheme.{u}} (p : Z ⟶ V') :
    let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    let c₁' : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
      ⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
        Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩
    let c₂' := R₂.objOf (φ.app (op V') (R₁.pointOf c₁'))
    let d₂' : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w.app ⟨op V'⟩).toFunctor :=
      ⟨c₂'.fst, ⟨⟨π⟩⟩,
        c₂'.iso ≪≫ (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁')) ≪≫ e₀.symm⟩
    let pπ : Z ⟶ V := p ≫ π
    let s₁Z := (M₁.source.X.toSchPseudofunctor.map pπ.op.toLoc).toFunctor.obj s₁
    let eZ : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj s₁Z ≅
        (q.app ⟨op Z⟩).toFunctor.obj ⟨⟨p ≫ a₀⟩⟩ :=
      Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pπ.op.toLoc s₁ ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp π.op.toLoc p.op.toLoc)).app
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) ≪≫
        (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso e₀ ≪≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc ⟨⟨a₀⟩⟩).symm
    let c₁Z : CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor :=
      ⟨s₁Z, ⟨⟨p ≫ a₀⟩⟩, eZ⟩
    let c₂Z := R₂.objOf (φ.app (op Z) (R₁.pointOf c₁Z))
    let d₂Z : CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (w.app ⟨op Z⟩).toFunctor :=
      ⟨c₂Z.fst, ⟨⟨pπ⟩⟩,
        c₂Z.iso ≪≫ (q.app ⟨op Z⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁Z)) ≪≫
          eZ.symm ≪≫ Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pπ.op.toLoc s₁⟩
    R₂w.space.map p.op (R₂w.pointOf d₂') = R₂w.pointOf d₂Z := by
  dsimp only []
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  let c₁' : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
    ⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
      Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩
  let c₂' := R₂.objOf (φ.app (op V') (R₁.pointOf c₁'))
  let d₂' : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w.app ⟨op V'⟩).toFunctor :=
    ⟨c₂'.fst, ⟨⟨π⟩⟩,
      c₂'.iso ≪≫ (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁')) ≪≫ e₀.symm⟩
  let pπ : Z ⟶ V := p ≫ π
  let s₁Z := (M₁.source.X.toSchPseudofunctor.map pπ.op.toLoc).toFunctor.obj s₁
  let eZ : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj s₁Z ≅
      (q.app ⟨op Z⟩).toFunctor.obj ⟨⟨p ≫ a₀⟩⟩ :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pπ.op.toLoc s₁ ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp π.op.toLoc p.op.toLoc)).app
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) ≪≫
      (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso e₀ ≪≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc ⟨⟨a₀⟩⟩).symm
  let c₁Z : CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor :=
    ⟨s₁Z, ⟨⟨p ≫ a₀⟩⟩, eZ⟩
  let c₂Z := R₂.objOf (φ.app (op Z) (R₁.pointOf c₁Z))
  let d₂Z : CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (w.app ⟨op Z⟩).toFunctor :=
    ⟨c₂Z.fst, ⟨⟨pπ⟩⟩,
      c₂Z.iso ≪≫ (q.app ⟨op Z⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁Z)) ≪≫
        eZ.symm ≪≫ Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pπ.op.toLoc s₁⟩
  have hc₁Iso : Nonempty (c₁Z ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₁) q p.op).obj c₁') := by
    refine ⟨CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp π.op.toLoc p.op.toLoc)).app s₁)
      (Iso.refl _) ?_⟩
    have hnc := cat_strongTrans_nat_comp_app (nuMap X W M₁) π.op.toLoc p.op.toLoc s₁
    repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
    simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    change ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map
        ((M₁.source.X.toSchPseudofunctor.mapComp π.op.toLoc p.op.toLoc).hom.toNatTrans.app s₁) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) p.op.toLoc _).hom ≫
      (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.map
        ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁).hom ≫ e₀.hom) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc ⟨⟨a₀⟩⟩).inv =
      eZ.hom ≫ (q.app ⟨op Z⟩).toFunctor.map (𝟙 _)
    erw [(q.app ⟨op Z⟩).toFunctor.map_id, Category.comp_id, CategoryTheory.Functor.map_comp]
    dsimp only [eZ]
    repeat erw [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    repeat erw [Category.assoc]
    have hnc' : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map
        ((M₁.source.X.toSchPseudofunctor.mapComp π.op.toLoc p.op.toLoc).hom.toNatTrans.app s₁) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) p.op.toLoc _).hom ≫
        (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.map
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁).hom =
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pπ.op.toLoc s₁).hom ≫
          (W.W.toStack.toSchPseudofunctor.mapComp π.op.toLoc p.op.toLoc).hom.toNatTrans.app
            (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) := by
      erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        Pseudofunctor.StrongTrans.naturalityObjIso_hom]
      exact hnc.symm
    rw [reassoc_of% hnc']
    repeat erw [Category.assoc]
    rfl
  have hc₂Iso : Nonempty (c₂Z ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₂) q p.op).obj c₂') := by
    rw [← R₂.pointOf_eq_iff, R₂.pointOf_restrict, R₂.pointOf_objOf, R₂.pointOf_objOf,
      R₁.pointOf_eq_iff.2 hc₁Iso, R₁.pointOf_restrict]
    exact NatTrans.naturality_apply φ p.op (R₁.pointOf c₁')
  obtain ⟨i₂⟩ := hc₂Iso
  rw [← R₂w.pointOf_restrict p.op d₂', R₂w.pointOf_eq_iff]
  refine ⟨Iso.symm ?_⟩
  refine CategoricalPullback.mkIso (cpFstIso i₂) (Iso.refl _) ?_
  have hw2 := i₂.hom.w
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hw2
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hw2
  change ((nuMap X W M₂).app ⟨op Z⟩).toFunctor.map i₂.hom.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) p.op.toLoc c₂'.fst).hom ≫
    (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.map c₂'.iso.hom ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc c₂'.snd).inv =
    c₂Z.iso.hom ≫ (q.app ⟨op Z⟩).toFunctor.map i₂.hom.snd at hw2
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  dsimp only [d₂', d₂Z, cpFstIso, Iso.refl_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
  erw [(w.app ⟨op Z⟩).toFunctor.map_id, Category.comp_id]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hnat := (Cat.Hom.toNatIso (q.naturality p.op.toLoc)).inv.naturality
    (discIso (phi_snd_eq q φ hφ c₁')).hom
  have hStep : (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.map
      ((q.app ⟨op V'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁')).hom) =
      (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc c₂'.snd).inv ≫
        (q.app ⟨op Z⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.map p.op.toLoc).toFunctor.map
            (discIso (phi_snd_eq q φ hφ c₁')).hom) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc ⟨⟨a₀⟩⟩).hom := by
    apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc ⟨⟨a₀⟩⟩).inv).1
    repeat rw [Category.assoc]
    rw [Iso.hom_inv_id, Category.comp_id]
    erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    exact hnat
  erw [hStep]
  repeat erw [Category.assoc]
  have hw2' : ∀ {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z⟩}
      (k : (q.app ⟨op Z⟩).toFunctor.obj ((schemeStack U).toSchPseudofunctor.map p.op.toLoc |>.toFunctor.obj c₂'.snd) ⟶ Y),
      ((nuMap X W M₂).app ⟨op Z⟩).toFunctor.map i₂.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) p.op.toLoc c₂'.fst).hom ≫
        (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.map c₂'.iso.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso q p.op.toLoc c₂'.snd).inv ≫ k =
      c₂Z.iso.hom ≫ (q.app ⟨op Z⟩).toFunctor.map i₂.hom.snd ≫ k := by
    intro Y k
    have := congrArg (· ≫ k) hw2
    repeat erw [Category.assoc] at this
    exact this
  erw [hw2']
  have hdisc : i₂.hom.snd ≫
      ((schemeStack U).toSchPseudofunctor.map p.op.toLoc).toFunctor.map
        (discIso (phi_snd_eq q φ hφ c₁')).hom =
      (discIso (phi_snd_eq q φ hφ c₁Z)).hom := Discrete.hom_eq
  erw [← (q.app ⟨op Z⟩).toFunctor.map_comp_assoc, hdisc]
  dsimp only [eZ]
  repeat erw [Iso.trans_hom]
  repeat erw [Iso.symm_hom]
  repeat erw [Iso.trans_inv]
  repeat erw [Iso.symm_inv]
  repeat erw [CategoryTheory.Functor.mapIso_inv]
  repeat erw [Category.assoc]
  erw [(Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pπ.op.toLoc s₁).inv_hom_id, Category.comp_id]
  erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv,
    Pseudofunctor.yonedaPullbackNaturality_inv_toNatTrans_app,
    Pseudofunctor.mapComp'_eq_mapComp]
  rfl

private theorem glue_desc {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (R_UU : SpaceRep q q) (π_UU : EtalePresentation R_UU.space)
    (hπ_UU_et : Etale (yoneda.preimage (π_UU.a ≫ R_UU.toBase)))
    (m_pr₂ : StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U))
    (hm_pr₂_eq : m_pr₂ = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))))
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) (m_pr₂.vcomp q))
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (R₂w : SpaceRep (nuMap X W M₂)
      (pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)))
    (V' : Scheme.{u}) (π : V' ⟶ V) (a₀ : V' ⟶ U)
    (e₀ : ((pointTrans W.W.toStack.toSchPseudofunctor V
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op V'⟩).toFunctor.obj ⟨⟨π⟩⟩ ≅
      (q.app ⟨op V'⟩).toFunctor.obj ⟨⟨a₀⟩⟩)
    {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ V') (hp : p₁ ≫ π = p₂ ≫ π) :
    let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    let c₁' : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
      ⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
        Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩
    let c₂' := R₂.objOf (φ.app (op V') (R₁.pointOf c₁'))
    let d₂' : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w.app ⟨op V'⟩).toFunctor :=
      ⟨c₂'.fst, ⟨⟨π⟩⟩,
        c₂'.iso ≪≫ (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁')) ≪≫ e₀.symm⟩
    R₂w.space.map p₁.op (R₂w.pointOf d₂') = R₂w.space.map p₂.op (R₂w.pointOf d₂') := by
  dsimp only []
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  rw [glue_pull_d2 X W U q M₁ M₂ R₁ R₂ φ hφ V s₁ R₂w V' π a₀ e₀ p₁,
    glue_pull_d2 X W U q M₁ M₂ R₁ R₂ φ hφ V s₁ R₂w V' π a₀ e₀ p₂]
  let p : Z ⟶ V := p₁ ≫ π
  let s₁Z := (M₁.source.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj s₁
  let eZ₁ : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj s₁Z ≅
      (q.app ⟨op Z⟩).toFunctor.obj ⟨⟨p₁ ≫ a₀⟩⟩ :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) p.op.toLoc s₁ ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp π.op.toLoc p₁.op.toLoc)).app _) ≪≫
      (W.W.toStack.toSchPseudofunctor.map p₁.op.toLoc).toFunctor.mapIso e₀ ≪≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q p₁.op.toLoc ⟨⟨a₀⟩⟩).symm
  let eZ₂ : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map (p₂ ≫ π).op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op Z⟩).toFunctor.obj ⟨⟨p₂ ≫ a₀⟩⟩ :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (p₂ ≫ π).op.toLoc s₁ ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp π.op.toLoc p₂.op.toLoc)).app _) ≪≫
      (W.W.toStack.toSchPseudofunctor.map p₂.op.toLoc).toFunctor.mapIso e₀ ≪≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q p₂.op.toLoc ⟨⟨a₀⟩⟩).symm
  let eqS : s₁Z = (M₁.source.X.toSchPseudofunctor.map (p₂ ≫ π).op.toLoc).toFunctor.obj s₁ :=
    congrArg (fun m : Z ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hp
  let eZ₂' : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj s₁Z ≅
      (q.app ⟨op Z⟩).toFunctor.obj ⟨⟨p₂ ≫ a₀⟩⟩ :=
    ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.mapIso (eqToIso eqS) ≪≫ eZ₂
  obtain ⟨δ, hδ⟩ := cocycle_compat X W U q hq_et R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ Z s₁Z (p₁ ≫ a₀) (p₂ ≫ a₀) eZ₁ eZ₂'
  have hpt2 : R₁.pointOf
      (⟨s₁Z, ⟨⟨p₂ ≫ a₀⟩⟩, eZ₂'⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor) =
      R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map (p₂ ≫ π).op.toLoc).toFunctor.obj s₁,
        ⟨⟨p₂ ≫ a₀⟩⟩, eZ₂⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor) := by
    rw [R₁.pointOf_eq_iff]
    refine ⟨CategoricalPullback.mkIso (eqToIso eqS) (Iso.refl _) ?_⟩
    dsimp only [eZ₂', Iso.trans_hom, Iso.refl_hom, CategoryTheory.Functor.mapIso_hom]
    erw [(q.app ⟨op Z⟩).toFunctor.map_id, Category.comp_id]
  rw [R₂w.pointOf_eq_iff]
  let eqC : R₂.objOf (φ.app (op Z) (R₁.pointOf
      (⟨s₁Z, ⟨⟨p₂ ≫ a₀⟩⟩, eZ₂'⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor))) =
      R₂.objOf (φ.app (op Z) (R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map (p₂ ≫ π).op.toLoc).toFunctor.obj s₁,
        ⟨⟨p₂ ≫ a₀⟩⟩, eZ₂⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor))) :=
    congrArg (fun pt => R₂.objOf (φ.app (op Z) pt)) hpt2
  refine ⟨CategoricalPullback.mkIso (δ ≪≫ eqToIso (congrArg CategoricalPullback.fst eqC))
    (((ULift.upFunctor).mapIso (Discrete.eqToIso' hp))) ?_⟩
  have htr : ∀ (y₁ y₂ : R₂.space.obj (op Z)) (hy : y₁ = y₂),
      ((nuMap X W M₂).app ⟨op Z⟩).toFunctor.map
        (eqToIso (congrArg (fun y => (R₂.objOf y).fst) hy)).hom ≫
        (R₂.objOf y₂).iso.hom =
        (R₂.objOf y₁).iso.hom ≫ (q.app ⟨op Z⟩).toFunctor.map
          (eqToIso (congrArg (fun y => (R₂.objOf y).snd) hy)).hom := by
    rintro y₁ _ rfl; simp
  have htr_pt := htr _ _ (congrArg (φ.app (op Z)) hpt2)
  have hMapNat : ∀ {m₁ m₂ : Z ⟶ V} (hm : m₁ = m₂),
      ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map
        (eqToIso (congrArg (fun m : Z ⟶ V =>
          (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hm)).hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) m₂.op.toLoc s₁).hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) m₁.op.toLoc s₁).hom ≫
        (w.app ⟨op Z⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hm))).hom := by
    rintro m₁ _ rfl
    erw [((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map_id, Category.id_comp,
      show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (rfl : m₁ = m₁)))).hom = 𝟙 _ from Discrete.hom_eq,
      (w.app ⟨op Z⟩).toFunctor.map_id, Category.comp_id]
  have hMN := hMapNat hp
  simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  have hRHS : ((nuMap X W M₂).app ⟨op Z⟩).toFunctor.map
      (eqToIso (congrArg CategoricalPullback.fst eqC)).hom ≫
      (R₂.objOf _).iso.hom ≫
      (q.app ⟨op Z⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ _)).hom ≫
      eZ₂.inv ≫ (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (p₂ ≫ π).op.toLoc s₁).hom =
      (R₂.objOf _).iso.hom ≫
      (q.app ⟨op Z⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ _)).hom ≫
      eZ₂'.inv ≫ (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) p.op.toLoc s₁).hom ≫
        (w.app ⟨op Z⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hp))).hom := by
    rw [reassoc_of% htr_pt]
    congr 1
    simp only [Category.assoc]
    erw [← (q.app ⟨op Z⟩).toFunctor.map_comp_assoc]
    have hdeq : (eqToIso (congrArg (fun y => (R₂.objOf y).snd)
        (congrArg (φ.app (op Z)) hpt2))).hom ≫ (discIso (phi_snd_eq q φ hφ _)).hom =
        (discIso (phi_snd_eq q φ hφ _)).hom := Discrete.hom_eq
    rw [hdeq]
    congr 1
    dsimp only [eZ₂', Iso.trans_inv, CategoryTheory.Functor.mapIso_inv]
    rw [Category.assoc]
    congr 1
    apply (cancel_epi (((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map (eqToIso eqS).hom)).1
    erw [← ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map_comp_assoc, Iso.hom_inv_id,
      ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.map_id, Category.id_comp]
    exact hMN
  repeat erw [Category.assoc]
  erw [hRHS]
  have hFinal := congrArg (· ≫ (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) p.op.toLoc s₁).hom ≫
    (w.app ⟨op Z⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hp))).hom) hδ
  dsimp only [eZ₂', eZ₂, eZ₁] at hFinal ⊢
  repeat erw [Iso.trans_inv] at hFinal
  repeat erw [Iso.trans_inv]
  repeat erw [CategoryTheory.Functor.mapIso_inv] at hFinal
  repeat erw [CategoryTheory.Functor.mapIso_inv]
  repeat erw [Category.assoc] at hFinal
  repeat erw [Category.assoc]
  exact hFinal

private theorem glue_hw_d_mu {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (M₁ M₂ : normalizationDatum X W)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (d : CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor
      ((pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op V⟩).toFunctor)
    (hd_snd : pt (yoneda.obj V) d.snd = 𝟙 V)
    (Z' : Scheme.{u}) (g : Z' ⟶ V) :
    let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    let μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj d.fst ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
      d.iso ≪≫ (w.app ⟨op V⟩).toFunctor.mapIso (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd) ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _)
    (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map μ.hom =
      (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map d.iso.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc d.snd).inv ≫
        (w.app ⟨op Z'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (by
          show g ≫ pt (yoneda.obj V) d.snd = g
          rw [hd_snd, Category.comp_id])))).hom := by
  dsimp only
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp]
  congr 1
  have hnatD := (Cat.Hom.toNatIso (w.naturality g.op.toLoc)).inv.naturality
    (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd).hom
  have hmapIdW : (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      ((W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) =
      (Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc ⟨⟨𝟙 V⟩⟩).inv ≫
        (w.app ⟨op Z'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' (Category.comp_id g)))).hom := by
    have hru := W.W.toStack.toSchPseudofunctor.map₂_left_unitor g.op.toLoc
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom] at hru
    have hru' := congrArg (fun α => α.toNatTrans.app (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) hru
    have hDiscMap : ∀ {m₁ m₂ : Z' ⟶ V} (hm : m₁ = m₂),
        (w.app ⟨op Z'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hm))).hom =
          eqToHom (congrArg (fun m : Z' ⟶ V =>
            (W.W.toStack.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
              (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) hm) := by
      rintro m₁ _ rfl
      erw [show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (rfl : m₁ = m₁)))).hom = 𝟙 _ from Discrete.hom_eq,
        (w.app ⟨op Z'⟩).toFunctor.map_id]
      rfl
    apply (cancel_epi (Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc ⟨⟨𝟙 V⟩⟩).hom).1
    erw [Iso.hom_inv_id_assoc, hDiscMap (Category.comp_id g)]
    have heqApp : ∀ {C D : Cat} {F₁ F₂ : C ⟶ D} (heq : F₁ = F₂) (x : C),
        (eqToHom heq).toNatTrans.app x = eqToHom (by subst heq; rfl) := by
      rintro C D F₁ _ rfl x; rfl
    have hru'' := hru'.symm.trans (heqApp _ _)
    change (W.W.toStack.toSchPseudofunctor.mapComp (𝟙 ⟨op V⟩) g.op.toLoc).hom.toNatTrans.app _ ≫
      (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app _) ≫
      𝟙 _ = _ at hru''
    rw [Category.comp_id] at hru''
    erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app,
      Pseudofunctor.mapComp'_eq_mapComp]
    exact hru''
  erw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp]
  erw [hmapIdW, ← Category.assoc]
  have hStep : (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      ((w.app ⟨op V⟩).toFunctor.map (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd).hom) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc ⟨⟨𝟙 V⟩⟩).inv =
      (Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc d.snd).inv ≫
        (w.app ⟨op Z'⟩).toFunctor.map
          (((schemeStack V).toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd).hom) := by
    erw [Pseudofunctor.StrongTrans.naturalityObjIso_inv, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    exact hnatD
  rw [hStep]
  erw [Category.assoc (Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc d.snd).inv,
    ← (w.app ⟨op Z'⟩).toFunctor.map_comp]
  apply congrArg ((Pseudofunctor.StrongTrans.naturalityObjIso w g.op.toLoc d.snd).inv ≫ ·)
  apply congrArg (w.app ⟨op Z'⟩).toFunctor.map
  exact Discrete.hom_eq

private theorem glue_char_w {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (d : CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor
      ((pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op V⟩).toFunctor)
    (hd_snd : pt (yoneda.obj V) d.snd = 𝟙 V)
    (Z : Scheme.{u}) (f : Z ⟶ V) (a : Z ⟶ U)
    (e : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨a⟩⟩))
    (V' : Scheme.{u}) (π : V' ⟶ V) (a₀ : V' ⟶ U)
    (Z' : Scheme.{u}) (pZ : Z' ⟶ Z) (pV' : Z' ⟶ V') (hcomm : pZ ≫ f = pV' ≫ π)
    (eR : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pV' ≫ a₀⟩⟩)
    (hptR : R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩,
        ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun m : Z' ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hcomm)) ≪≫
          eR⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor) =
      R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩, eR⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor))
    (δ : (R₂.objOf (φ.app (op Z') (R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁, ⟨⟨pZ ≫ a⟩⟩,
        ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
          ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁) ≪≫
        TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₁) q pZ.op
          ⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor)))).fst ≅
      (R₂.objOf (φ.app (op Z') (R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩,
          ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun m : Z' ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hcomm)) ≪≫
            eR⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor)))).fst)
    (hδ : ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map δ.hom ≫
      (R₂.objOf (φ.app (op Z') (R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩,
          ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun m : Z' ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hcomm)) ≪≫
            eR⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor)))).iso.hom ≫
      (q.app ⟨op Z'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ _)).hom ≫
      (((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun m : Z' ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hcomm)) ≪≫
        eR).inv =
      (R₂.objOf (φ.app (op Z') (R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁, ⟨⟨pZ ≫ a⟩⟩,
          ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
            ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁) ≪≫
          TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₁) q pZ.op
            ⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor)))).iso.hom ≫
      (q.app ⟨op Z'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ _)).hom ≫
      (((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁) ≪≫
      TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₁) q pZ.op
        ⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩).inv)
    (iD : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₂)
        (pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁))
        (pZ ≫ f).op).obj d ≅
      (⟨(R₂.objOf (φ.app (op Z') (R₁.pointOf
          (⟨(M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩, eR⟩ :
            CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor)))).fst,
        ⟨⟨pV' ≫ π⟩⟩,
        (R₂.objOf (φ.app (op Z') (R₁.pointOf
          (⟨(M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩, eR⟩ :
            CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor)))).iso ≪≫
          (q.app ⟨op Z'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ _)) ≪≫
          eR.symm ≪≫ Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pV' ≫ π).op.toLoc s₁⟩ :
        CategoricalPullback ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor
          ((pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op Z'⟩).toFunctor)) :
    let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    let s₂ : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩ := d.fst
    let μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂ ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
      d.iso ≪≫ (w.app ⟨op V⟩).toFunctor.mapIso (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd) ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _)
    let s₁Z' := (M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁
    let eL : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ≅
        (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pZ ≫ a⟩⟩ :=
      ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁) ≪≫
      TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₁) q pZ.op
        ⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩
    let c₁L : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
      ⟨s₁Z', ⟨⟨pZ ≫ a⟩⟩, eL⟩
    Nonempty (R₂.objOf (φ.app (op Z') (R₁.pointOf c₁L)) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₂) q pZ.op).obj
        (⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₂, ⟨⟨a⟩⟩,
          TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₂) (nuMap X W M₁) f.op
            ⟨s₂, s₁, μ⟩ ≪≫ e⟩ :
          CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor)) := by
  dsimp only
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  let s₂ : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩ := d.fst
  let μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂ ≅
      ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
    d.iso ≪≫ (w.app ⟨op V⟩).toFunctor.mapIso (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd) ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _)
  let s₁Z' := (M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁
  let eL : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ≅
      (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pZ ≫ a⟩⟩ :=
    ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
      ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁) ≪≫
    TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₁) q pZ.op
      ⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩
  let c₁L : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
    ⟨s₁Z', ⟨⟨pZ ≫ a⟩⟩, eL⟩
  let eqS : s₁Z' = (M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁ :=
    congrArg (fun m : Z' ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hcomm
  let eR' : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ≅
      (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pV' ≫ a₀⟩⟩ :=
    ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso (eqToIso eqS) ≪≫ eR
  let c₁R : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
    ⟨(M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩, eR⟩
  let c₁R' : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
    ⟨s₁Z', ⟨⟨pV' ≫ a₀⟩⟩, eR'⟩
  let eqC : R₂.objOf (φ.app (op Z') (R₁.pointOf c₁R')) =
      R₂.objOf (φ.app (op Z') (R₁.pointOf c₁R)) :=
    congrArg (fun pt => R₂.objOf (φ.app (op Z') pt)) hptR
  refine ⟨CategoricalPullback.mkIso
    (δ ≪≫ eqToIso (congrArg CategoricalPullback.fst eqC) ≪≫
      (cpFstIso iD).symm ≪≫
      ((Cat.Hom.toNatIso (M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₂))
    (discIso (phi_snd_eq q φ hφ c₁L)) ?_⟩
  have htr : ∀ (y₁ y₂ : R₂.space.obj (op Z')) (hy : y₁ = y₂),
      ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map
        (eqToIso (congrArg (fun y => (R₂.objOf y).fst) hy)).hom ≫
        (R₂.objOf y₂).iso.hom =
        (R₂.objOf y₁).iso.hom ≫ (q.app ⟨op Z'⟩).toFunctor.map
          (eqToIso (congrArg (fun y => (R₂.objOf y).snd) hy)).hom := by
    rintro y₁ _ rfl; simp
  have htr_pt := htr _ _ (congrArg (φ.app (op Z')) hptR)
  have hMapNat : ∀ {m₁ m₂ : Z' ⟶ V} (hm : m₁ = m₂),
      ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map
        (eqToIso (congrArg (fun m : Z' ⟶ V =>
          (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hm)).hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) m₂.op.toLoc s₁).hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) m₁.op.toLoc s₁).hom ≫
        (w.app ⟨op Z'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hm))).hom := by
    rintro m₁ _ rfl
    erw [((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map_id, Category.id_comp,
      show (((ULift.upFunctor).mapIso (Discrete.eqToIso' (rfl : m₁ = m₁)))).hom = 𝟙 _ from Discrete.hom_eq,
      (w.app ⟨op Z'⟩).toFunctor.map_id, Category.comp_id]
  have hMN := hMapNat hcomm
  have hwD := iD.inv.w
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}] at hwD
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hwD
  change ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map iD.inv.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (pZ ≫ f).op.toLoc s₂).hom ≫
    (W.W.toStack.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.map d.iso.hom ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso w (pZ ≫ f).op.toLoc d.snd).inv =
    ((R₂.objOf _).iso.hom ≫ (q.app ⟨op Z'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁R)).hom ≫
      eR.inv ≫ (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pV' ≫ π).op.toLoc s₁).hom) ≫
    (w.app ⟨op Z'⟩).toFunctor.map iD.inv.snd at hwD
  have hw_d_μ := glue_hw_d_mu X W M₁ M₂ V s₁ d hd_snd Z' (pZ ≫ f)
  have hnc₂ := cat_strongTrans_nat_comp_app (nuMap X W M₂) f.op.toLoc pZ.op.toLoc s₂
  have hnc₁ := cat_strongTrans_nat_comp_app (nuMap X W M₁) f.op.toLoc pZ.op.toLoc s₁
  have hμe : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₂) (nuMap X W M₁) f.op
        ⟨s₂, s₁, μ⟩ ≪≫ e) =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂ ≪≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso μ ≪≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e) := by
    ext
    simp only [TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv, Category.assoc]
    rfl
  erw [hμe]
  dsimp only [CategoricalPullback.mkIso, Iso.trans_hom, Iso.symm_hom]
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
  erw [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  change ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map
      (δ.hom ≫ (eqToIso (congrArg CategoricalPullback.fst eqC)).hom ≫ iD.inv.fst ≫
        (M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app s₂) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) pZ.op.toLoc _).hom ≫
    (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
      ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂).hom ≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map μ.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv ≫ e.hom) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso q pZ.op.toLoc ⟨⟨a⟩⟩).inv =
    (R₂.objOf (φ.app (op Z') (R₁.pointOf c₁L))).iso.hom ≫
      (q.app ⟨op Z'⟩).toFunctor.map (discIso (phi_snd_eq q φ hφ c₁L)).hom
  erw [((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map_comp,
    ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map_comp,
    ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map_comp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hStep2 : ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map
      ((M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app s₂) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) pZ.op.toLoc _).hom ≫
      (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂).hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (pZ ≫ f).op.toLoc s₂).hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂) := by
    erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom]
    exact hnc₂.symm
  have hStep2' : ∀ {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z'⟩}
      (k : (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂)) ⟶ Y),
      ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor.map
        ((M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app s₂) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) pZ.op.toLoc _).hom ≫
        (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂).hom ≫ k =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (pZ ≫ f).op.toLoc s₂).hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂) ≫ k := by
    intro Y k
    have := congrArg (· ≫ k) hStep2
    repeat erw [Category.assoc] at this
    exact this
  repeat erw [Category.assoc]
  erw [hStep2']
  have hNatMapComp : (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
      (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂) ≫
      (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map μ.hom) =
      (W.W.toStack.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.map μ.hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) :=
    ((W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.naturality μ.hom).symm
  have hNatMapComp' : ∀ {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z'⟩}
      (k : (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) ⟶ Y),
      (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
        (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂) ≫
      (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map μ.hom) ≫ k =
      (W.W.toStack.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.map μ.hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) ≫ k := by
    intro Y k
    have := congrArg (· ≫ k) hNatMapComp
    repeat erw [Category.assoc] at this
    exact this
  erw [hNatMapComp', hw_d_μ]
  repeat erw [Category.assoc]
  have hwD' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z'⟩}
      (k : (w.app ⟨op Z'⟩).toFunctor.obj ((schemeStack V).toSchPseudofunctor.map (pZ ≫ f).op.toLoc |>.toFunctor.obj d.snd) ⟶ Y) => by
    have h := congrArg (· ≫ k) hwD
    repeat erw [Category.assoc] at h
    exact h
  erw [hwD']
  have hMapCompE : (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
      (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) ≫
      (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv ≫
      (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map e.hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q pZ.op.toLoc ⟨⟨a⟩⟩).inv =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pZ ≫ f).op.toLoc s₁).inv ≫ eL.hom := by
    apply (cancel_epi (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pZ ≫ f).op.toLoc s₁).hom).1
    erw [Iso.hom_inv_id_assoc]
    dsimp only [eL, TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom]
    have hnc₁' : (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pZ ≫ f).op.toLoc s₁).hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) =
        ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map
          ((M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc).hom.toNatTrans.app s₁) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) pZ.op.toLoc _).hom ≫
        (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).hom := by
      erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        Pseudofunctor.StrongTrans.naturalityObjIso_hom]
      exact hnc₁
    have hnc₁'' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z'⟩}
        (k : (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) ⟶ Y) => by
      have h := congrArg (· ≫ k) hnc₁'
      repeat erw [Category.assoc] at h
      exact h
    erw [hnc₁'']
    repeat erw [Category.assoc]
    erw [← (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map_comp_assoc,
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).hom_inv_id,
      (W.W.toStack.toSchPseudofunctor.map pZ.op.toLoc).toFunctor.map_id, Category.id_comp,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    rfl
  have hdiscW : iD.inv.snd ≫ (((ULift.upFunctor).mapIso (Discrete.eqToIso' (by
      show (pZ ≫ f) ≫ pt (yoneda.obj V) d.snd = pZ ≫ f
      rw [hd_snd, Category.comp_id])))).hom =
      (((ULift.upFunctor).mapIso (Discrete.eqToIso' hcomm))).inv := Discrete.hom_eq
  erw [← (w.app ⟨op Z'⟩).toFunctor.map_comp_assoc, hdiscW]
  erw [hMapCompE]
  have hBack : (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pV' ≫ π).op.toLoc s₁).hom ≫
      (w.app ⟨op Z'⟩).toFunctor.map (((ULift.upFunctor).mapIso (Discrete.eqToIso' hcomm))).inv ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pZ ≫ f).op.toLoc s₁).inv =
      ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map (eqToIso eqS).inv := by
    apply (cancel_epi (((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map (eqToIso eqS).hom)).1
    rw [← ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map_comp, Iso.hom_inv_id,
      ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.map_id]
    erw [reassoc_of% hMN, Category.assoc, ← (w.app ⟨op Z'⟩).toFunctor.map_comp_assoc, Iso.hom_inv_id,
      (w.app ⟨op Z'⟩).toFunctor.map_id, Category.id_comp, Iso.hom_inv_id]
  have hBack' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z'⟩}
      (k : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ⟶ Y) => by
    have t := congrArg (· ≫ k) hBack
    repeat erw [Category.assoc] at t
    exact t
  erw [hBack', reassoc_of% htr_pt]
  have hdeq : (eqToIso (congrArg (fun y => (R₂.objOf y).snd)
      (congrArg (φ.app (op Z')) hptR))).hom ≫ (discIso (phi_snd_eq q φ hφ c₁R)).hom =
      (discIso (phi_snd_eq q φ hφ c₁R')).hom := Discrete.hom_eq
  erw [← (q.app ⟨op Z'⟩).toFunctor.map_comp_assoc, hdeq]
  erw [Iso.trans_inv, CategoryTheory.Functor.mapIso_inv] at hδ
  have hSimp' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Z'⟩}
      (k : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ⟶ Y) => by
    have t := congrArg (· ≫ k) hδ
    repeat erw [Category.assoc] at t
    exact t
  erw [hSimp']
  dsimp only [eL, Iso.trans_hom]
  repeat erw [Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

private theorem glue_obj_char_step {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (R_UU : SpaceRep q q) (π_UU : EtalePresentation R_UU.space)
    (hπ_UU_et : Etale (yoneda.preimage (π_UU.a ≫ R_UU.toBase)))
    (m_pr₂ : StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U))
    (hm_pr₂_eq : m_pr₂ = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))))
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) (m_pr₂.vcomp q))
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (R₂w : SpaceRep (nuMap X W M₂)
      (pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)))
    (V' : Scheme.{u}) (π : V' ⟶ V) (hπ_et : Etale π) (hπ_surj : Surjective π)
    (a₀ : V' ⟶ U)
    (e₀ : ((pointTrans W.W.toStack.toSchPseudofunctor V
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op V'⟩).toFunctor.obj ⟨⟨π⟩⟩ ≅
      (q.app ⟨op V'⟩).toFunctor.obj ⟨⟨a₀⟩⟩)
    (y : R₂w.space.obj (op V))
    (hyπ : R₂w.space.map π.op y =
      R₂w.pointOf (⟨(R₂.objOf (φ.app (op V') (R₁.pointOf
          (⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
            Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩ :
            CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor)))).fst,
        ⟨⟨π⟩⟩,
        (R₂.objOf (φ.app (op V') (R₁.pointOf
          (⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
            Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩ :
            CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor)))).iso ≪≫
          (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ _)) ≪≫ e₀.symm⟩ :
        CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor
          ((pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)).app ⟨op V'⟩).toFunctor))
    (hd_snd : pt (yoneda.obj V) (R₂w.objOf y).snd = 𝟙 V)
    (Z : Scheme.{u}) (f : Z ⟶ V) (a : Z ⟶ U)
    (e : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨a⟩⟩)) :
    let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    let d := R₂w.objOf y
    let s₂ : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩ := d.fst
    let μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂ ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
      d.iso ≪≫ (w.app ⟨op V⟩).toFunctor.mapIso (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd) ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _)
    φ.app (op Z) (R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor)) =
    R₂.pointOf
      (⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₂, ⟨⟨a⟩⟩,
        Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂ ≪≫
          (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso μ ≪≫
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e⟩ :
        CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor) := by
  classical
  dsimp only
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  let c₁' : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
    ⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
      Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩
  let c₂' := R₂.objOf (φ.app (op V') (R₁.pointOf c₁'))
  let d₂' : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w.app ⟨op V'⟩).toFunctor :=
    ⟨c₂'.fst, ⟨⟨π⟩⟩,
      c₂'.iso ≪≫ (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁')) ≪≫ e₀.symm⟩
  let x' : R₂w.space.obj (op V') := R₂w.pointOf d₂'
  have hPull_d₂' := fun {Z' : Scheme.{u}} (p : Z' ⟶ V') =>
    glue_pull_d2 X W U q M₁ M₂ R₁ R₂ φ hφ V s₁ R₂w V' π a₀ e₀ p
  let d := R₂w.objOf y
  let s₂ : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩ := d.fst
  let μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂ ≅
      ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
    d.iso ≪≫ (w.app ⟨op V⟩).toFunctor.mapIso (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd) ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _)
  -- Prove `hCharPull` for `(s₂, μ)`
  let Z' : Scheme.{u} := pullback f π
  let pZ : Z' ⟶ Z := pullback.fst f π
  let pV' : Z' ⟶ V' := pullback.snd f π
  have : Etale pZ := MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback f π).flip hπ_et
  have : Surjective pZ := MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback f π).flip hπ_surj
  have hcomm : pZ ≫ f = pV' ≫ π := pullback.condition
  apply fppf_sep R₂.space R₂.isAlgebraicSpace pZ
  -- LHS pulled back along `pZ` = `φ`-image of `(pZ ≫ f)^* s₁` along `pZ ≫ a`
  let s₁Z' := (M₁.source.X.toSchPseudofunctor.map (pZ ≫ f).op.toLoc).toFunctor.obj s₁
  let eL : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ≅
      (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pZ ≫ a⟩⟩ :=
    ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso
      ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁) ≪≫
    TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₁) q pZ.op
      ⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩
  let c₁L : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
    ⟨s₁Z', ⟨⟨pZ ≫ a⟩⟩, eL⟩
  have hLHS : R₂.space.map pZ.op (φ.app (op Z) (R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor))) =
      φ.app (op Z') (R₁.pointOf c₁L) := by
    rw [← NatTrans.naturality_apply φ pZ.op _, ← R₁.pointOf_restrict pZ.op]
    congr 1
    rw [R₁.pointOf_eq_iff]
    refine ⟨Iso.symm ?_⟩
    refine CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc pZ.op.toLoc)).app s₁)
      (Iso.refl _) ?_
    repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
    dsimp only [c₁L, eL, TauCeti.Stack.twoFiberProduct.mapIso]
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_hom,
      Iso.refl_hom, (q.app ⟨op Z'⟩).toFunctor.map_id, Category.comp_id]
    rfl
  -- RHS pulled back along `pZ`: relates via `R₂w.space.map pZ.op (R₂w.space.map f.op y) = R₂w.space.map pV'.op x'`
  have hy_comm : R₂w.space.map (pZ ≫ f).op y = R₂w.space.map pV'.op x' := by
    rw [hcomm, op_comp, R₂w.space.map_comp, types_comp_apply, hyπ]
  rw [hPull_d₂' pV'] at hy_comm
  let eR : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pV' ≫ a₀⟩⟩ :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pV' ≫ π).op.toLoc s₁ ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp π.op.toLoc pV'.op.toLoc)).app _) ≪≫
      (W.W.toStack.toSchPseudofunctor.map pV'.op.toLoc).toFunctor.mapIso e₀ ≪≫
      (Pseudofunctor.StrongTrans.naturalityObjIso q pV'.op.toLoc ⟨⟨a₀⟩⟩).symm
  let eqS : s₁Z' = (M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁ :=
    congrArg (fun m : Z' ⟶ V => (M₁.source.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj s₁) hcomm
  let eR' : ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.obj s₁Z' ≅
      (q.app ⟨op Z'⟩).toFunctor.obj ⟨⟨pV' ≫ a₀⟩⟩ :=
    ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor.mapIso (eqToIso eqS) ≪≫ eR
  let c₁R : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
    ⟨(M₁.source.X.toSchPseudofunctor.map (pV' ≫ π).op.toLoc).toFunctor.obj s₁, ⟨⟨pV' ≫ a₀⟩⟩, eR⟩
  let c₁R' : CategoricalPullback ((nuMap X W M₁).app ⟨op Z'⟩).toFunctor (q.app ⟨op Z'⟩).toFunctor :=
    ⟨s₁Z', ⟨⟨pV' ≫ a₀⟩⟩, eR'⟩
  have hptR : R₁.pointOf c₁R' = R₁.pointOf c₁R := by
    rw [R₁.pointOf_eq_iff]
    exact ⟨CategoricalPullback.mkIso (eqToIso eqS) (Iso.refl _) (by
      dsimp only [eR', Iso.trans_hom, Iso.refl_hom, CategoryTheory.Functor.mapIso_hom]
      erw [(q.app ⟨op Z'⟩).toFunctor.map_id, Category.comp_id]
      rfl)⟩
  -- By `cocycle_compat X W U q hq_et R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R'`, `c₂L := R₂.objOf (φ(c₁L))` and `c₂R' := R₂.objOf (φ(c₁R'))` are isomorphic over `M₁.nu(s₁Z')`
  obtain ⟨δ, hδ⟩ := cocycle_compat X W U q hq_et R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ Z' s₁Z' (pZ ≫ a) (pV' ≫ a₀) eL eR'
  -- From `hy_comm`, `map_{pZ ≫ f} d` is isomorphic to `d₂Z'` (whose `fst` is `c₂R.fst`)
  have hd_iso : Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (nuMap X W M₂) w (pZ ≫ f).op).obj d ≅
      (⟨(R₂.objOf (φ.app (op Z') (R₁.pointOf c₁R))).fst, ⟨⟨pV' ≫ π⟩⟩,
        (R₂.objOf (φ.app (op Z') (R₁.pointOf c₁R))).iso ≪≫
          (q.app ⟨op Z'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁R)) ≪≫
          eR.symm ≪≫ Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (pV' ≫ π).op.toLoc s₁⟩ :
        CategoricalPullback ((nuMap X W M₂).app ⟨op Z'⟩).toFunctor (w.app ⟨op Z'⟩).toFunctor)) := by
    rw [← R₂w.pointOf_eq_iff, R₂w.pointOf_restrict, R₂w.pointOf_objOf]
    exact hy_comm
  obtain ⟨iD⟩ := hd_iso
  rw [hLHS, ← R₂.pointOf_restrict pZ.op, ← R₂.pointOf_objOf (φ.app (op Z') (R₁.pointOf c₁L)),
    R₂.pointOf_eq_iff]
  have hμe : (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂ ≪≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso μ ≪≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e) =
      TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (nuMap X W M₂) (nuMap X W M₁) f.op
        ⟨s₂, s₁, μ⟩ ≪≫ e := by
    ext
    simp only [TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv, Category.assoc]
    rfl
  rw [hμe]
  exact glue_char_w X W U q M₁ M₂ R₁ R₂ φ hφ V s₁ d hd_snd Z f a e V' π a₀ Z' pZ pV' hcomm eR hptR δ hδ iD

private theorem glue_obj_and_char {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hq_surj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (R_UU : SpaceRep q q) (π_UU : EtalePresentation R_UU.space)
    (hπ_UU_et : Etale (yoneda.preimage (π_UU.a ≫ R_UU.toBase)))
    (m_pr₂ : StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U))
    (hm_pr₂_eq : m_pr₂ = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))))
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) (m_pr₂.vcomp q))
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase)
    (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) :
    ∃ (s₂ : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩)
      (μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂ ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁),
      ∀ (Z : Scheme.{u}) (f : Z ⟶ V) (a : Z ⟶ U)
        (e : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
          ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
          (q.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨a⟩⟩)),
        φ.app (op Z) (R₁.pointOf
          (⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩ :
            CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor)) =
        R₂.pointOf
          (⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₂, ⟨⟨a⟩⟩,
            Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc s₂ ≪≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso μ ≪≫
              (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e⟩ :
            CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor) := by
  classical
  let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
  obtain ⟨R₂w0, -⟩ := M₂.finite.2.2 V w
  let R₂w : SpaceRep (nuMap X W M₂) w := R₂w0
  obtain ⟨V', π, hπ_et, hπ_surj, a₀, ⟨e₀⟩⟩ := atlas_cover X W U q hq_et hq_surj V w
  let c₁' : CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor :=
    ⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a₀⟩⟩,
      Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁ ≪≫ e₀⟩
  let c₂' := R₂.objOf (φ.app (op V') (R₁.pointOf c₁'))
  let d₂' : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w.app ⟨op V'⟩).toFunctor :=
    ⟨c₂'.fst, ⟨⟨π⟩⟩,
      c₂'.iso ≪≫ (q.app ⟨op V'⟩).toFunctor.mapIso (discIso (phi_snd_eq q φ hφ c₁')) ≪≫ e₀.symm⟩
  let x' : R₂w.space.obj (op V') := R₂w.pointOf d₂'
  have hDesc : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ V'), p₁ ≫ π = p₂ ≫ π →
      R₂w.space.map p₁.op x' = R₂w.space.map p₂.op x' :=
    fun p₁ p₂ hp => glue_desc X W U q hq_et R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ V s₁ R₂w V' π a₀ e₀ p₁ p₂ hp
  obtain ⟨y, hyπ, _⟩ := fppf_glue R₂w.space R₂w.isAlgebraicSpace π x' hDesc
  let d := R₂w.objOf y
  have hd_snd : pt (yoneda.obj V) d.snd = 𝟙 V := by
    apply fppf_sep (yoneda.obj V) (IsAlgebraicSpace.yoneda_obj V) π
    change π ≫ R₂w.toBase.app (op V) y = π ≫ 𝟙 V
    have h1 : (yoneda.obj V).map π.op (R₂w.toBase.app (op V) y) =
        R₂w.toBase.app (op V') (R₂w.space.map π.op y) :=
      (NatTrans.naturality_apply R₂w.toBase π.op y).symm
    change (yoneda.obj V).map π.op (R₂w.toBase.app (op V) y) = π ≫ 𝟙 V
    rw [h1, hyπ]
    obtain ⟨ed⟩ := R₂w.pointOf_eq_iff.1 (R₂w.pointOf_objOf x')
    exact (hom_eq (yoneda.obj V) ed.hom.snd).trans (Category.comp_id π).symm
  let s₂ : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩ := d.fst
  let μ : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s₂ ≅
      ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
    d.iso ≪≫ (w.app ⟨op V⟩).toFunctor.mapIso (discIso (y := (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op V⟩ from ⟨⟨𝟙 V⟩⟩)) hd_snd) ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _)
  exact ⟨s₂, μ, fun Z f a e =>
    glue_obj_char_step X W U q hq_et R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ
      V s₁ R₂w V' π hπ_et hπ_surj a₀ e₀ y hyπ hd_snd Z f a e⟩

private theorem build_map_exists {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hq_surj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space)
    (obj : (V : Scheme.{u}) → M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩ →
      M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (iso : (V : Scheme.{u}) → (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) →
      ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁) ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    (hCharPull : ∀ (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
      (Z : Scheme.{u}) (f : Z ⟶ V) (a : Z ⟶ U)
      (e : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
        ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
        (q.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨a⟩⟩)),
      φ.app (op Z) (R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor)) =
      R₂.pointOf
        (⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (obj V s₁), ⟨⟨a⟩⟩,
          Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁) ≪≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (iso V s₁) ≪≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e⟩ :
          CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor))
    (V : Scheme.{u}) {s₁ s₁' : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩} (γ : s₁ ⟶ s₁') :
    ∃ δ : obj V s₁ ⟶ obj V s₁',
      ((nuMap X W M₂).app ⟨op V⟩).toFunctor.map δ ≫ (iso V s₁').hom =
        (iso V s₁).hom ≫ ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map γ := by
  classical
  have : IsGroupoid (M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) := M₁.source.X.isGroupoid V
  have : IsIso γ := IsGroupoid.all_isIso γ
  let w' := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁')
  obtain ⟨R₂w'0, -⟩ := M₂.finite.2.2 V w'
  let R₂w' : SpaceRep (nuMap X W M₂) w' := R₂w'0
  let d₁ : CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (w'.app ⟨op V⟩).toFunctor :=
    ⟨obj V s₁, ⟨⟨𝟙 V⟩⟩,
      iso V s₁ ≪≫ ((nuMap X W M₁).app ⟨op V⟩).toFunctor.mapIso (asIso γ) ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
  let d₂ : CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (w'.app ⟨op V⟩).toFunctor :=
    ⟨obj V s₁', ⟨⟨𝟙 V⟩⟩,
      iso V s₁' ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
  suffices hpt : R₂w'.pointOf d₁ = R₂w'.pointOf d₂ by
    obtain ⟨i⟩ := R₂w'.pointOf_eq_iff.1 hpt
    refine ⟨i.hom.fst, ?_⟩
    have hw := i.hom.w
    have hsnd : i.hom.snd = 𝟙 _ := Discrete.hom_eq
    rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
    change ((nuMap X W M₂).app ⟨op V⟩).toFunctor.map i.hom.fst ≫
      (iso V s₁').hom ≫ ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv =
      (iso V s₁).hom ≫ ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map γ ≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv at hw
    apply (cancel_mono (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app
      (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁')).inv)).1
    repeat rw [Category.assoc]
    exact hw
  obtain ⟨V', π, hπ_et, hπ_surj, a, ⟨e⟩⟩ := atlas_cover X W U q hq_et hq_surj V w'
  apply fppf_sep R₂w'.space R₂w'.isAlgebraicSpace π
  rw [← R₂w'.pointOf_restrict π.op d₁, ← R₂w'.pointOf_restrict π.op d₂, R₂w'.pointOf_eq_iff]
  let e' : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁') ≅
      (q.app ⟨op V'⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁' ≪≫ e
  let e₁ : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op V'⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
    ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.mapIso
      ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.mapIso (asIso γ)) ≪≫ e'
  have hR₁Eq : R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e₁⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor) =
      R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁', ⟨⟨a⟩⟩, e'⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor) := by
    rw [R₁.pointOf_eq_iff]
    exact ⟨CategoricalPullback.mkIso
      ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.mapIso (asIso γ))
      (Iso.refl _) (by dsimp only [e₁, Iso.trans_hom, Iso.refl_hom, CategoryTheory.Functor.mapIso_hom]; erw [CategoryTheory.Functor.map_id, Category.comp_id])⟩
  have hR₂Eq := congrArg (φ.app (op V')) hR₁Eq
  rw [hCharPull V s₁ V' π a e₁, hCharPull V s₁' V' π a e', R₂.pointOf_eq_iff] at hR₂Eq
  obtain ⟨j⟩ := hR₂Eq
  refine ⟨CategoricalPullback.mkIso (cpFstIso j) (Iso.refl _) ?_⟩
  have hwj := j.hom.w
  have hsnd : j.hom.snd = 𝟙 _ := Discrete.hom_eq
  rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hwj
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  change ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map j.hom.fst ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc (obj V s₁')).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      ((iso V s₁').hom ≫ ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso w' π.op.toLoc ⟨⟨𝟙 V⟩⟩).inv =
    ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc (obj V s₁)).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((iso V s₁).hom ≫ ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map γ ≫
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso w' π.op.toLoc ⟨⟨𝟙 V⟩⟩).inv) ≫ (w'.app ⟨op V'⟩).toFunctor.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso w' π.op.toLoc ⟨⟨𝟙 V⟩⟩).hom).1
  repeat erw [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  repeat erw [CategoryTheory.Functor.map_comp]
  apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
    ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom)).1
  repeat erw [Category.assoc]
  erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  apply (cancel_mono e.hom).1
  have hCancel : ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map j.hom.fst ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc (obj V s₁')).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map (iso V s₁').hom ≫ e.hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc (obj V s₁)).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map (iso V s₁).hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁).inv ≫
      ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map
        ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.map γ) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁').hom ≫ e.hom := by
    dsimp only [e', e₁] at hwj
    repeat erw [Iso.trans_hom] at hwj
    repeat erw [Iso.symm_hom] at hwj
    repeat erw [CategoryTheory.Functor.mapIso_hom] at hwj
    repeat erw [asIso_hom] at hwj
    repeat erw [Category.assoc] at hwj
    erw [Iso.inv_hom_id_assoc] at hwj
    exact hwj
  repeat erw [Category.assoc]
  erw [hCancel]
  repeat erw [Category.assoc]
  have hnatγ : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map
      ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.map γ) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁').hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.map γ) := by
    erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
    exact (Cat.Hom.toNatIso ((nuMap X W M₁).naturality π.op.toLoc)).hom.naturality γ
  have hnatγ' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V'⟩}
      (k : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁') ⟶ Y) => by
    have h := congrArg (· ≫ k) hnatγ
    repeat erw [Category.assoc] at h
    exact h
  erw [hnatγ', Iso.inv_hom_id_assoc]
  erw [Category.id_comp,
    ← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp_assoc
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv,
    Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
    Category.id_comp]

private theorem build_nat_exists {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hq_surj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space)
    (obj : (V : Scheme.{u}) → M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩ →
      M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩)
    (iso : (V : Scheme.{u}) → (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) →
      ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁) ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)
    (hCharPull : ∀ (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
      (Z : Scheme.{u}) (f : Z ⟶ V) (a : Z ⟶ U)
      (e : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
        ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
        (q.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨a⟩⟩)),
      φ.app (op Z) (R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor)) =
      R₂.pointOf
        (⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (obj V s₁), ⟨⟨a⟩⟩,
          Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁) ≪≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (iso V s₁) ≪≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e⟩ :
          CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor))
    {V V' : Scheme.{u}} (f : V' ⟶ V)
    (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) :
    ∃ n : obj V' ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
        (M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (obj V s₁),
      ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map n.hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁)).hom ≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (iso V s₁).hom =
      (iso V' ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁)).hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).hom := by
  classical
  let s₁' := (M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁
  let w' := pointTrans W.W.toStack.toSchPseudofunctor V' (((nuMap X W M₁).app ⟨op V'⟩).toFunctor.obj s₁')
  obtain ⟨R₂w'0, -⟩ := M₂.finite.2.2 V' w'
  let R₂w' : SpaceRep (nuMap X W M₂) w' := R₂w'0
  let d₁ : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w'.app ⟨op V'⟩).toFunctor :=
    ⟨obj V' s₁', ⟨⟨𝟙 V'⟩⟩,
      iso V' s₁' ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).symm⟩
  let d₂ : CategoricalPullback ((nuMap X W M₂).app ⟨op V'⟩).toFunctor (w'.app ⟨op V'⟩).toFunctor :=
    ⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (obj V s₁), ⟨⟨𝟙 V'⟩⟩,
      Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁) ≪≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (iso V s₁) ≪≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).symm⟩
  suffices hpt : R₂w'.pointOf d₁ = R₂w'.pointOf d₂ by
    obtain ⟨i⟩ := R₂w'.pointOf_eq_iff.1 hpt
    refine ⟨cpFstIso i, ?_⟩
    have hw := i.hom.w
    have hsnd : i.hom.snd = 𝟙 _ := Discrete.hom_eq
    rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
    change ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map i.hom.fst ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁)).hom ≫
      (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (iso V s₁).hom ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv ≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).inv =
      (iso V' s₁').hom ≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).inv at hw
    have h1 : ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map i.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁)).hom ≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (iso V s₁).hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv = (iso V' s₁').hom := by
      apply (cancel_mono (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app
        (((nuMap X W M₁).app ⟨op V'⟩).toFunctor.obj s₁')).inv)).1
      repeat rw [Category.assoc]
      exact hw
    apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv).1
    simpa [cpFstIso, Category.assoc] using h1
  obtain ⟨V'', π, hπ_et, hπ_surj, a, ⟨e⟩⟩ := atlas_cover X W U q hq_et hq_surj V' w'
  apply fppf_sep R₂w'.space R₂w'.isAlgebraicSpace π
  rw [← R₂w'.pointOf_restrict π.op d₁, ← R₂w'.pointOf_restrict π.op d₂, R₂w'.pointOf_eq_iff]
  let e₁ : ((nuMap X W M₁).app ⟨op V''⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁') ≅
      (q.app ⟨op V''⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
    Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s₁' ≪≫ e
  let e₂ : ((nuMap X W M₁).app ⟨op V''⟩).toFunctor.obj
      ((M₁.source.X.toSchPseudofunctor.map (π ≫ f).op.toLoc).toFunctor.obj s₁) ≅
      (q.app ⟨op V''⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
    ((nuMap X W M₁).app ⟨op V''⟩).toFunctor.mapIso
      ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc)).app s₁) ≪≫ e₁
  have hR₁Eq : R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s₁', ⟨⟨a⟩⟩, e₁⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V''⟩).toFunctor (q.app ⟨op V''⟩).toFunctor) =
      R₁.pointOf
      (⟨(M₁.source.X.toSchPseudofunctor.map (π ≫ f).op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e₂⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V''⟩).toFunctor (q.app ⟨op V''⟩).toFunctor) := by
    rw [R₁.pointOf_eq_iff]
    refine ⟨Iso.symm ?_⟩
    refine CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc)).app s₁)
      (Iso.refl _) ?_
    dsimp only [e₂, Iso.trans_hom, Iso.refl_hom, CategoryTheory.Functor.mapIso_hom]
    erw [(q.app ⟨op V''⟩).toFunctor.map_id, Category.comp_id]
    rfl
  have hR₂Eq := congrArg (φ.app (op V'')) hR₁Eq
  rw [hCharPull V' s₁' V'' π a e₁, hCharPull V s₁ V'' (π ≫ f) a e₂, R₂.pointOf_eq_iff] at hR₂Eq
  obtain ⟨j⟩ := hR₂Eq
  refine ⟨CategoricalPullback.mkIso
    ((cpFstIso j) ≪≫
      ((Cat.Hom.toNatIso (M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc)).app (obj V s₁)))
    (Iso.refl _) ?_⟩
  have hwj := j.hom.w
  have hsnd : j.hom.snd = 𝟙 _ := Discrete.hom_eq
  rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hwj
  have hnc₂ := cat_strongTrans_nat_comp_app (nuMap X W M₂) f.op.toLoc π.op.toLoc (obj V s₁)
  have hnc₁ := cat_strongTrans_nat_comp_app (nuMap X W M₁) f.op.toLoc π.op.toLoc s₁
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hnc₁ hnc₂
  repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
  simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
  change ((nuMap X W M₂).app ⟨op V''⟩).toFunctor.map
      (j.hom.fst ≫ (M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app (obj V s₁)) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc _).hom ≫
    (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁)).hom ≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (iso V s₁).hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv ≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).inv) ≫
    (Pseudofunctor.StrongTrans.naturalityObjIso w' π.op.toLoc ⟨⟨𝟙 V'⟩⟩).inv =
    ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc (obj V' s₁')).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((iso V' s₁').hom ≫
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).inv) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso w' π.op.toLoc ⟨⟨𝟙 V'⟩⟩).inv) ≫ (w'.app ⟨op V''⟩).toFunctor.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso w' π.op.toLoc ⟨⟨𝟙 V'⟩⟩).hom).1
  repeat erw [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  repeat erw [CategoryTheory.Functor.map_comp]
  apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
    ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).hom)).1
  repeat erw [Category.assoc]
  erw [← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp,
    Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
    Category.comp_id]
  apply (cancel_mono e.hom).1
  repeat erw [Category.assoc]
  have hStep2 : ((nuMap X W M₂).app ⟨op V''⟩).toFunctor.map
      ((M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app (obj V s₁)) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc _).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁)).hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (π ≫ f).op.toLoc (obj V s₁)).hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁)) := hnc₂.symm
  have hStep2' : ∀ {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V''⟩}
      (k : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁))) ⟶ Y),
      ((nuMap X W M₂).app ⟨op V''⟩).toFunctor.map
        ((M₂.source.X.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app (obj V s₁)) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc _).hom ≫
        (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁)).hom ≫ k =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (π ≫ f).op.toLoc (obj V s₁)).hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁)) ≫ k := by
    intro Y k
    have := congrArg (· ≫ k) hStep2
    repeat erw [Category.assoc] at this
    exact this
  erw [hStep2']
  have hNatMC := ((W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.naturality
    (iso V s₁).hom).symm
  have hNatMC' : ∀ {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V''⟩}
      (k : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁)) ⟶ Y),
      (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app
        (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁)) ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (iso V s₁).hom) ≫ k =
      (W.W.toStack.toSchPseudofunctor.map (π ≫ f).op.toLoc).toFunctor.map (iso V s₁).hom ≫
        (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) ≫ k := by
    intro Y k
    have := congrArg (· ≫ k) hNatMC
    repeat erw [Category.assoc] at this
    exact this
  erw [hNatMC']
  have hTail : (W.W.toStack.toSchPseudofunctor.mapComp f.op.toLoc π.op.toLoc).hom.toNatTrans.app
      (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).inv ≫ e.hom =
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (π ≫ f).op.toLoc s₁).inv ≫ e₂.hom := by
    apply (cancel_epi (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (π ≫ f).op.toLoc s₁).hom).1
    rw [Iso.hom_inv_id_assoc]
    dsimp only [e₂, e₁, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    erw [reassoc_of% hnc₁]
    repeat erw [Category.assoc]
    erw [← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp_assoc,
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).hom_inv_id,
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id, Category.id_comp]
    rfl
  erw [hTail]
  dsimp only [e₁] at hwj
  repeat erw [Iso.trans_hom] at hwj
  repeat erw [Iso.symm_hom] at hwj
  repeat erw [CategoryTheory.Functor.mapIso_hom] at hwj
  repeat erw [Category.assoc] at hwj
  erw [Iso.inv_hom_id_assoc] at hwj
  erw [Category.id_comp,
    ← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp_assoc
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V'⟩)).app _).inv,
    Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
    Category.id_comp]
  dsimp only [e₂, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  repeat erw [Category.assoc]
  exact hwj

private theorem build_stack_hom {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hq_surj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (R_UU : SpaceRep q q) (π_UU : EtalePresentation R_UU.space)
    (hπ_UU_et : Etale (yoneda.preimage (π_UU.a ≫ R_UU.toBase)))
    (m_pr₂ : StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U))
    (hm_pr₂_eq : m_pr₂ = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (yoneda.preimage (π_UU.a ≫ R_UU.toBase))))
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) (m_pr₂.vcomp q))
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ⟶ R₂.space) (hφ : φ ≫ R₂.toBase = R₁.toBase) :
    ∃ (F : StackOver.Hom M₁.source M₂.source)
      (α : Pseudofunctor.StrongTrans.Modification (F.left.vcomp (nuMap X W M₂)) (nuMap X W M₁)),
      ∀ (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
        (a : V ⟶ U)
        (e : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ ≅
          (q.app ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a⟩⟩)),
        φ.app (op V) (R₁.pointOf
          (⟨s₁, (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a⟩⟩), e⟩ :
            CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)) =
        R₂.pointOf
          (⟨(F.left.app ⟨op V⟩).toFunctor.obj s₁,
            (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a⟩⟩),
            @asIso _ _ _ _ ((α.app ⟨op V⟩).toNatTrans.app s₁) ((W.W.toStack.isGroupoid V).all_isIso _) ≪≫ e⟩ :
            CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor) := by
  classical
  -- Choose `obj` and `iso` for each `(V, s₁)`
  let obj (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) :
      M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩ :=
    (glue_obj_and_char X W U q hq_et hq_surj R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ V s₁).choose
  let iso (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) :
      ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj (obj V s₁) ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ :=
    (glue_obj_and_char X W U q hq_et hq_surj R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ V s₁).choose_spec.choose
  have hCharPull : ∀ (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
      (Z : Scheme.{u}) (f : Z ⟶ V) (a : Z ⟶ U)
      (e : ((nuMap X W M₁).app ⟨op Z⟩).toFunctor.obj
        ((M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁) ≅
        (q.app ⟨op Z⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨a⟩⟩)),
      φ.app (op Z) (R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, e⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor)) =
      R₂.pointOf
        (⟨(M₂.source.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (obj V s₁), ⟨⟨a⟩⟩,
          Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) f.op.toLoc (obj V s₁) ≪≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (iso V s₁) ≪≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) f.op.toLoc s₁).symm ≪≫ e⟩ :
          CategoricalPullback ((nuMap X W M₂).app ⟨op Z⟩).toFunctor (q.app ⟨op Z⟩).toFunctor) :=
    fun V s₁ => (glue_obj_and_char X W U q hq_et hq_surj R_UU π_UU hπ_UU_et m_pr₂ hm_pr₂_eq hq_R' M₁ M₂ R₁ R₂ φ hφ V s₁).choose_spec.choose_spec
  -- Deduce `hChar` (specializing `hCharPull` to `f = 𝟙 V`)
  have hChar : ∀ (V : Scheme.{u}) (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩)
      (a : V ⟶ U)
      (e : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁ ≅
        (q.app ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨a⟩⟩)),
      φ.app (op V) (R₁.pointOf
        (⟨s₁, ⟨⟨a⟩⟩, e⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)) =
      R₂.pointOf
        (⟨obj V s₁, ⟨⟨a⟩⟩, iso V s₁ ≪≫ e⟩ :
          CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor) := by
    intro V s₁ a e
    let eId : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj
        ((M₁.source.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj s₁) ≅
        (q.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
      ((nuMap X W M₁).app ⟨op V⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapId ⟨op V⟩)).app s₁) ≪≫ e
    have h1 : R₁.pointOf
        (⟨s₁, ⟨⟨a⟩⟩, e⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor) =
        R₁.pointOf
        (⟨(M₁.source.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj s₁, ⟨⟨a⟩⟩, eId⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor) := by
      rw [R₁.pointOf_eq_iff]
      refine ⟨Iso.symm ?_⟩
      refine CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (M₁.source.X.toSchPseudofunctor.mapId ⟨op V⟩)).app s₁)
        (Iso.refl _) ?_
      dsimp only [eId, Iso.trans_hom, Iso.refl_hom, CategoryTheory.Functor.mapIso_hom]
      erw [(q.app ⟨op V⟩).toFunctor.map_id, Category.comp_id]
      rfl
    rw [h1, hCharPull V s₁ V (𝟙 V) a eId, R₂.pointOf_eq_iff]
    refine ⟨CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (M₂.source.X.toSchPseudofunctor.mapId ⟨op V⟩)).app (obj V s₁))
      (Iso.refl _) ?_⟩
    have hnid₂ := strongTrans_natId (nuMap X W M₂) ⟨op V⟩ (obj V s₁)
    have hnid₁ := strongTrans_natId (nuMap X W M₁) ⟨op V⟩ s₁
    simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hnid₁ hnid₂
    have hnatW := ((W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.naturality
      (iso V s₁).hom).symm
    change ((nuMap X W M₂).app ⟨op V⟩).toFunctor.map
        ((M₂.source.X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app (obj V s₁)) ≫
      (iso V s₁).hom ≫ e.hom =
      ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (𝟙 V).op.toLoc (obj V s₁)).hom ≫
        (W.W.toStack.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map (iso V s₁).hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (𝟙 V).op.toLoc s₁).inv ≫ eId.hom) ≫
        (q.app ⟨op V⟩).toFunctor.map (𝟙 _)
    erw [(q.app ⟨op V⟩).toFunctor.map_id, Category.comp_id]
    apply (cancel_mono e.inv).1
    dsimp only [eId, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    repeat erw [Category.assoc]
    erw [Iso.hom_inv_id, Category.comp_id]
    have hnid₁' : (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (𝟙 V).op.toLoc s₁).inv ≫
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map
          ((M₁.source.X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app s₁) =
        (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s₁) := by
      apply (cancel_epi (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (𝟙 V).op.toLoc s₁).hom).1
      rw [Iso.hom_inv_id_assoc]
      exact hnid₁.symm
    erw [Category.comp_id]
    change _ = (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) (𝟙 V).op.toLoc (obj V s₁)).hom ≫
      (W.W.toStack.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map (iso V s₁).hom ≫
      ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) (𝟙 V).op.toLoc s₁).inv ≫
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map
          ((M₁.source.X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app s₁))
    erw [hnid₁', ← hnatW]
    have hgoal := congrArg (· ≫ (iso V s₁).hom) hnid₂.symm
    erw [Category.assoc] at hgoal
    exact hgoal
  have hMapExists := build_map_exists X W U q hq_et hq_surj M₁ M₂ R₁ R₂ φ obj iso hCharPull
  have hNatExists := fun {V V' : Scheme.{u}} (f : V' ⟶ V)
      (s₁ : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) =>
    build_nat_exists X W U q hq_et hq_surj M₁ M₂ R₁ R₂ φ obj iso hCharPull f s₁
  -- Package `F_raw : StackInGroupoids.Hom M₁.source.X M₂.source.X`
  let mapV (V : Scheme.{u}) {s₁ s₁' : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩} (γ : s₁ ⟶ s₁') :
      obj V s₁ ⟶ obj V s₁' :=
    (hMapExists V γ).choose
  have hMapSpec : ∀ (V : Scheme.{u}) {s₁ s₁' : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩}
      (γ : s₁ ⟶ s₁'),
      ((nuMap X W M₂).app ⟨op V⟩).toFunctor.map (mapV V γ) ≫ (iso V s₁').hom =
        (iso V s₁).hom ≫ ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map γ :=
    fun V _ _ γ => (hMapExists V γ).choose_spec
  let appF (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      M₁.source.X.toSchPseudofunctor.obj b ⥤ M₂.source.X.toSchPseudofunctor.obj b :=
    { obj := fun s => obj b.as.unop s
      map := fun γ => mapV b.as.unop γ
      map_id := fun s => normalization_faithful X W M₂ b.as.unop _ _ (by
        apply (cancel_mono (iso b.as.unop s).hom).1
        rw [hMapSpec, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
      map_comp := fun γ₁ γ₂ => normalization_faithful X W M₂ b.as.unop _ _ (by
        apply (cancel_mono (iso b.as.unop _).hom).1
        rw [hMapSpec, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          Category.assoc, hMapSpec, reassoc_of% (hMapSpec b.as.unop γ₁)]) }
  let natIso {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : a ⟶ b)
      (s : M₁.source.X.toSchPseudofunctor.obj a) :
      (appF b).obj ((M₁.source.X.toSchPseudofunctor.map v).toFunctor.obj s) ≅
        (M₂.source.X.toSchPseudofunctor.map v).toFunctor.obj ((appF a).obj s) :=
    (hNatExists v.as.unop s).choose
  have hNatSpec : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : a ⟶ b)
      (s : M₁.source.X.toSchPseudofunctor.obj a),
      ((nuMap X W M₂).app b).toFunctor.map (natIso v s).hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v (obj a.as.unop s)).hom ≫
        (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map (iso a.as.unop s).hom =
      (iso b.as.unop ((M₁.source.X.toSchPseudofunctor.map v).toFunctor.obj s)).hom ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s).hom :=
    fun v s => (hNatExists v.as.unop s).choose_spec
  let F_raw : StackInGroupoids.Hom M₁.source.X M₂.source.X :=
    { app := fun b => (appF b).toCatHom
      naturality := fun {a b} v =>
        Cat.Hom.isoMk (NatIso.ofComponents (fun s => natIso v s) (fun {s s'} γ => by
          apply normalization_faithful X W M₂ b.as.unop
          apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v (obj a.as.unop s')).hom).1
          apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map v).toFunctor.map (iso a.as.unop s').hom)).1
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          rw [hNatSpec v s']
          have hnat₂ : ((nuMap X W M₂).app ⟨op b.as.unop⟩).toFunctor.map ((M₂.source.X.toSchPseudofunctor.map v).toFunctor.map (mapV a.as.unop γ)) ≫ (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v (obj a.as.unop s')).hom = (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v (obj a.as.unop s)).hom ≫ (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map (((nuMap X W M₂).app ⟨op a.as.unop⟩).toFunctor.map (mapV a.as.unop γ)) := by
            erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            exact (Cat.Hom.toNatIso ((nuMap X W M₂).naturality v)).hom.naturality (mapV a.as.unop γ)
          have hnat₁ : ((nuMap X W M₁).app ⟨op b.as.unop⟩).toFunctor.map ((M₁.source.X.toSchPseudofunctor.map v).toFunctor.map γ) ≫ (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s').hom = (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s).hom ≫ (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map (((nuMap X W M₁).app ⟨op a.as.unop⟩).toFunctor.map γ) := by
            erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            exact (Cat.Hom.toNatIso ((nuMap X W M₁).naturality v)).hom.naturality γ
          erw [reassoc_of% hnat₂, ← CategoryTheory.Functor.map_comp, hMapSpec, CategoryTheory.Functor.map_comp,
            reassoc_of% (hNatSpec v s)]
          erw [reassoc_of% (hMapSpec b.as.unop _)]
          rw [hnat₁]))
      naturality_naturality := fun {a b} {v v'} η => by
        obtain rfl : v = v' := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        ext s; simp
      naturality_id := fun a => by
        ext s
        apply normalization_faithful X W M₂ a.as.unop
        apply (cancel_mono (iso a.as.unop s).hom).1
        have hnid₂ := strongTrans_natId (nuMap X W M₂) a (obj a.as.unop s)
        have hnid₁ := strongTrans_natId (nuMap X W M₁) a s
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hnid₁ hnid₂
        have hnatW := ((W.W.toStack.toSchPseudofunctor.mapId a).hom.toNatTrans.naturality
          (iso a.as.unop s).hom).symm
        change ((nuMap X W M₂).app a).toFunctor.map
            ((natIso (𝟙 a) s).hom ≫ (M₂.source.X.toSchPseudofunctor.mapId a).hom.toNatTrans.app (obj a.as.unop s)) ≫
          (iso a.as.unop s).hom =
          ((nuMap X W M₂).app a).toFunctor.map
            (mapV a.as.unop ((M₁.source.X.toSchPseudofunctor.mapId a).hom.toNatTrans.app s) ≫ 𝟙 _ ≫ 𝟙 _) ≫
          (iso a.as.unop s).hom
        rw [Category.comp_id, Category.comp_id, CategoryTheory.Functor.map_comp, Category.assoc]
        erw [← hnid₂, Category.assoc, hnatW, reassoc_of% (hNatSpec (𝟙 a) s), hnid₁, hMapSpec]
        repeat erw [Category.assoc]
      naturality_comp := fun {a b c} v v' => by
        ext s
        apply normalization_faithful X W M₂ c.as.unop
        change ((nuMap X W M₂).app c).toFunctor.map
            ((natIso (v ≫ v') s).hom ≫ (M₂.source.X.toSchPseudofunctor.mapComp v v').hom.toNatTrans.app (obj a.as.unop s)) =
          ((nuMap X W M₂).app c).toFunctor.map
            (mapV c.as.unop ((M₁.source.X.toSchPseudofunctor.mapComp v v').hom.toNatTrans.app s) ≫
              𝟙 _ ≫ (natIso v' ((M₁.source.X.toSchPseudofunctor.map v).toFunctor.obj s)).hom ≫
              𝟙 _ ≫ (M₂.source.X.toSchPseudofunctor.map v').toFunctor.map (natIso v s).hom ≫ 𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
        apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v' ((M₂.source.X.toSchPseudofunctor.map v).toFunctor.obj (obj a.as.unop s))).hom).1
        apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map v').toFunctor.map
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v (obj a.as.unop s)).hom)).1
        apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map v').toFunctor.map
          ((W.W.toStack.toSchPseudofunctor.map v).toFunctor.map (iso a.as.unop s).hom))).1
        have hnc₂ := cat_strongTrans_nat_comp_app (nuMap X W M₂) v v' (obj a.as.unop s)
        have hnc₁ := cat_strongTrans_nat_comp_app (nuMap X W M₁) v v' s
        simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hnc₁ hnc₂
        have hnatW := ((W.W.toStack.toSchPseudofunctor.mapComp v v').hom.toNatTrans.naturality
          (iso a.as.unop s).hom).symm
        repeat erw [CategoryTheory.Functor.map_comp]
        repeat erw [Category.assoc]
        have hnc₂' := fun {Y : W.W.toStack.toSchPseudofunctor.obj c}
            (k : (W.W.toStack.toSchPseudofunctor.map v').toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map v).toFunctor.obj
                (((nuMap X W M₂).app a).toFunctor.obj (obj a.as.unop s))) ⟶ Y) => by
          have h := congrArg (· ≫ k) hnc₂.symm
          repeat erw [Category.assoc] at h
          exact h
        have hNatSpecVV' := fun {Y : W.W.toStack.toSchPseudofunctor.obj c}
            (k : (W.W.toStack.toSchPseudofunctor.map (v ≫ v')).toFunctor.obj
              (((nuMap X W M₁).app a).toFunctor.obj s) ⟶ Y) => by
          have t := congrArg (· ≫ k) (hNatSpec (v ≫ v') s)
          repeat erw [Category.assoc] at t
          exact t
        erw [hnc₂', hnatW, hNatSpecVV']
        have hnat₂ : ((nuMap X W M₂).app c).toFunctor.map
              ((M₂.source.X.toSchPseudofunctor.map v').toFunctor.map (natIso v s).hom) ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v' _).hom =
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v' _).hom ≫
            (W.W.toStack.toSchPseudofunctor.map v').toFunctor.map
              (((nuMap X W M₂).app b).toFunctor.map (natIso v s).hom) := by
          erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
          exact (Cat.Hom.toNatIso ((nuMap X W M₂).naturality v')).hom.naturality (natIso v s).hom
        erw [reassoc_of% hnat₂,
          ← (W.W.toStack.toSchPseudofunctor.map v').toFunctor.map_comp,
          ← (W.W.toStack.toSchPseudofunctor.map v').toFunctor.map_comp, hNatSpec v s]
        repeat erw [CategoryTheory.Functor.map_comp]
        repeat erw [Category.assoc]
        erw [reassoc_of% (hNatSpec v' _), reassoc_of% (hMapSpec _ _)]
        have hnc₁' := hnc₁
        repeat erw [Category.assoc] at hnc₁' ⊢
        erw [hnc₁'] }
  -- `F_raw` preserves structure maps to `Spec K`
  let F : StackOver.Hom M₁.source M₂.source :=
    StackOver.Hom.mk' F_raw (fun V s₁ => by
      change M₂.source.str (obj V s₁) = M₁.source.str s₁
      rw [← M₂.nu.str_app V (obj V s₁), ← M₁.nu.str_app V s₁]
      exact hom_eq (yoneda.obj B)
        (((W.W.toStackOver X).toBase.app ⟨op V⟩).toFunctor.map (iso V s₁).hom))
  -- Modification `α : F.left.vcomp (nuMap X W M₂) ⟶ (nuMap X W M₁)`
  let α : Pseudofunctor.StrongTrans.Modification (F.left.vcomp (nuMap X W M₂)) (nuMap X W M₁) :=
    { app := fun b =>
        ({ app := fun s => (iso b.as.unop s).hom
           naturality := fun {s s'} γ => hMapSpec b.as.unop γ } :
          ((F.left.vcomp (nuMap X W M₂)).app b).toFunctor ⟶ ((nuMap X W M₁).app b).toFunctor).toCatHom₂
      naturality := fun {a b} v => by
          ext s
          change (iso b.as.unop _).hom ≫ ((nuMap X W M₁).naturality v).hom.toNatTrans.app s =
            (((F.left.vcomp (nuMap X W M₂)).naturality v).hom.toNatTrans.app s) ≫
            (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map (iso a.as.unop s).hom
          have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app F.left (nuMap X W M₂) v s
          erw [hcp, Category.assoc]
          have hns := (hNatSpec v s).symm
          erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hns
          exact hns }
  refine ⟨F, α, fun V s₁ a e => ?_⟩
  have hIsoEq : @asIso _ _ _ _ ((α.app ⟨op V⟩).toNatTrans.app s₁) ((W.W.toStack.isGroupoid V).all_isIso _) = iso V s₁ := Iso.ext rfl
  exact (hChar V s₁ a e).trans (congrArg
    (fun i => R₂.pointOf (⟨obj V s₁, ⟨⟨a⟩⟩, i ≪≫ e⟩ :
      CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor))
    hIsoEq.symm)

private theorem build_unit_mod {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq_et : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hq_surj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (M₁ M₂ : normalizationDatum X W)
    (R₁ : SpaceRep (nuMap X W M₁) q) (R₂ : SpaceRep (nuMap X W M₂) q)
    (φ : R₁.space ≅ R₂.space)
    (F : StackOver.Hom M₁.source M₂.source) (G : StackOver.Hom M₂.source M₁.source)
    (αF : Pseudofunctor.StrongTrans.Modification (F.left.vcomp (nuMap X W M₂)) (nuMap X W M₁))
    (αG : Pseudofunctor.StrongTrans.Modification (G.left.vcomp (nuMap X W M₁)) (nuMap X W M₂))
    (hCF : ∀ (V : Scheme.{u}) (s : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) (a : V ⟶ U)
      (e : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s ≅ (q.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩),
      φ.hom.app (op V) (R₁.pointOf (⟨s, ⟨⟨a⟩⟩, e⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)) =
      R₂.pointOf (⟨(F.left.app ⟨op V⟩).toFunctor.obj s, ⟨⟨a⟩⟩,
        @asIso _ _ _ _ ((αF.app ⟨op V⟩).toNatTrans.app s) ((W.W.toStack.isGroupoid V).all_isIso _) ≪≫ e⟩ :
        CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor))
    (hCG : ∀ (V : Scheme.{u}) (s : M₂.source.X.toSchPseudofunctor.obj ⟨op V⟩) (a : V ⟶ U)
      (e : ((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj s ≅ (q.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩),
      φ.inv.app (op V) (R₂.pointOf (⟨s, ⟨⟨a⟩⟩, e⟩ :
        CategoricalPullback ((nuMap X W M₂).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)) =
      R₁.pointOf (⟨(G.left.app ⟨op V⟩).toFunctor.obj s, ⟨⟨a⟩⟩,
        @asIso _ _ _ _ ((αG.app ⟨op V⟩).toNatTrans.app s) ((W.W.toStack.isGroupoid V).all_isIso _) ≪≫ e⟩ :
        CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (q.app ⟨op V⟩).toFunctor)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (F.left.vcomp G.left) (Pseudofunctor.StrongTrans.id _)) := by
  classical
  have hCompExists : ∀ (V : Scheme.{u}) (s : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩),
      ∃ η : (G.left.app ⟨op V⟩).toFunctor.obj ((F.left.app ⟨op V⟩).toFunctor.obj s) ⟶ s,
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map η =
          (αG.app ⟨op V⟩).toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s) ≫
            (αF.app ⟨op V⟩).toNatTrans.app s := by
    intro V s
    let w := pointTrans W.W.toStack.toSchPseudofunctor V (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s)
    obtain ⟨R₁w0, -⟩ := M₁.finite.2.2 V w
    let R₁w : SpaceRep (nuMap X W M₁) w := R₁w0
    let compIso : ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj
        ((G.left.app ⟨op V⟩).toFunctor.obj ((F.left.app ⟨op V⟩).toFunctor.obj s)) ≅
        ((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s :=
      @asIso _ _ _ _ ((αG.app ⟨op V⟩).toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s)) ((W.W.toStack.isGroupoid V).all_isIso _) ≪≫
        @asIso _ _ _ _ ((αF.app ⟨op V⟩).toNatTrans.app s) ((W.W.toStack.isGroupoid V).all_isIso _)
    let d₁ : CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (w.app ⟨op V⟩).toFunctor :=
      ⟨(G.left.app ⟨op V⟩).toFunctor.obj ((F.left.app ⟨op V⟩).toFunctor.obj s), ⟨⟨𝟙 V⟩⟩,
        compIso ≪≫
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
    let d₂ : CategoricalPullback ((nuMap X W M₁).app ⟨op V⟩).toFunctor (w.app ⟨op V⟩).toFunctor :=
      ⟨s, ⟨⟨𝟙 V⟩⟩,
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).symm⟩
    suffices hpt : R₁w.pointOf d₁ = R₁w.pointOf d₂ by
      obtain ⟨i⟩ := R₁w.pointOf_eq_iff.1 hpt
      refine ⟨i.hom.fst, ?_⟩
      have hw := i.hom.w
      have hsnd : i.hom.snd = 𝟙 _ := Discrete.hom_eq
      rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
      dsimp only [d₁, d₂, compIso] at hw
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc] at hw
      apply (cancel_mono (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app
        (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s)).inv)).1
      exact hw
    obtain ⟨V', π, hπ_et, hπ_surj, a, ⟨e⟩⟩ := atlas_cover X W U q hq_et hq_surj V w
    apply fppf_sep R₁w.space R₁w.isAlgebraicSpace π
    rw [← R₁w.pointOf_restrict π.op d₁, ← R₁w.pointOf_restrict π.op d₂, R₁w.pointOf_eq_iff]
    let s' := (M₁.source.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj s
    let e' : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.obj s' ≅ (q.app ⟨op V'⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
      Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s ≪≫ e
    have hRound : R₁.pointOf
        (⟨(G.left.app ⟨op V'⟩).toFunctor.obj ((F.left.app ⟨op V'⟩).toFunctor.obj s'), ⟨⟨a⟩⟩,
          @asIso _ _ _ _ ((αG.app ⟨op V'⟩).toNatTrans.app ((F.left.app ⟨op V'⟩).toFunctor.obj s')) ((W.W.toStack.isGroupoid V').all_isIso _) ≪≫
            @asIso _ _ _ _ ((αF.app ⟨op V'⟩).toNatTrans.app s') ((W.W.toStack.isGroupoid V').all_isIso _) ≪≫ e'⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor) =
        R₁.pointOf
        (⟨s', ⟨⟨a⟩⟩, e'⟩ :
          CategoricalPullback ((nuMap X W M₁).app ⟨op V'⟩).toFunctor (q.app ⟨op V'⟩).toFunctor) := by
      rw [← hCG V' ((F.left.app ⟨op V'⟩).toFunctor.obj s') a
          (@asIso _ _ _ _ ((αF.app ⟨op V'⟩).toNatTrans.app s') ((W.W.toStack.isGroupoid V').all_isIso _) ≪≫ e'),
        ← hCF V' s' a e']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app φ.hom_inv_id (op V')) _
    obtain ⟨j⟩ := R₁.pointOf_eq_iff.1 hRound
    let natGF := (Pseudofunctor.StrongTrans.naturalityObjIso (F.left.vcomp G.left) π.op.toLoc s).symm
    refine ⟨CategoricalPullback.mkIso
      (natGF ≪≫ (cpFstIso j)) (Iso.refl _) ?_⟩
    have hwj := j.hom.w
    have hsnd : j.hom.snd = 𝟙 _ := Discrete.hom_eq
    rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hwj
    have hnatF := congrArg (fun m => m.toNatTrans.app s) (αF.naturality π.op.toLoc)
    have hnatG := congrArg (fun m => m.toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s))
      (αG.naturality π.op.toLoc)
    have hnatGF := Pseudofunctor.StrongTrans.comp_naturality_hom_app F.left G.left π.op.toLoc s
    repeat erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
    simp only [← Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      ← Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    change ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map (natGF.hom ≫ j.hom.fst) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso w π.op.toLoc ⟨⟨𝟙 V⟩⟩).inv =
      ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc _).hom ≫
        (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
          (compIso.hom ≫
            ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).inv) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso w π.op.toLoc ⟨⟨𝟙 V⟩⟩).inv) ≫ (w.app ⟨op V'⟩).toFunctor.map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso w π.op.toLoc ⟨⟨𝟙 V⟩⟩).hom).1
    erw [Category.assoc (((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map _),
      Category.assoc ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s).hom),
      Category.assoc ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map _),
      Category.assoc ((Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc _).hom),
      Category.assoc ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map _),
      Iso.inv_hom_id, Category.comp_id]
    erw [((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map_comp,
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp]
    apply (cancel_mono ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom)).1
    erw [Category.assoc _ _ ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom),
      Category.assoc _ _ ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom),
      Category.assoc _ _ ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom),
      Category.assoc _ _ ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom),
      ← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp,
      Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
      Category.comp_id]
    apply (cancel_mono e.hom).1
    apply (cancel_epi (((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map natGF.inv)).1
    erw [Category.assoc _ _ e.hom,
      Category.assoc (((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map natGF.hom),
      ← ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map_comp_assoc, natGF.inv_hom_id,
      ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map_id, Category.id_comp]
    erw [Category.id_comp, Category.assoc _ _ ((W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op V⟩)).app _).hom),
      ← (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp,
      Iso.inv_hom_id, (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_id,
      Category.comp_id, Category.assoc _ _ e.hom]
    have hwj' : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map j.hom.fst ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s).hom ≫ e.hom =
        (αG.app ⟨op V'⟩).toNatTrans.app ((F.left.app ⟨op V'⟩).toFunctor.obj s') ≫
        (αF.app ⟨op V'⟩).toNatTrans.app s' ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s).hom ≫ e.hom := by
      dsimp only [e'] at hwj
      simp only [Iso.trans_hom, asIso_hom, Category.assoc] at hwj
      exact hwj
    erw [hwj']
    dsimp only [compIso]
    erw [Iso.trans_hom, asIso_hom, asIso_hom,
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map_comp, Category.assoc]
    erw [show natGF.inv = ((F.left.vcomp G.left).naturality π.op.toLoc).hom.toNatTrans.app s from
      Pseudofunctor.StrongTrans.naturalityObjIso_hom (F.left.vcomp G.left) π.op.toLoc s]
    change _ = ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map
        (((F.left.vcomp G.left).naturality π.op.toLoc).hom.toNatTrans.app s) ≫
      (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc _).hom ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((αG.app ⟨op V⟩).toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s)) ≫
      (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
        ((αF.app ⟨op V⟩).toNatTrans.app s) ≫ e.hom
    erw [hnatGF, CategoryTheory.Functor.map_comp, Category.assoc]
    have hnatG' : ((nuMap X W M₁).app ⟨op V'⟩).toFunctor.map
          ((G.left.naturality π.op.toLoc).hom.toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s)) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc _).hom ≫
        (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
          ((αG.app ⟨op V⟩).toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s)) =
        (αG.app ⟨op V'⟩).toNatTrans.app _ ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc ((F.left.app ⟨op V⟩).toFunctor.obj s)).hom := by
      have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app G.left (nuMap X W M₁)
        π.op.toLoc ((F.left.app ⟨op V⟩).toFunctor.obj s)
      have h1 : (((G.left.vcomp (nuMap X W M₁)).naturality π.op.toLoc).hom.toNatTrans.app
          ((F.left.app ⟨op V⟩).toFunctor.obj s)) ≫
          (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
            ((αG.app ⟨op V⟩).toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s)) =
          (αG.app ⟨op V'⟩).toNatTrans.app _ ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc ((F.left.app ⟨op V⟩).toFunctor.obj s)).hom := by
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
        exact hnatG.symm
      erw [hcp, Category.assoc] at h1
      erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
      exact h1
    have hnatF' : ((nuMap X W M₂).app ⟨op V'⟩).toFunctor.map
          ((F.left.naturality π.op.toLoc).hom.toNatTrans.app s) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) π.op.toLoc ((F.left.app ⟨op V⟩).toFunctor.obj s)).hom ≫
        (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
          ((αF.app ⟨op V⟩).toNatTrans.app s) =
        (αF.app ⟨op V'⟩).toNatTrans.app s' ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s).hom := by
      have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app F.left (nuMap X W M₂)
        π.op.toLoc s
      have h1 : (((F.left.vcomp (nuMap X W M₂)).naturality π.op.toLoc).hom.toNatTrans.app s) ≫
          (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
            ((αF.app ⟨op V⟩).toNatTrans.app s) =
          (αF.app ⟨op V'⟩).toNatTrans.app s' ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) π.op.toLoc s).hom := by
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
        exact hnatF.symm
      erw [hcp, Category.assoc] at h1
      erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
      exact h1
    have hnatG_nat := (αG.app ⟨op V'⟩).toNatTrans.naturality
      ((F.left.naturality π.op.toLoc).hom.toNatTrans.app s)
    have hnatG'' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V'⟩}
        (k : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
          (((nuMap X W M₂).app ⟨op V⟩).toFunctor.obj ((F.left.app ⟨op V⟩).toFunctor.obj s)) ⟶ Y) => by
      have t := congrArg (· ≫ k) hnatG'
      repeat erw [Category.assoc] at t
      exact t
    have hnatF'' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op V'⟩}
        (k : (W.W.toStack.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
          (((nuMap X W M₁).app ⟨op V⟩).toFunctor.obj s) ⟶ Y) => by
      have t := congrArg (· ≫ k) hnatF'
      repeat erw [Category.assoc] at t
      exact t
    erw [hnatG'', reassoc_of% hnatG_nat, hnatF'']
    rfl
  let η (V : Scheme.{u}) (s : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩) :=
    (hCompExists V s).choose
  have hηSpec : ∀ (V : Scheme.{u}) (s : M₁.source.X.toSchPseudofunctor.obj ⟨op V⟩),
      ((nuMap X W M₁).app ⟨op V⟩).toFunctor.map (η V s) =
        (αG.app ⟨op V⟩).toNatTrans.app ((F.left.app ⟨op V⟩).toFunctor.obj s) ≫
          (αF.app ⟨op V⟩).toNatTrans.app s :=
    fun V s => (hCompExists V s).choose_spec
  refine ⟨{
    app := fun b =>
      ({ app := fun s => η b.as.unop s
         naturality := fun {s s'} γ => by
           apply normalization_faithful X W M₁ b.as.unop
           change ((nuMap X W M₁).app b).toFunctor.map
               ((G.left.app b).toFunctor.map ((F.left.app b).toFunctor.map γ) ≫ η b.as.unop s') =
             ((nuMap X W M₁).app b).toFunctor.map (η b.as.unop s ≫ γ)
           erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hηSpec, hηSpec]
           have h1 := (αF.app b).toNatTrans.naturality γ
           have h2 := (αG.app b).toNatTrans.naturality ((F.left.app b).toFunctor.map γ)
           repeat erw [Category.assoc]
           erw [reassoc_of% h2, h1]
           repeat erw [Category.assoc]
           rfl } :
        ((F.left.vcomp G.left).app b).toFunctor ⟶
          ((Pseudofunctor.StrongTrans.id M₁.source.X.toSchPseudofunctor).app b).toFunctor).toCatHom₂
    naturality := fun {a b} v => by
      rcases a with ⟨⟨Va⟩⟩
      rcases b with ⟨⟨Vb⟩⟩
      ext s
      apply normalization_faithful X W M₁ Vb
      change ((nuMap X W M₁).app ⟨op Vb⟩).toFunctor.map
          (η Vb ((M₁.source.X.toSchPseudofunctor.map v).toFunctor.obj s) ≫ 𝟙 _ ≫ 𝟙 _) =
        ((nuMap X W M₁).app ⟨op Vb⟩).toFunctor.map
          (((F.left.vcomp G.left).naturality v).hom.toNatTrans.app s ≫
            (M₁.source.X.toSchPseudofunctor.map v).toFunctor.map (η Va s))
      have hnatF := congrArg (fun m => m.toNatTrans.app s) (αF.naturality v)
      have hnatG := congrArg (fun m => m.toNatTrans.app ((F.left.app ⟨op Va⟩).toFunctor.obj s))
        (αG.naturality v)
      have hnatGF := Pseudofunctor.StrongTrans.comp_naturality_hom_app F.left G.left v s
      have hnatG_nat := (αG.app ⟨op Vb⟩).toNatTrans.naturality
        ((F.left.naturality v).hom.toNatTrans.app s)
      have hnatNu : ((nuMap X W M₁).app ⟨op Vb⟩).toFunctor.map
          ((M₁.source.X.toSchPseudofunctor.map v).toFunctor.map (η Va s)) ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s).hom =
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v _).hom ≫
          (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map
            (((nuMap X W M₁).app ⟨op Va⟩).toFunctor.map (η Va s)) := by
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Pseudofunctor.StrongTrans.naturalityObjIso_hom]
        exact (Cat.Hom.toNatIso ((nuMap X W M₁).naturality v)).hom.naturality (η Va s)
      erw [Category.comp_id, Category.comp_id,
        ((nuMap X W M₁).app ⟨op Vb⟩).toFunctor.map_comp
          (((F.left.vcomp G.left).naturality v).hom.toNatTrans.app s),
        hnatGF, ((nuMap X W M₁).app ⟨op Vb⟩).toFunctor.map_comp]
      apply (cancel_mono (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s).hom).1
      repeat erw [Category.assoc]
      erw [hηSpec, hnatNu]
      change _ = _ ≫ _ ≫ _ ≫ (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map
        (((nuMap X W M₁).app ⟨op Va⟩).toFunctor.map (η Va s))
      erw [hηSpec, CategoryTheory.Functor.map_comp]
      have hnatG' : ((nuMap X W M₁).app ⟨op Vb⟩).toFunctor.map
            ((G.left.naturality v).hom.toNatTrans.app ((F.left.app ⟨op Va⟩).toFunctor.obj s)) ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v _).hom ≫
          (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map
            ((αG.app ⟨op Va⟩).toNatTrans.app ((F.left.app ⟨op Va⟩).toFunctor.obj s)) =
          (αG.app ⟨op Vb⟩).toNatTrans.app _ ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v ((F.left.app ⟨op Va⟩).toFunctor.obj s)).hom := by
        have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app G.left (nuMap X W M₁)
          v ((F.left.app ⟨op Va⟩).toFunctor.obj s)
        have h1 : (((G.left.vcomp (nuMap X W M₁)).naturality v).hom.toNatTrans.app
            ((F.left.app ⟨op Va⟩).toFunctor.obj s)) ≫
            (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map
              ((αG.app ⟨op Va⟩).toNatTrans.app ((F.left.app ⟨op Va⟩).toFunctor.obj s)) =
            (αG.app ⟨op Vb⟩).toNatTrans.app _ ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v ((F.left.app ⟨op Va⟩).toFunctor.obj s)).hom := by
          erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
          exact hnatG.symm
        erw [hcp, Category.assoc] at h1
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
        exact h1
      have hnatF' : ((nuMap X W M₂).app ⟨op Vb⟩).toFunctor.map
            ((F.left.naturality v).hom.toNatTrans.app s) ≫
          (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₂) v ((F.left.app ⟨op Va⟩).toFunctor.obj s)).hom ≫
          (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map
            ((αF.app ⟨op Va⟩).toNatTrans.app s) =
          (αF.app ⟨op Vb⟩).toNatTrans.app _ ≫
            (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s).hom := by
        have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app F.left (nuMap X W M₂) v s
        have h1 : (((F.left.vcomp (nuMap X W M₂)).naturality v).hom.toNatTrans.app s) ≫
            (W.W.toStack.toSchPseudofunctor.map v).toFunctor.map
              ((αF.app ⟨op Va⟩).toNatTrans.app s) =
            (αF.app ⟨op Vb⟩).toNatTrans.app _ ≫
              (Pseudofunctor.StrongTrans.naturalityObjIso (nuMap X W M₁) v s).hom := by
          erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
          exact hnatF.symm
        erw [hcp, Category.assoc] at h1
        erw [Pseudofunctor.StrongTrans.naturalityObjIso_hom]
        exact h1
      have hnatG'' := fun {Y : W.W.toStack.toSchPseudofunctor.obj ⟨op Vb⟩}
          (k : (W.W.toStack.toSchPseudofunctor.map v).toFunctor.obj
            (((nuMap X W M₂).app ⟨op Va⟩).toFunctor.obj ((F.left.app ⟨op Va⟩).toFunctor.obj s)) ⟶ Y) => by
        have t := congrArg (· ≫ k) hnatG'
        repeat erw [Category.assoc] at t
        exact t
      repeat erw [Category.assoc]
      erw [hnatG'', reassoc_of% hnatG_nat, hnatF']
      rfl }⟩

/-- Two normalization data of the same integral closed substack `W` of a stack `X` over a separated, quasi-compact, locally Noetherian scheme `B`
have canonically equivalent source stacks over `W`. -/
@[blueprint "stack_nfd_independent_normalization.normalization_stack_equiv"]
theorem normalization_stack_equiv {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (ν₁ ν₂ : normalizationDatum X W) :
    ∃ (Φ : StackOver.Hom ν₁.source ν₂.source)
      (Ψ : StackOver.Hom ν₂.source ν₁.source),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Φ.left.vcomp ν₂.nu.left) ν₁.nu.left) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Ψ.left.vcomp ν₁.nu.left) ν₂.nu.left) := by
  classical
  obtain ⟨U, q, hq_et, hq_surj⟩ := W.etaleAtlas_exists
  obtain ⟨R₁U0, -⟩ := ν₁.finite.2.2 U q
  obtain ⟨R₂U0, -⟩ := ν₂.finite.2.2 U q
  let R₁U : SpaceRep (nuMap X W ν₁) q := R₁U0
  let R₂U : SpaceRep (nuMap X W ν₂) q := R₂U0
  obtain ⟨φ_U, hφ_U_base, _⟩ := chart_unique_iso X W ν₁ ν₂ U q hq_et R₁U R₂U
  obtain ⟨R_UU, π_UU, hπ_UU_et⟩ := hq_et.2.2 U q
  let pr₂ : π_UU.U ⟶ U := yoneda.preimage (π_UU.a ≫ R_UU.toBase)
  have : Etale pr₂ := hπ_UU_et
  let m_pr₂ : StackInGroupoids.Hom (schemeStack π_UU.U) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pr₂)
  have hm_pr₂_et : IsRepresentableWith (HoldsViaSome @Etale) m_pr₂ :=
    scheme_hom_etale_rep pr₂
  have hq_R' : IsRepresentableWith (HoldsViaSome @Etale) (m_pr₂.vcomp q) :=
    compositionRepresentableEtale m_pr₂ q hm_pr₂_et hq_et
  have hφ_U_inv_base : φ_U.inv ≫ R₁U.toBase = R₂U.toBase := by
    rw [← hφ_U_base, Iso.inv_hom_id_assoc]
  obtain ⟨Φ, α, hChar_Φ⟩ :=
    build_stack_hom X W U q hq_et hq_surj R_UU π_UU hπ_UU_et m_pr₂ rfl hq_R'
      ν₁ ν₂ R₁U R₂U φ_U.hom hφ_U_base
  obtain ⟨Ψ, β, hChar_Ψ⟩ :=
    build_stack_hom X W U q hq_et hq_surj R_UU π_UU hπ_UU_et m_pr₂ rfl hq_R'
      ν₂ ν₁ R₂U R₁U φ_U.inv hφ_U_inv_base
  exact ⟨Φ, Ψ,
    build_unit_mod X W U q hq_et hq_surj ν₁ ν₂ R₁U R₂U φ_U Φ Ψ α β hChar_Φ hChar_Ψ,
    build_unit_mod X W U q hq_et hq_surj ν₂ ν₁ R₂U R₁U φ_U.symm Ψ Φ β α hChar_Ψ hChar_Φ,
    ⟨α⟩, ⟨β⟩⟩

end HodgeAtoms.Stack
