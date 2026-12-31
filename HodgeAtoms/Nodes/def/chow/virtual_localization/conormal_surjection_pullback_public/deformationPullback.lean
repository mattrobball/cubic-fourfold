module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».chow.deformation_specialization
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.cone_map
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # Deformation spaces along a smooth base change -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An object of a deformation space lies on the zero fibre exactly when its parameter is zero. -/
private theorem deformation_zero_prop_iff {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (S : Scheme.{u})
    (y : D.total.X.toSchPseudofunctor.obj ⟨op S⟩) :
    D.zero.objects.prop ⟨op S⟩ y ↔
      ∃ a : (schemeStack B).toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty (((schemeStackMap (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B)
          fun _ => 0)).app ⟨op S⟩).toFunctor.obj a ≅
            (D.parameter.app ⟨op S⟩).toFunctor.obj y) := by
  constructor
  · intro hy
    obtain ⟨θ⟩ := D.zero_isFibre.twoCell
    let c : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op S⟩ := ⟨y, hy⟩
    exact ⟨((D.zero.toStackOver D.total).toBase.app ⟨op S⟩).toFunctor.obj c,
      ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op S⟩)).app c⟩⟩
  · rintro ⟨a, h⟩
    obtain ⟨c, ⟨e⟩⟩ := D.exists_zero_lift S y a h
    have := D.zero.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
    exact (D.zero.objects.prop ⟨op S⟩).prop_of_iso e c.property

/-- If a closed substack is the preimage of another one, the open complements form a
2-Cartesian square. -/
private theorem exists_openComplement_isTwoCartesian {B : Scheme.{u}} (X Y : StackOver B)
    (m : StackOver.Hom X Y) (C : ClosedSubstack Y.X) (C₁ : ClosedSubstack X.X)
    (h : ∀ (S : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op S⟩),
      C₁.objects.prop ⟨op S⟩ x ↔
        C.objects.prop ⟨op S⟩ ((m.left.app ⟨op S⟩).toFunctor.obj x)) :
    ∃ mU : StackOver.Hom (C₁.openComplement X).1 (C.openComplement Y).1,
      IsTwoCartesian mU.left (C₁.openComplement X).2.left (C.openComplement Y).2.left m.left := by
  let P := C.openComplementObjects Y.X
  let P₁ := C₁.openComplementObjects X.X
  have hC : ∀ S : Scheme.{u}, (C.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms := fun S =>
    C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
  have hP : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (P.prop T).IsClosedUnderIsomorphisms :=
    fun T => CategoryTheory.Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
      T
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      P₁.prop T x ↔ P.prop T ((m.left.app T).toFunctor.obj x) := by
    intro T x
    have key : ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ T.as.unop),
        C₁.objects.prop ⟨op (Spec (.of K))⟩ ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)
          ↔ C.objects.prop ⟨op (Spec (.of K))⟩
            ((Y.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((m.left.app T).toFunctor.obj x)) := by
      intro K _ f
      have := hC (Spec (.of K))
      have e := (Cat.Hom.toNatIso (m.left.naturality f.op.toLoc)).app x
      refine (h _ _).trans ⟨fun hx => ?_, fun hx => ?_⟩
      · exact (C.objects.prop _).prop_of_iso e hx
      · exact (C.objects.prop _).prop_of_iso e.symm hx
    exact ⟨fun hx K _ f hf => hx K f ((key K f).2 hf),
      fun hx K _ f hf => hx K f ((key K f).1 hf)⟩
  let ι : StackInGroupoids.Hom (C.openComplement Y).1.X Y.X := (C.openComplement Y).2.left
  let ι₁ : StackInGroupoids.Hom (C₁.openComplement X).1.X X.X := (C₁.openComplement X).2.left
  let k : StackInGroupoids.Hom (C₁.openComplement X).1.X (C.openComplement Y).1.X :=
    fullsubcategoryLift P (ι₁.vcomp m.left) (fun T x => (hmem T x.obj).1 x.property)
  let cell : @Iso ((C₁.openComplement X).1.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (k.vcomp ι) (ι₁.vcomp m.left) :=
    fullsubcategoryLift_comp_ι_iso P (ι₁.vcomp m.left) (fun T x => (hmem T x.obj).1 x.property)
  have hk : k.vcomp (C.openComplement Y).1.toBase = (C₁.openComplement X).1.toBase := by
    refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
    let a : (C₁.openComplement X).1.X.toSchPseudofunctor ⟶
      (C.openComplement Y).1.X.toSchPseudofunctor := k
    let b : (C.openComplement Y).1.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := ι
    let c : Y.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := Y.toBase
    let d : (C₁.openComplement X).1.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := ι₁
    let e : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := m.left
    have hm : e ≫ c = (show X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor from
        X.toBase) := CategoryTheory.Over.w m
    exact (α_ a b c).symm ≪≫ Bicategory.whiskerRightIso cell c ≪≫ α_ d e c ≪≫
      Bicategory.whiskerLeftIso d (eqToIso hm)
  let mU : StackOver.Hom (C₁.openComplement X).1 (C.openComplement Y).1 :=
    CategoryTheory.Over.homMk k hk
  refine ⟨mU, isTwoCartesian_of_lift_isEquivalence k ι₁ ι m.left cell (fun T => ?_)⟩
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ι m.left k ι₁ cell).app ⟨T⟩).toFunctor
  have hfaith : L.Faithful := ⟨fun {x y f g} hfg => by
    apply ObjectProperty.hom_ext
    exact congrArg (fun τ => τ.snd) hfg⟩
  have hfull : L.Full := ⟨fun {x y} φ => by
    refine ⟨ObjectProperty.homMk φ.snd, ?_⟩
    refine CategoricalPullback.hom_ext ?_ rfl
    apply ObjectProperty.hom_ext
    exact (cancel_mono (L.obj y).iso.hom).1
      ((L.map (X := x) (Y := y) (ObjectProperty.homMk φ.snd)).w.trans φ.w.symm)⟩
  have hess : L.EssSurj := ⟨fun z => by
    have : (P.prop ⟨T⟩).IsClosedUnderIsomorphisms := hP ⟨T⟩
    have hx : P₁.prop ⟨T⟩ z.snd :=
      (hmem ⟨T⟩ z.snd).2 ((P.prop _).prop_of_iso z.iso z.fst.property)
    let x : (C₁.openComplement X).1.X.toSchPseudofunctor.obj ⟨T⟩ := ⟨z.snd, hx⟩
    let e₁ : (L.obj x).fst ≅ z.fst :=
      ObjectProperty.isoMk _ ((L.obj x).iso ≪≫ z.iso.symm)
    refine ⟨x, ⟨CategoricalPullback.mkIso e₁ (Iso.refl z.snd) ?_⟩⟩
    change ((L.obj x).iso.hom ≫ z.iso.inv) ≫ z.iso.hom =
      (L.obj x).iso.hom ≫ (m.left.app ⟨T⟩).toFunctor.map (𝟙 z.snd)
    exact (Category.assoc _ _ _).trans
      (congrArg _ (z.iso.inv_hom_id.trans (CategoryTheory.Functor.map_id _ _).symm))⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- A representable smooth morphism followed by a flat morphism to a scheme is flat. -/
private theorem isFlatMorphismDMStacks_comp_of_smooth {X Y : StackInGroupoids.{u}}
    {L : Scheme.{u}} (m : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y (schemeStack L))
    (hm : IsRepresentableWith (HoldsViaSome @Smooth) m) (hg : IsFlatMorphismDMStacks g)
    (hY : IsDeligneMumford Y) : IsFlatMorphismDMStacks (m.vcomp g) := by
  obtain ⟨A, a, haE, haS⟩ := hY.exists_etale_atlas
  obtain ⟨σ, hσ, -⟩ := schemeStackHom_representation (a.vcomp g)
  have hσf : Flat σ := flat_of_isFlatMorphismDMStacks g hg a haE haS σ hσ
  obtain ⟨R, π, hπ⟩ := ((isRepresentableWith_iff _).mp hm).2.2 A a
  let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let p₀ : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace V) :=
    HodgeAtoms.Stack.ofPresheafHom π.a
  have hp₀ := atlas_isRepresentable_public V π.a π.isEtaleAtlas
  let e := R.bicategoricalEquivalence
  have hpE := (isRepresentableWith_vcomp_equivalence_hom_iff _ e p₀).1 hp₀.1
  have hpS := (isRepresentableWith_vcomp_equivalence_hom_iff _ e p₀).1 hp₀.2
  let p : StackInGroupoids.Hom (schemeStack π.U) (twoFibreProductStack m a) := p₀.vcomp e.hom
  let fst : StackInGroupoids.Hom (twoFibreProductStack m a) X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m a
  let snd : StackInGroupoids.Hom (twoFibreProductStack m a) (schemeStack A) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m a
  have cE : IsRepresentableWith (HoldsViaSome @Etale) (p.vcomp fst) :=
    compositionRepresentableEtale p fst hpE
      (isRepresentableEtale_twoFiberProduct_fst haE X.isGroupoid m)
  have cS : IsRepresentableWith (HoldsViaSome @Surjective) (p.vcomp fst) :=
    compositionRepresentableSurjective p fst hpE hpS
      (twoFiberProductFst_isRepresentableWith_gen m a X.isGroupoid (schemeStack A).isGroupoid haS)
  obtain ⟨s, hs, -⟩ := schemeStackHom_representation (p.vcomp snd)
  have h1 : homOfStrongTrans (p.vcomp snd) = π.a ≫ R.toBase := by
    ext d x
    exact (R.toBase_app d (π.a.app d x)).symm
  have h2 : yoneda.map s = π.a ≫ R.toBase := by
    rw [← h1, hs]
    ext d x
    rfl
  have hsS : Smooth s := by
    have h3 : yoneda.preimage (π.a ≫ R.toBase) = s := by
      rw [← h2, Functor.preimage_map]
    exact h3 ▸ hπ
  obtain ⟨θ⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian m a).twoCell
  have hc : (p.vcomp fst).vcomp (m.vcomp g) = schemeStackMap (s ≫ σ) := by
    refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
    let p' : (schemeStack π.U).toSchPseudofunctor ⟶
      (twoFibreProductStack m a).toSchPseudofunctor := p
    let f' : (twoFibreProductStack m a).toSchPseudofunctor ⟶ X.toSchPseudofunctor := fst
    let s' : (twoFibreProductStack m a).toSchPseudofunctor ⟶
      (schemeStack A).toSchPseudofunctor := snd
    let m' : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := m
    let a' : (schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := a
    let g' : Y.toSchPseudofunctor ⟶ (schemeStack L).toSchPseudofunctor := g
    have e₁ : (p' ≫ f') ≫ (m' ≫ g') ≅ (p' ≫ s') ≫ (a' ≫ g') :=
      α_ p' f' (m' ≫ g') ≪≫ Bicategory.whiskerLeftIso p' ((α_ f' m' g').symm ≪≫
        Bicategory.whiskerRightIso θ g' ≪≫ α_ s' a' g') ≪≫ (α_ p' s' (a' ≫ g')).symm
    refine e₁ ≪≫ eqToIso ?_
    change (p.vcomp snd).vcomp (a.vcomp g) = schemeStackMap (s ≫ σ)
    rw [hs, hσ, schemeStackMap_comp_eq]
  refine isFlatMorphismDMStacks_of_atlas (m.vcomp g) (p.vcomp fst) cE cS ?_
  have h4 : homOfStrongTrans ((p.vcomp fst).vcomp (m.vcomp g)) = yoneda.map (s ≫ σ) := by
    rw [hc]
    ext d x
    rfl
  rw [h4, Functor.preimage_map]
  infer_instance

/-- **Deformation spaces along a smooth base change.** A deformation space of the base change of a
closed immersion along a representable smooth morphism inherits the geometry of a deformation space
of the original immersion. -/
@[blueprint "deformation_space_geometry_smooth_base_change"]
theorem deformationSpace_geometry_of_smooth_base_change {k : Type u} [Field k]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of k))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hps : IsRepresentableWith (HoldsViaSome @Smooth) p.left)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hD : IsSeparatedDMFiniteType D.total) (hpar : IsFlatMorphismDMStacks D.parameter)
    (hprod : let B := Spec (CommRingCat.of k)
      let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      let U := (D.zero.openComplement D.total).1
      let j := (D.zero.openComplement D.total).2
      ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
        b.vcomp (schemeStackMap G.ι) = j.left.vcomp D.parameter ∧
        IsTwoCartesian D.openProjection.left b Z.toBase
          (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))))
    (hflat : IsFlatMorphismDMStacks D.openProjection.left)
    (hdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1) :
    IsSeparatedDMFiniteType D₁.total ∧ IsFlatMorphismDMStacks D₁.parameter ∧
    (let B := Spec (CommRingCat.of k)
      let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      let U := (D₁.zero.openComplement D₁.total).1
      let j := (D₁.zero.openComplement D₁.total).2
      ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
        b.vcomp (schemeStackMap G.ι) = j.left.vcomp D₁.parameter ∧
        IsTwoCartesian D₁.openProjection.left b Z₁.toBase
          (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)))) ∧
    IsFlatMorphismDMStacks D₁.openProjection.left ∧
    IsPureRelativeDimensionDMStacks D₁.openProjection.left 1 ∧
    IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total) := by
  obtain ⟨m, hm, -, -, hfl⟩ := stackDeformation_baseChange_square p q sq D D₁ hZ hZ₁
  have hpflat : IsFlatMorphismDMStacks p.left := by
    refine isFlatMorphismDMStacks_of_isRepresentableWith p.left ?_
    obtain ⟨h1, h2, h3⟩ := (isRepresentableWith_iff _).mp hps
    refine (isRepresentableWith_iff _).mpr ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨M, π, hπ⟩ := h3 T t
    have : Smooth (yoneda.preimage (π.a ≫ M.toBase)) := hπ
    exact ⟨M, π, inferInstance⟩
  have hcart := hfl hpflat
  have hD₁ : IsSeparatedDMFiniteType D₁.total := by
    obtain ⟨e, he, -, -⟩ := isTwoCartesian_equiv_twoFibreProduct p D.projection D₁.projection m
      hcart
    obtain ⟨e', he', -, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
    exact isSeparatedDMFiniteType_of_isFiberwiseEquiv e' he'
      (twoFibreProduct_dmFiniteType hZ₁ hZ hD p D.projection)
  have hmS : IsRepresentableWith (HoldsViaSome @Smooth) m.left :=
    isRepresentableWith_fst_of_isTwoCartesian hcart hps
  have hpar₁ : IsFlatMorphismDMStacks D₁.parameter := by
    rw [← hm]
    exact isFlatMorphismDMStacks_comp_of_smooth m.left D.parameter hmS hpar hD.1
  have hzero : ∀ (S : Scheme.{u}) (x : D₁.total.X.toSchPseudofunctor.obj ⟨op S⟩),
      D₁.zero.objects.prop ⟨op S⟩ x ↔
        D.zero.objects.prop ⟨op S⟩ ((m.left.app ⟨op S⟩).toFunctor.obj x) := by
    intro S x
    rw [deformation_zero_prop_iff D₁, deformation_zero_prop_iff D, ← hm]
    rfl
  obtain ⟨mU, hU⟩ := exists_openComplement_isTwoCartesian D₁.total D.total m D.zero D₁.zero hzero
  have hO : IsTwoCartesian mU.left D₁.openProjection.left D.openProjection.left p.left := by
    refine isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap hcart)
      (isTwoCartesian_swap hU) D₁.openProjection_left D.openProjection_left)
  have hfd : IsFlatMorphismDMStacks D₁.openProjection.left ∧
      IsPureRelativeDimensionDMStacks D₁.openProjection.left 1 := by
    obtain ⟨⟨h₁, h₂, h₃, P, k₁, k₂, β, hβ⟩, hapex, -, hsnd⟩ := hO
    have key := twoCartesianSquare_snd_flat_pure ⟨h₁, h₂, h₃, P, k₁, k₂, β, hβ⟩ hflat hdim
    change P = (D₁.zero.openComplement D₁.total).1.X.toSchPseudofunctor at hapex
    subst hapex
    cases eq_of_heq hsnd
    exact key
  obtain ⟨hC, -⟩ := stackDeformationSpecialization_spec D₁ hZ₁ hD₁ hpar₁ hfd.1 hfd.2 0
  refine ⟨hD₁, hpar₁, ?_, hfd.1, hfd.2, hC⟩
  intro B G U j
  obtain ⟨b, hb, hbsq⟩ := hprod
  let j₁ : StackInGroupoids.Hom U.X D₁.total.X := j.left
  let jD : StackInGroupoids.Hom (D.zero.openComplement D.total).1.X D.total.X :=
    (D.zero.openComplement D.total).2.left
  refine ⟨mU.left.vcomp b, ?_, ?_⟩
  · refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
    have θ := hU.twoCell.some
    let a : U.X.toSchPseudofunctor ⟶
      (D.zero.openComplement D.total).1.X.toSchPseudofunctor := mU.left
    let b' : (D.zero.openComplement D.total).1.X.toSchPseudofunctor ⟶
      (schemeStack G.toScheme).toSchPseudofunctor := b
    let ι' : (schemeStack G.toScheme).toSchPseudofunctor ⟶
      (schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor := schemeStackMap G.ι
    let j' : (D.zero.openComplement D.total).1.X.toSchPseudofunctor ⟶
      D.total.X.toSchPseudofunctor := jD
    let par : D.total.X.toSchPseudofunctor ⟶
      (schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor := D.parameter
    let j₁' : U.X.toSchPseudofunctor ⟶ D₁.total.X.toSchPseudofunctor := j₁
    let m' : D₁.total.X.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := m.left
    have hb' : b' ≫ ι' = j' ≫ par := hb
    have hm' : m' ≫ par = (show D₁.total.X.toSchPseudofunctor ⟶
        (schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor from D₁.parameter) := hm
    exact α_ a b' ι' ≪≫ Bicategory.whiskerLeftIso a (eqToIso hb') ≪≫ (α_ a j' par).symm ≪≫
      Bicategory.whiskerRightIso θ par ≪≫ α_ j₁' m' par ≪≫
      Bicategory.whiskerLeftIso j₁' (eqToIso hm')
  · exact isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap hbsq) hO
      rfl (CategoryTheory.Over.w p).symm)

end HodgeAtoms.Stack
