module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_source
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.rational_chow_finsupp_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local instance sectionGysinStrongTransCategory (X Y : SchPseudofunctor.{u}) :
    Category (Pseudofunctor.StrongTrans X Y) :=
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory (B := LocallyDiscrete Scheme.{u}ᵒᵖ)
    (C := Cat.{u, u + 1}) (F := X) (G := Y)

/-- Weakening the scheme property inside `IsRepresentableWith (HoldsViaSome _)`. -/
private theorem isRepresentableWith_holdsViaSome_mono'
    {F G : SchPseudofunctor.{u}} {m : F.StrongTrans G}
    {P Q : MorphismProperty Scheme.{u}}
    (hPQ : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), P g → Q g)
    (hm : IsRepresentableWith (HoldsViaSome P) m) :
    IsRepresentableWith (HoldsViaSome Q) m := by
  refine ⟨hm.1, hm.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hm.2.2 T t
  obtain ⟨π, hπ⟩ := hR
  exact ⟨R, π, hPQ _ hπ⟩

/-- A strong transformation between scheme stacks is the scheme map induced by the
corresponding presheaf morphism. -/
private theorem strongTrans_eq_schemeStackMap_of {U T : Scheme.{u}}
    (s : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) :
    s = HodgeAtoms.schemeStackMap (yoneda.preimage (homOfStrongTrans s)) := by
  apply strongTrans_eq_of_pt
  intro V x
  have h : (homOfStrongTrans s).app (op V) x.down.as =
      x.down.as ≫ yoneda.preimage (homOfStrongTrans s) := by
    conv_lhs => rw [← yoneda.map_preimage (homOfStrongTrans s)]
    rfl
  exact h

/-- A representable étale morphism between scheme stacks corresponds to an étale map of
schemes. -/
private theorem etale_preimage_of_isRepresentableWith_etale {U T : Scheme.{u}}
    {s : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Etale) s) :
    Etale (yoneda.preimage (homOfStrongTrans s)) := by
  let φ := yoneda.preimage (homOfStrongTrans s)
  have hEq : s = HodgeAtoms.schemeStackMap φ := strongTrans_eq_schemeStackMap_of s
  have hs' : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap φ) := by
    rw [← hEq]
    exact hs
  exact etale_of_isRepresentableWith_etale_schemeStackMap φ hs'

/-- A morphism representable by algebraic spaces with étale projections is flat. -/
private theorem isFlatMorphismDMStacks_of_representableWith_etale
    {X Y : StackInGroupoids.{u}} (f : X.Hom Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    IsFlatMorphismDMStacks f := by
  refine isFlatMorphismDMStacks_of_isRepresentableWith f ?_
  refine isRepresentableWith_holdsViaSome_mono' ?_ hf
  intro A B g hg
  haveI : Etale g := hg
  infer_instance

/-- A morphism from a scheme stack to a stack that is representable by algebraic spaces with
étale projections has pure relative dimension zero. -/
private theorem pureRelativeDimensionDMStacks_zero_of_representableWith_etale
    {A : Scheme.{u}} {Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom (schemeStack A) Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    IsPureRelativeDimensionDMStacks f 0 := by
  classical
  intro T t
  constructor
  · obtain ⟨R, _⟩ := hf.2.2 T t
    obtain ⟨U, a, hAtlas⟩ := R.isAlgebraicSpace.exists_etaleAtlas
    let π : EtalePresentation R.space := ⟨U, a, hAtlas⟩
    have hπ := etalePresentation_representable π
    let p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
      (Pseudofunctor.ofPresheafMap.{u + 1} π.a).vcomp R.bicategoricalEquivalence.hom
    refine ⟨U, p, ?_, ?_⟩
    · exact (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Etale) R.bicategoricalEquivalence _).mp hπ.1
    · exact (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Surjective) R.bicategoricalEquivalence _).mp hπ.2
  · intro U p hpE _hpS
    have hsq := stackTwoFibreProductCartesianCell_isTwoCartesian f t
    have hsw := isTwoCartesian_swap hsq
    have hsnd : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) :=
      isRepresentableWith_fst_of_isTwoCartesian hsw hf
    have hcomp := compositionRepresentableEtale p
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) hpE hsnd
    have het : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) :=
      etale_preimage_of_isRepresentableWith_etale hcomp
    haveI : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) := het
    exact PureRelativeDimension.of_locallyQuasiFinite _

/-- Atlases of base changes of a representable étale morphism from a scheme stack are locally
of finite type over the test scheme. -/
private theorem locallyOfFiniteType_atlas_of_representableWith_etale
    {A : Scheme.{u}} {Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom (schemeStack A) Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
      (U : Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      LocallyOfFiniteType
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) := by
  intro T t U p hpE _hpS
  have hsq := stackTwoFibreProductCartesianCell_isTwoCartesian f t
  have hsnd : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq) hf
  have hcomp := compositionRepresentableEtale p
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) hpE hsnd
  have het : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) :=
    etale_preimage_of_isRepresentableWith_etale hcomp
  haveI : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) := het
  infer_instance

/-- The section-projection composite has flatness and pure relative dimension zero. -/
theorem sectionProjection_flat_pure
    {K : Type u} [Field K]
    {M C : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (pi : StackOver.Hom C M) (s : StackOver.Hom M C)
    (hs : ∀ (T : Scheme.{u}) (x : StackInGroupoids.Hom (schemeStack T) M.X),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
        ((x.vcomp s.left).vcomp pi.left) x)) :
    IsFlatMorphismDMStacks (s.left.vcomp pi.left) ∧
      IsPureRelativeDimensionDMStacks (s.left.vcomp pi.left) 0 := by
  obtain ⟨A, a, haE, haS⟩ := hM.1.exists_etale_atlas
  have hfl : ∀ (x : StackInGroupoids.Hom (schemeStack A) M.X),
      IsRepresentableWith (HoldsViaSome @Etale) (x.vcomp (s.left.vcomp pi.left)) →
      IsFlatMorphismDMStacks (x.vcomp (s.left.vcomp pi.left)) :=
    fun x hx => isFlatMorphismDMStacks_of_representableWith_etale _ hx
  have hcomp_iso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack A).toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor))
      (a.vcomp (s.left.vcomp pi.left)) a) := by
    obtain ⟨e⟩ := hs A a
    refine ⟨?iso⟩
    -- `a.vcomp (s.left.vcomp pi.left)` is equal to `(a.vcomp s.left).vcomp pi.left`
    exact (eqToIso (strongTrans_vcomp_assoc a s.left pi.left).symm) ≪≫ e
  let g : StackInGroupoids.Hom (schemeStack A) M.X := a.vcomp (s.left.vcomp pi.left)
  have hrepG : IsRepresentableWith (HoldsViaSome @Etale) g := by
    obtain ⟨e⟩ := hcomp_iso
    exact isRepresentableWith_of_iso e.symm haE
  have hflatG := isFlatMorphismDMStacks_of_representableWith_etale g hrepG
  have hpureG := pureRelativeDimensionDMStacks_zero_of_representableWith_etale g hrepG
  have hlftG := locallyOfFiniteType_atlas_of_representableWith_etale g hrepG
  exact isFlat_and_pure_of_representable_etale_surjective_comp
    (f := s.left.vcomp pi.left) (q := a) haE haS hflatG hpureG hlftG


/-- Pulling back a closed substack along the section-projection composite gives the same closed
substack. -/
private theorem inverseImage_sectionProjection_eq
    {K : Type u} [Field K]
    {M C : StackOver (Spec (CommRingCat.of K))}
    (pi : StackOver.Hom C M) (s : StackOver.Hom M C)
    (hs : ∀ (T : Scheme.{u}) (x : StackInGroupoids.Hom (schemeStack T) M.X),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
        ((x.vcomp s.left).vcomp pi.left) x))
    (f : M.X.Hom M.X)
    (hf : f = s.left.vcomp pi.left)
    (Q : ClosedSubstack M.X) :
    Q.inverseImage f = Q := by
  classical
  have hQprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : M.X.toSchPseudofunctor.obj T),
      Q.objects.prop T x ↔ Q.objects.prop T ((f.app T).toFunctor.obj x) := by
    intro T x
    rcases T with ⟨T₀⟩
    rcases T₀ with ⟨U⟩
    let e := TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv U M.X
    let t : StackInGroupoids.Hom (schemeStack U) M.X := e.inverse.obj x
    obtain ⟨hIso⟩ := hs U t
    have hEq : (t.vcomp s.left).vcomp pi.left = t.vcomp f :=
      (strongTrans_vcomp_assoc t s.left pi.left).trans
        (congrArg (fun g : M.X.Hom M.X => Pseudofunctor.StrongTrans.vcomp t g) hf.symm)
    have hIso' : t.vcomp f ≅ t := (eqToIso hEq.symm) ≪≫ hIso
    have hCounit : e.functor.obj t ≅ x := e.counitIso.app x
    have hmap : e.functor.obj (t.vcomp f) =
        (f.app (LocallyDiscrete.mk (op U))).toFunctor.obj (e.functor.obj t) := by
      simp only [e, TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv_functor]
      exact (Pseudofunctor.yonedaEvaluation_obj M.X.toSchPseudofunctor U (t.vcomp f)).trans
        (congrArg (fun z => (f.app (LocallyDiscrete.mk (op U))).toFunctor.obj z)
          (Pseudofunctor.yonedaEvaluation_obj M.X.toSchPseudofunctor U t).symm)
    have hIsoEval : e.functor.obj (t.vcomp f) ≅ e.functor.obj t :=
      e.functor.mapIso hIso'
    have hIsoTheta : (f.app (LocallyDiscrete.mk (op U))).toFunctor.obj
        (e.functor.obj t) ≅ e.functor.obj t := by
      rw [← hmap]
      exact hIsoEval
    have hIsoX : (f.app (LocallyDiscrete.mk (op U))).toFunctor.obj x ≅ x :=
      (f.app (LocallyDiscrete.mk (op U))).toFunctor.mapIso hCounit.symm ≪≫
        hIsoTheta ≪≫ hCounit
    haveI : (Q.objects.prop (LocallyDiscrete.mk (op U))).IsClosedUnderIsomorphisms :=
      Q.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    exact (ObjectProperty.prop_iff_of_iso
      (P := Q.objects.prop (LocallyDiscrete.mk (op U))) hIsoX).symm
  obtain ⟨Z, _hZprop, hZuniq⟩ := ClosedSubstack.existsUnique_inverseImage Q f
  have hInv : Q.inverseImage f = Z :=
    hZuniq (Q.inverseImage f) (fun T x => ClosedSubstack.mem_inverseImage_iff Q f T x)
  have hQ : Q = Z := hZuniq Q hQprop
  exact hInv.trans hQ.symm

/-- Flat pullback along the section-projection composite is the identity, up to degree
transport. -/
theorem sectionProjection_flatPullback_reindex
    {K : Type u} [Field K]
    {M C : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (pi : StackOver.Hom C M) (s : StackOver.Hom M C)
    (hs : ∀ (T : Scheme.{u}) (x : StackInGroupoids.Hom (schemeStack T) M.X),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
        ((x.vcomp s.left).vcomp pi.left) x))
    (theta : StackOver.Hom M M)
    (htheta : theta.left = s.left.vcomp pi.left)
    (hflat : IsFlatMorphismDMStacks theta.left)
    (hpure : IsPureRelativeDimensionDMStacks theta.left 0)
    (m : ℤ) (x : rationalChowGroup M.X m) :
    rationalChowFlatPullback hM hM theta hflat 0 hpure m x =
      rationalChowReindex (Int.add_zero m).symm x := by
  classical
  let f : M.X.Hom M.X := theta.left
  have hf : f = s.left.vcomp pi.left := htheta
  by_cases hm : m < 0
  · haveI : Subsingleton (rationalChowGroup M.X (m + ((0 : ℕ) : ℤ))) :=
      rationalChowGroup_subsingleton_of_neg M.X (m + ((0 : ℕ) : ℤ)) (by omega)
    exact Subsingleton.elim _ _
  · have hm0 : 0 ≤ m := le_of_not_gt hm
    let e := (rationalChowQuotientComparison M hM m).exists.choose
    let A : rationalChowGroup M.X m →ₗ[ℚ] rationalChowGroup M.X (m + ((0 : ℕ) : ℤ)) :=
      rationalChowFlatPullback hM hM theta hflat 0 hpure m
    let B : rationalChowGroup M.X m →ₗ[ℚ] rationalChowGroup M.X (m + ((0 : ℕ) : ℤ)) :=
      rationalChowReindex (Int.add_zero m).symm
    have hAB : A = B := by
      apply rationalChowFinsupp_ext (rationalEquivalenceSubspace K M hM m) e
      intro W
      have hclass : e (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ))) =
          closedSubstackFundamentalChowClass M hM W.1.W m :=
        (closedSubstackFundamentalChowClass_eq_quotient_single hM W.1 m W.2).symm
      change rationalChowFlatPullback hM hM theta hflat 0 hpure m
          (e (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))) =
        rationalChowReindex (Int.add_zero m).symm
          (e (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ))))
      rw [hclass]
      calc
        rationalChowFlatPullback hM hM theta hflat 0 hpure m
            (closedSubstackFundamentalChowClass M hM W.1.W m) =
          closedSubstackFundamentalChowClass M hM (W.1.W.inverseImage f)
            (m + ((0 : ℕ) : ℤ)) := by
          change rationalChowFlatPullback hM hM theta hflat 0 hpure m
              (closedSubstackFundamentalChowClass M hM W.1.W m) =
            closedSubstackFundamentalChowClass M hM (W.1.W.inverseImage theta.left)
              (m + ((0 : ℕ) : ℤ))
          exact rationalChowFlatPullback_closedSubstackFundamentalChowClass hM hM theta hflat hpure W.1.W
        _ = closedSubstackFundamentalChowClass M hM W.1.W (m + ((0 : ℕ) : ℤ)) := by
          rw [inverseImage_sectionProjection_eq pi s hs f hf W.1.W]
        _ = rationalChowReindex (Int.add_zero m).symm
            (closedSubstackFundamentalChowClass M hM W.1.W m) :=
          (closedSubstackFundamentalChowClass_reindex hM W.1.W (Int.add_zero m).symm).symm
    exact LinearMap.congr_fun hAB x


end HodgeAtoms.Stack
