module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ordinary_fundamental_class_of_smooth_dm_stack_in_rational_chow
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedFunctorSplit
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Chow.OpenRestriction
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

/-- For a separated smooth finite-type complex scheme `T` of pure relative dimension `d`, the
ordinary fundamental class of its representable stack `h_T` in `CH_d(h_T)_ℚ` maps under the
scheme–stack Chow comparison to `1 ⊗ [T]_d`, where `[T]_d` is the fundamental `d`-cycle of `T`. -/
@[blueprint "incidence_correlator_count_smooth_scheme_fundamental_class"]
theorem incidence_correlator_count_smooth_scheme_fundamental_class
    (T : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d T.hom]
    [IsSeparated T.hom] [QuasiCompact T.hom]
    [IsLocallyNoetherian T.left] :
    letI : Smooth T.hom := SmoothOfRelativeDimension.smooth d T.hom
    letI : T.left.Over (Spec (CommRingCat.of ℂ)) := ⟨T.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (CommRingCat.of ℂ)) :=
      (inferInstance : LocallyOfFiniteType T.hom)
    let TStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack T.left, schemeStackMap T.hom⟩
    ∀ (hT : IsDeligneMumford TStack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack TStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack TStack)
      (hSmoothT : SmoothAlgebraicStackOfDimension TStack (d : ℤ)),
      let eT := (exists_addEquiv_chowGroup_schemeStack ℂ T.left (d : ℤ)).choose
      LinearMap.lTensor ℚ eT.toAddMonoidHom.toIntLinearMap
          (ordinaryFundamentalClass TStack (d : ℤ) hT.1 hT.2.1 hT.2.2 hSmoothT) =
        (1 : ℚ) ⊗ₜ[ℤ]
          TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) := by
  classical
  intro TStack hT _hSmoothT eT
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth d T.hom
  let : T.left.Over (Spec (CommRingCat.of ℂ)) := ⟨T.hom⟩
  have : LocallyOfFiniteType (T.left ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType T.hom)
  have : CompactSpace T.left := ⟨by
    simpa only [Set.preimage_univ] using
      QuasiCompact.isCompact_preimage (f := T.hom) Set.univ isOpen_univ isCompact_univ⟩
  have : IsNoetherian T.left := {}
  have : NoetherianSpace T.left := inferInstance
  have hTred : IsReduced T.left := isReduced_of_smooth T.hom
  have hRepOfEquiv : ∀ {X Y : StackInGroupoids.{0}} (e : X ⟶ Y),
      StackInGroupoids.Hom.IsFiberwiseEquiv e →
      ∀ (P : BaseHomProperty.{0}), (∀ S : Scheme.{0}, P (𝟙 (yoneda.obj S))) →
      IsRepresentableWith P (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor) e :=
    fun e he P hP => IsRepresentableWith.of_fiberwiseEquiv e he P hP
  have hHoldsId : ∀ (Q : MorphismProperty Scheme.{0}), (∀ S : Scheme.{0}, Q (𝟙 S)) →
      ∀ S : Scheme.{0}, HoldsViaSome Q (𝟙 (yoneda.obj S)) := by
    intro Q hQ S
    let π : EtalePresentation (yoneda.obj S) :=
      ⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩
    refine ⟨π, ?_⟩
    change Q (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
    rw [Category.comp_id, ← yoneda.map_id, yoneda.preimage_map]
    exact hQ S
  have hIdEquiv : ∀ (X : StackInGroupoids.{0}),
      StackInGroupoids.Hom.IsFiberwiseEquiv
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor : X ⟶ X) := by
    intro X
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro S
    change (𝟭 _).IsEquivalence
    infer_instance
  -- Homeomorphism `T.left ≃ₜ StackPoints TStack.X` and field-point compatibility.
  set wholeT := (top_isClosedSubstack TStack.X).choose
  have hWholeVal : wholeT.objects.prop = fun _ _ => ⊤ := (top_isClosedSubstack TStack.X).choose_spec
  set φ : T.left → StackPoints TStack.X :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id TStack.X.toSchPseudofunctor)
  have hφ_homeo : IsHomeomorph φ := isHomeomorph_stackPointsOfScheme_id T.left
  let eφ : T.left ≃ₜ StackPoints TStack.X := hφ_homeo.homeomorph
  have heφ_apply : ∀ x : T.left, eφ x = φ x := fun _ => rfl
  have hFieldPointEq : ∀ {S : Scheme.{0}} (hS : IsSpecOfField S) (f : S ⟶ T.left) (s : S),
      (show StackPoints TStack.X from Quot.mk _ ⟨S, hS, ⟨⟨f⟩⟩⟩) = eφ (f s) := by
    intro S hS f s
    obtain ⟨K, hK, ⟨eK⟩⟩ := hS
    let _ : Field K := hK.toField
    let eK' : S ≅ Spec (CommRingCat.of K) := eK
    have hSubS : Subsingleton S := ⟨fun a b => by
      rw [← Scheme.hom_inv_apply eK' a, ← Scheme.hom_inv_apply eK' b,
        Subsingleton.elim (eK'.hom a) (eK'.hom b)]⟩
    have hRes := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T.left (eK'.inv ≫ f)
    let x₀ : T.left := (eK'.inv ≫ f) (IsLocalRing.closedPoint K)
    let k : S ⟶ Spec (T.left.residueField x₀) :=
      eK'.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (eK'.inv ≫ f)))
    have hk : k ≫ T.left.fromSpecResidueField x₀ = f := by
      dsimp only [k]
      rw [Category.assoc, hRes, Iso.hom_inv_id_assoc]
    have hx₀ : x₀ = f s :=
      (Scheme.Hom.comp_apply eK'.inv f (IsLocalRing.closedPoint K)).trans
        (congrArg f (Subsingleton.elim _ _))
    rw [← hx₀]
    apply Quot.sound
    refine ⟨S, ⟨K, hK, ⟨eK'⟩⟩, 𝟙 S, k, ⟨?_⟩⟩
    have heq : pt (yoneda.obj T.left)
        (((schemeStack T.left).toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj
          (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨f⟩⟩)) =
        pt (yoneda.obj T.left)
          (((schemeStack T.left).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
            (((schemeStack T.left).toSchPseudofunctor.map
              (T.left.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
              (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨𝟙 T.left⟩⟩))) := by
      change 𝟙 S ≫ f = k ≫ T.left.fromSpecResidueField x₀ ≫ 𝟙 T.left
      rw [Category.id_comp, Category.comp_id, hk]
    exact ⟨homOfEq (yoneda.obj T.left) heq, homOfEq (yoneda.obj T.left) heq.symm,
      Discrete.hom_eq, Discrete.hom_eq⟩
  -- Whole stack atlas `p_whole : schemeStack T.left ⟶ wholeT.toStack`.
  have hWholeMem : ∀ (S : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (schemeStack T.left).toSchPseudofunctor.obj S),
      wholeT.objects.prop S
        (((Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor).app S).toFunctor.obj w) := by
    intro S w
    rw [hWholeVal]
    trivial
  let p_whole : StackInGroupoids.Hom (schemeStack T.left) wholeT.toStack :=
    wholeT.lift (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) hWholeMem
  have hIwhole : (wholeT.objects : TStack.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    wholeT.isClosedUnderMapObj
  have hIdEt : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) :=
    hRepOfEquiv _ (hIdEquiv (schemeStack T.left)) (HoldsViaSome @Etale)
      (hHoldsId @Etale fun _ => inferInstance)
  have hIdSurj : IsRepresentableWith (HoldsViaSome @Surjective)
      (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) :=
    hRepOfEquiv _ (hIdEquiv (schemeStack T.left)) (HoldsViaSome @Surjective)
      (hHoldsId @Surjective fun _ => inferInstance)
  have hpw_et : IsRepresentableWith (HoldsViaSome @Etale) p_whole :=
    (closedSubstackTop_repIff hIwhole hWholeVal
      (wholeT.lift_comp_inclusion _ hWholeMem).symm _).mp hIdEt
  have hpw_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_whole :=
    (closedSubstackTop_repIff hIwhole hWholeVal
      (wholeT.lift_comp_inclusion _ hWholeMem).symm _).mp hIdSurj
  -- For each irreducible component `C` of `T.left`, construct its clopen subscheme `U_C`,
  -- its integral closed substack `V_C`, and the fiberwise equivalence `p_C : h_{U_C} ≃ V_C`.
  have hFinComp : (irreducibleComponents T.left).Finite :=
    AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
  let UComp (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) : T.left.Opens :=
    ⟨C, Hironaka.Resolution.isOpen_of_mem_irreducibleComponents_of_smooth T.hom hC⟩
  have hUC_range : ∀ C (hC : C ∈ irreducibleComponents T.left),
      Set.range (UComp C hC).ι = C := fun C hC =>
    congrArg SetLike.coe (UComp C hC).opensRange_ι
  have hUC_irr : ∀ C (hC : C ∈ irreducibleComponents T.left),
      IrreducibleSpace (UComp C hC).toScheme := by
    intro C hC
    have hEmb := (UComp C hC).ι.isOpenEmbedding
    have hIrrC : IsIrreducible C := hC.1
    have hPre : (UComp C hC).ι ⁻¹' C = Set.univ := by
      ext x
      exact iff_true_intro x.2
    have hNonempty : Nonempty (UComp C hC).toScheme := by
      obtain ⟨x, hx⟩ := hIrrC.nonempty
      rw [← hUC_range C hC] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y⟩
    have hPreirr : IsPreirreducible (Set.univ : Set (UComp C hC).toScheme) := by
      rw [← hPre]
      exact hIrrC.2.preimage hEmb
    exact { isPreirreducible_univ := hPreirr, toNonempty := hNonempty }
  have hUC_int : ∀ C (hC : C ∈ irreducibleComponents T.left),
      IsIntegral (UComp C hC).toScheme := by
    intro C hC
    have := hUC_irr C hC
    have : IsReduced (UComp C hC).toScheme := isReduced_of_isOpenImmersion (UComp C hC).ι
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have hUC_smooth : ∀ C (hC : C ∈ irreducibleComponents T.left),
      SmoothOfRelativeDimension d ((UComp C hC).ι ≫ T.hom) := by
    intro C hC
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := d) (UComp C hC).ι T.hom)
  have hUC_dim : ∀ C (hC : C ∈ irreducibleComponents T.left),
      topologicalKrullDim (UComp C hC).toScheme = (d : WithBot ℕ∞) := by
    intro C hC
    have := hUC_int C hC
    have := hUC_smooth C hC
    rw [AlgebraicGeometry.Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := (UComp C hC).ι ≫ T.hom) (d := d)
  let VComp (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) :
      IntegralClosedSubstack TStack :=
    (exists_integralClosedSubstack_of_isClosed_of_isIrreducible TStack hT (eφ '' C)
      (eφ.isClosedMap C (isClosed_of_mem_irreducibleComponents C hC))
      (hC.1.image eφ eφ.continuous.continuousOn)).choose
  have hVComp_spec : ∀ C (hC : C ∈ irreducibleComponents T.left)
      (a : StackFieldPoint TStack.X.toSchPseudofunctor),
      (VComp C hC).W.objects.prop ⟨op a.S⟩ a.x ↔
        (show StackPoints TStack.X from Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ eφ '' C :=
    fun C hC =>
      (exists_integralClosedSubstack_of_isClosed_of_isIrreducible TStack hT (eφ '' C)
        (eφ.isClosedMap C (isClosed_of_mem_irreducibleComponents C hC))
        (hC.1.image eφ eφ.continuous.continuousOn)).choose_spec
  -- Characterization of objects in `VComp C hC`: morphisms `g : S ⟶ T.left` with `range g ⊆ C`.
  have hVC_mem_iff : ∀ C (hC : C ∈ irreducibleComponents T.left)
      (S : Scheme.{0}) (g : S ⟶ T.left),
      (VComp C hC).W.objects.prop ⟨op S⟩
          (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨g⟩⟩) ↔
        Set.range g ⊆ C := by
    intro C hC S g
    have hUmem : ∀ (Q : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (w : (schemeStack (UComp C hC).toScheme).toSchPseudofunctor.obj Q),
        (VComp C hC).W.objects.prop Q
          (((schemeStackMap (UComp C hC).ι).app Q).toFunctor.obj w) := by
      have : IsReduced (UComp C hC).toScheme := isReduced_of_isOpenImmersion (UComp C hC).ι
      refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints
        (schemeStackMap (UComp C hC).ι) (VComp C hC).W (fun Q hQ w => ?_)
      rw [hVComp_spec C hC ⟨Q, hQ, ((schemeStackMap (UComp C hC).ι).app ⟨op Q⟩).toFunctor.obj w⟩]
      obtain ⟨K, hK, ⟨eK⟩⟩ := hQ
      let _ : Field K := hK.toField
      let eK' : Q ≅ Spec (CommRingCat.of K) := eK
      let q₀ : Q := eK'.inv (default : Spec (CommRingCat.of K))
      let a : Q ⟶ (UComp C hC).toScheme := pt (yoneda.obj (UComp C hC).toScheme) w
      have hPt := hFieldPointEq ⟨K, hK, ⟨eK'⟩⟩ (a ≫ (UComp C hC).ι) q₀
      change (show StackPoints TStack.X from
        Quot.mk _ ⟨Q, ⟨K, hK, ⟨eK'⟩⟩, ⟨⟨a ≫ (UComp C hC).ι⟩⟩⟩) ∈ eφ '' C
      rw [hPt]
      exact ⟨(UComp C hC).ι (a q₀), (a q₀).2, rfl⟩
    constructor
    · intro hmem
      rintro _ ⟨s, rfl⟩
      have hres := Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj
        (P := ((VComp C hC).W.objects : TStack.X.toSchPseudofunctor.ObjectProperty))
        (self := (VComp C hC).W.isClosedUnderMapObj) hmem (S.fromSpecResidueField s).op.toLoc
      have hspec : IsSpecOfField (Spec (S.residueField s)) :=
        ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
      have hpt := (hVComp_spec C hC ⟨Spec (S.residueField s), hspec, _⟩).mp hres
      obtain ⟨x, hxC, hxEq⟩ := hpt
      have hs₀ : (S.fromSpecResidueField s) (default : Spec (S.residueField s)) = s :=
        Scheme.fromSpecResidueField_apply s _
      have hPt := hFieldPointEq hspec (S.fromSpecResidueField s ≫ g)
        (default : Spec (S.residueField s))
      rw [Scheme.Hom.comp_apply, hs₀] at hPt
      have hxEq' : eφ x = eφ (g s) := hxEq.trans hPt
      rw [← eφ.injective hxEq']
      exact hxC
    · intro hrange
      let g' : S ⟶ (UComp C hC).toScheme := IsOpenImmersion.lift (UComp C hC).ι g (by
        rw [hUC_range C hC]
        exact hrange)
      have hg' : g' ≫ (UComp C hC).ι = g := IsOpenImmersion.lift_fac _ _ _
      have h := hUmem ⟨op S⟩
        (show (schemeStack (UComp C hC).toScheme).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨g'⟩⟩)
      change (VComp C hC).W.objects.prop ⟨op S⟩
        (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨g' ≫ (UComp C hC).ι⟩⟩) at h
      rwa [hg'] at h
  -- Define `pComp C hC : schemeStack (UComp C hC).toScheme ⟶ (VComp C hC).W.toStack`
  -- and show it is a fiberwise equivalence.
  let pComp (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) :
      StackInGroupoids.Hom (schemeStack (UComp C hC).toScheme) (VComp C hC).W.toStack :=
    (VComp C hC).W.lift (schemeStackMap (UComp C hC).ι) (fun S w => by
      obtain ⟨⟨S'⟩⟩ := S
      let a : S' ⟶ (UComp C hC).toScheme := pt (yoneda.obj (UComp C hC).toScheme) w
      have hrange : Set.range (a ≫ (UComp C hC).ι) ⊆ C := by
        rintro _ ⟨s, rfl⟩
        exact (a s).2
      exact (hVC_mem_iff C hC S' (a ≫ (UComp C hC).ι)).mpr hrange)
  have hpComp_equiv : ∀ C (hC : C ∈ irreducibleComponents T.left),
      (pComp C hC).IsFiberwiseEquiv := by
    intro C hC
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro S
    have hFF : ((pComp C hC).app ⟨op S⟩).toFunctor.FullyFaithful :=
      { preimage := fun {x y} ψ => by
          have hcomp : pt (yoneda.obj (UComp C hC).toScheme) x ≫ (UComp C hC).ι =
              pt (yoneda.obj (UComp C hC).toScheme) y ≫ (UComp C hC).ι :=
            Discrete.eq_of_hom (show (show ULift (Discrete (S ⟶ T.left)) from
              ((pComp C hC).app ⟨op S⟩).toFunctor.obj x |>.obj).down ⟶
              (show ULift (Discrete (S ⟶ T.left)) from
                ((pComp C hC).app ⟨op S⟩).toFunctor.obj y |>.obj).down from ψ.hom)
          have hxy : pt (yoneda.obj (UComp C hC).toScheme) x =
              pt (yoneda.obj (UComp C hC).toScheme) y :=
            (cancel_mono (UComp C hC).ι).mp hcomp
          rcases x with ⟨⟨x⟩⟩
          rcases y with ⟨⟨y⟩⟩
          change x = y at hxy
          subst hxy
          exact 𝟙 _
        map_preimage := fun _ => InducedCategory.hom_ext Discrete.hom_eq
        preimage_map := fun _ => Discrete.hom_eq }
    have := hFF.full
    have := hFF.faithful
    have : ((pComp C hC).app ⟨op S⟩).toFunctor.EssSurj := ⟨fun y => by
      rcases y with ⟨⟨⟨gy⟩⟩, hy⟩
      let gy' : S ⟶ T.left := gy
      have hrange : Set.range gy' ⊆ C := (hVC_mem_iff C hC S gy').mp hy
      let g' : S ⟶ (UComp C hC).toScheme := IsOpenImmersion.lift (UComp C hC).ι
        gy' (by rw [hUC_range C hC]; exact hrange)
      have hg' : g' ≫ (UComp C hC).ι = gy' := IsOpenImmersion.lift_fac _ _ _
      refine ⟨⟨⟨g'⟩⟩, ⟨eqToIso ?_⟩⟩
      apply ObjectProperty.FullSubcategory.ext
      change (⟨⟨g' ≫ (UComp C hC).ι⟩⟩ : ULift (Discrete (S ⟶ T.left))) = ⟨⟨gy'⟩⟩
      rw [hg']⟩
    exact {}
  have hpComp_et : ∀ C (hC : C ∈ irreducibleComponents T.left),
      IsRepresentableWith (HoldsViaSome @Etale) (pComp C hC) := fun C hC =>
    hRepOfEquiv (pComp C hC) (hpComp_equiv C hC) (HoldsViaSome @Etale)
      (hHoldsId @Etale fun _ => inferInstance)
  have hpComp_surj : ∀ C (hC : C ∈ irreducibleComponents T.left),
      IsRepresentableWith (HoldsViaSome @Surjective) (pComp C hC) := fun C hC =>
    hRepOfEquiv (pComp C hC) (hpComp_equiv C hC) (HoldsViaSome @Surjective)
      (hHoldsId @Surjective fun _ => inferInstance)
  have hVC_dim : ∀ C (hC : C ∈ irreducibleComponents T.left),
      (VComp C hC).dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) := by
    intro C hC
    rw [← (VComp C hC).dimension_eq_atlas (UComp C hC).toScheme (pComp C hC)
      (hpComp_et C hC) (hpComp_surj C hC), hUC_dim C hC]
    rfl
  let VComp' (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) :
      {W : IntegralClosedSubstack TStack //
        W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)} :=
    ⟨VComp C hC, hVC_dim C hC, Int.natCast_nonneg d⟩
  -- Helper: any integral closed substack `W` has irreducible point-image in `T.left`.
  have hSubstackSupport : ∀ (W : IntegralClosedSubstack TStack),
      ∃ S : Set T.left, IsIrreducible S ∧
        ∀ (Q : Scheme.{0}) (g : Q ⟶ T.left),
          W.W.objects.prop ⟨op Q⟩ (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op Q⟩ from ⟨⟨g⟩⟩) →
            Set.range g ⊆ S := by
    intro W
    obtain ⟨ι, hι, hιmk⟩ := ClosedSubstack.exists_isClosedEmbedding_points W.W
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points TStack.X) :=
      dmFiniteTypeProperStacks.pointsTopology TStack.X
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
    have hRngIrr : IsIrreducible (Set.range ι) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image ι hι.continuous.continuousOn
    refine ⟨eφ.symm '' Set.range ι,
      hRngIrr.image eφ.symm eφ.symm.continuous.continuousOn, fun Q g hg => ?_⟩
    rintro _ ⟨q, rfl⟩
    have hres := Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj
      (P := (W.W.objects : TStack.X.toSchPseudofunctor.ObjectProperty))
      (self := W.W.isClosedUnderMapObj) hg (Q.fromSpecResidueField q).op.toLoc
    have hspec : IsSpecOfField (Spec (Q.residueField q)) :=
      ⟨Q.residueField q, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hq₀ : (Q.fromSpecResidueField q) (default : Spec (Q.residueField q)) = q :=
      Scheme.fromSpecResidueField_apply q _
    have hPt := hFieldPointEq hspec (Q.fromSpecResidueField q ≫ g)
      (default : Spec (Q.residueField q))
    rw [Scheme.Hom.comp_apply, hq₀] at hPt
    have hin : eφ (g q) ∈ Set.range ι := by
      refine ⟨Quot.mk _ ⟨Spec (Q.residueField q), hspec, ⟨⟨⟨Q.fromSpecResidueField q ≫ g⟩⟩, hres⟩⟩, ?_⟩
      exact (hιmk ⟨Spec (Q.residueField q), hspec, ⟨⟨⟨Q.fromSpecResidueField q ≫ g⟩⟩, hres⟩⟩).trans hPt
    exact ⟨eφ (g q), hin, eφ.symm_apply_apply (g q)⟩
  -- Every maximal integral closed substack of `wholeT` is `VComp' C hC` for a unique component `C`.
  have hMax_iff : ∀ Z : {W : IntegralClosedSubstack TStack //
      W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)},
      (Z.1.W ≤ wholeT ∧ ∀ W' : IntegralClosedSubstack TStack,
        W'.W ≤ wholeT → Z.1.W ≤ W'.W → W'.W ≤ Z.1.W) ↔
      ∃ C, ∃ hC : C ∈ irreducibleComponents T.left, Z = VComp' C hC := by
    intro Z
    constructor
    · rintro ⟨_, hZmax⟩
      obtain ⟨SZ, hSZirr, hSZmem⟩ := hSubstackSupport Z.1
      obtain ⟨C, hC, hSub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible SZ hSZirr
      have hZleVC : Z.1.W ≤ (VComp C hC).W := by
        intro S z hz
        obtain ⟨⟨S'⟩⟩ := S
        rcases z with ⟨⟨g⟩⟩
        rw [hVC_mem_iff C hC S' g]
        exact (hSZmem S' g hz).trans hSub
      have hVCleWhole : (VComp C hC).W ≤ wholeT := fun _ _ _ => by beta_reduce; rw [hWholeVal]; trivial
      have hVCleZ : (VComp C hC).W ≤ Z.1.W := hZmax (VComp C hC) hVCleWhole hZleVC
      have hWeq : Z.1.W = (VComp C hC).W := le_antisymm hZleVC hVCleZ
      refine ⟨C, hC, Subtype.ext ?_⟩
      change Z.1 = VComp C hC
      rcases Z with ⟨⟨s₁, f₁, d₁, W₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩, _, _⟩
      generalize hVdef : VComp C hC = V₀ at hWeq ⊢
      rcases V₀ with ⟨s₂, f₂, d₂, W₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩
      simp only at hWeq
      subst hWeq
      obtain ⟨U₀, p₀, he₀, hs₀⟩ := ex₁
      obtain rfl : dim₁ = dim₂ := (hdim₁ U₀ p₀ he₀ hs₀).symm.trans (hdim₂ U₀ p₀ he₀ hs₀)
      rfl
    · rintro ⟨C, hC, rfl⟩
      refine ⟨fun _ _ _ => by beta_reduce; rw [hWholeVal]; trivial, fun W' _ hle => ?_⟩
      obtain ⟨SW', hSW'irr, hSW'mem⟩ := hSubstackSupport W'
      have hCsub : C ⊆ SW' := by
        intro x hx
        have hxVC : (VComp C hC).W.objects.prop ⟨op (Spec (T.left.residueField x))⟩
            (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op (Spec (T.left.residueField x))⟩
              from ⟨⟨T.left.fromSpecResidueField x⟩⟩) := by
          rw [hVC_mem_iff C hC]
          rintro _ ⟨y, rfl⟩
          rwa [Scheme.fromSpecResidueField_apply]
        have hxW' := hle _ _ hxVC
        have hRange := hSW'mem _ _ hxW'
        have hxMem : x ∈ Set.range (T.left.fromSpecResidueField x) := by
          rw [T.left.range_fromSpecResidueField x]
          exact Set.mem_singleton x
        exact hRange hxMem
      have hEqC : SW' = C := (hC.2 hSW'irr hCsub).antisymm hCsub
      intro S z hz
      obtain ⟨⟨S'⟩⟩ := S
      rcases z with ⟨⟨g⟩⟩
      change (VComp C hC).W.objects.prop ⟨op S'⟩
        (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op S'⟩ from ⟨⟨g⟩⟩)
      rw [hVC_mem_iff C hC S' g, ← hEqC]
      exact hSW'mem S' g hz
  -- Injectivity of `C ↦ VComp' C hC`.
  have hVComp_inj : ∀ C₁ (h₁ : C₁ ∈ irreducibleComponents T.left)
      C₂ (h₂ : C₂ ∈ irreducibleComponents T.left),
      VComp' C₁ h₁ = VComp' C₂ h₂ → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hEq
    have hWeq : (VComp C₁ h₁).W = (VComp C₂ h₂).W := congrArg (fun z => z.1.W) hEq
    ext x
    have hiff : (VComp C₁ h₁).W.objects.prop ⟨op (Spec (T.left.residueField x))⟩
        (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op (Spec (T.left.residueField x))⟩
          from ⟨⟨T.left.fromSpecResidueField x⟩⟩) ↔
        (VComp C₂ h₂).W.objects.prop ⟨op (Spec (T.left.residueField x))⟩
        (show (schemeStack T.left).toSchPseudofunctor.obj ⟨op (Spec (T.left.residueField x))⟩
          from ⟨⟨T.left.fromSpecResidueField x⟩⟩) := by rw [hWeq]
    rw [hVC_mem_iff C₁ h₁, hVC_mem_iff C₂ h₂, T.left.range_fromSpecResidueField x] at hiff
    simpa only [Set.singleton_subset_iff] using hiff
  -- Generic point of each component `C` in `T.left`.
  let uGen (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) : (UComp C hC).toScheme :=
    letI := hUC_irr C hC
    genericPoint (UComp C hC).toScheme
  let ξComp (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) : T.left :=
    (UComp C hC).ι (uGen C hC)
  have hξ_mem_C : ∀ C (hC : C ∈ irreducibleComponents T.left), ξComp C hC ∈ C := fun C hC =>
    (uGen C hC).2
  have hξ_cl : ∀ C (hC : C ∈ irreducibleComponents T.left), closure {ξComp C hC} = C := by
    intro C hC
    have := hUC_irr C hC
    have hclU : closure ({uGen C hC} : Set (UComp C hC).toScheme) = Set.univ :=
      genericPoint_spec _
    have hClosedC : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hsub : closure {ξComp C hC} ⊆ C :=
      closure_minimal (Set.singleton_subset_iff.mpr (hξ_mem_C C hC)) hClosedC
    refine subset_antisymm hsub ?_
    intro y hy
    rw [← hUC_range C hC] at hy
    obtain ⟨u, rfl⟩ := hy
    have hu : u ∈ closure ({uGen C hC} : Set (UComp C hC).toScheme) := by
      rw [hclU]; trivial
    have himg := image_closure_subset_closure_image (UComp C hC).ι.continuous ⟨u, hu, rfl⟩
    simpa only [Set.image_singleton] using himg
  have hξ_gen : ∀ C (hC : C ∈ irreducibleComponents T.left), ξComp C hC ∈ genericPoints T.left := by
    intro C hC
    rw [TauCeti.mem_genericPoints_iff]
    intro y hy
    have hyC : y ∈ C := by
      have hopenC : IsOpen C := Hironaka.Resolution.isOpen_of_mem_irreducibleComponents_of_smooth T.hom hC
      exact hy.mem_open hopenC (hξ_mem_C C hC)
    have hξy : ξComp C hC ⤳ y := by
      rw [specializes_iff_mem_closure, hξ_cl C hC]
      exact hyC
    exact (Specializes.antisymm hξy hy).eq.symm
  have hξ_len : ∀ C (hC : C ∈ irreducibleComponents T.left),
      (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle T.left inferInstance)
        (ξComp C hC) = 1 := by
    intro C hC
    have := hUC_int C hC
    have hIso := asIso ((UComp C hC).ι.stalkMap (uGen C hC))
    have hlenT : Module.length (T.left.presheaf.stalk (ξComp C hC))
        (T.left.presheaf.stalk (ξComp C hC)) = 1 := by
      have hField : IsField (T.left.presheaf.stalk (ξComp C hC)) :=
        hIso.commRingCatIsoToRingEquiv.toMulEquiv.isField
          (Field.toIsField (Scheme.functionField (UComp C hC).toScheme))
      let _ : Field (T.left.presheaf.stalk (ξComp C hC)) := hField.toField
      rw [Module.length_eq_one_iff]
      infer_instance
    simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
    change (if h : ξComp C hC ∈ genericPoints T.left then
      ((Module.length (T.left.presheaf.stalk (ξComp C hC))
        (T.left.presheaf.stalk (ξComp C hC))).toNat : ℤ) else 0) = 1
    rw [dite_eq_left_of_eq_true (eq_true (hξ_gen C hC)), hlenT]
    rfl
  -- Evaluate the fundamental cycle `α` of `wholeT`.
  set α := (closedSubstackFundamentalCycle_existsUnique TStack hT wholeT (d : ℤ)).exists.choose
  have hα : IsClosedSubstackFundamentalCycle TStack hT wholeT (d : ℤ) α :=
    (closedSubstackFundamentalCycle_existsUnique TStack hT wholeT (d : ℤ)).exists.choose_spec
  have hα_val : ∀ C (hC : C ∈ irreducibleComponents T.left), α (VComp' C hC) = 1 := by
    intro C hC
    have hMax : (VComp' C hC).1.W ≤ wholeT ∧ ∀ W' : IntegralClosedSubstack TStack,
        W'.W ≤ wholeT → (VComp' C hC).1.W ≤ W'.W → W'.W ≤ (VComp' C hC).1.W :=
      (hMax_iff (VComp' C hC)).mpr ⟨C, hC, rfl⟩
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (VComp C hC).W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology (VComp C hC).W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points TStack.X) :=
      dmFiniteTypeProperStacks.pointsTopology TStack.X
    obtain ⟨ι, hι, hιmk⟩ := ClosedSubstack.exists_isClosedEmbedding_points (VComp C hC).W
    have hp_comp : (pComp C hC).vcomp ((VComp C hC).W.inclusionOver TStack).left =
        schemeStackMap (UComp C hC).ι :=
      (VComp C hC).W.lift_comp_inclusion _ _
    have hι_comp : ∀ u : (UComp C hC).toScheme,
        ι (StackPoints.ofScheme (pComp C hC) u) = eφ ((UComp C hC).ι u) := by
      intro u
      have h1 : ι (StackPoints.ofScheme (pComp C hC) u) =
          StackPoints.ofScheme ((pComp C hC).vcomp ((VComp C hC).W.inclusionOver TStack).left) u :=
        hιmk ⟨Spec ((UComp C hC).toScheme.residueField u),
          ⟨(UComp C hC).toScheme.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
      rw [h1, hp_comp]
      have hspec : IsSpecOfField (Spec ((UComp C hC).toScheme.residueField u)) :=
        ⟨(UComp C hC).toScheme.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
      have hu₀ : ((UComp C hC).toScheme.fromSpecResidueField u)
          (default : Spec ((UComp C hC).toScheme.residueField u)) = u :=
        Scheme.fromSpecResidueField_apply u _
      have hPt := hFieldPointEq hspec ((UComp C hC).toScheme.fromSpecResidueField u ≫ (UComp C hC).ι)
        (default : Spec ((UComp C hC).toScheme.residueField u))
      rw [Scheme.Hom.comp_apply, hu₀] at hPt
      exact hPt
    have hgen_VC : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (VComp C hC).W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme (VComp C hC).W.toStack (UComp C hC).toScheme
          (pComp C hC) (uGen C hC))
        Set.univ := by
      show closure ({StackPoints.ofScheme (pComp C hC) (uGen C hC)} :
          Set (dmFiniteTypeProperStacks.points (VComp C hC).W.toStack)) = Set.univ
      apply Set.eq_univ_of_forall
      intro x
      have hιx_mem : ι x ∈ eφ '' C := by
        refine Quot.inductionOn x fun a => ?_
        have hEq := hιmk ⟨a.S, a.isSpecOfField, a.x⟩
        change ι (Quot.mk _ a) ∈ eφ '' C
        rw [hEq]
        exact (hVComp_spec C hC ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      have hcl_stack : closure ({eφ (ξComp C hC)} : Set (StackPoints TStack.X)) = eφ '' C := by
        have h := eφ.image_closure ({ξComp C hC} : Set T.left)
        rw [hξ_cl C hC] at h
        simpa only [Set.image_singleton] using h.symm
      have himg : ι '' ({StackPoints.ofScheme (pComp C hC) (uGen C hC)} :
          Set (dmFiniteTypeProperStacks.points (VComp C hC).W.toStack)) =
            ({eφ (ξComp C hC)} : Set (dmFiniteTypeProperStacks.points TStack.X)) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [Set.mem_singleton_iff.mp hw]
          exact Set.mem_singleton_iff.mpr (hι_comp (uGen C hC))
        · intro hz
          rw [Set.mem_singleton_iff.mp hz]
          exact ⟨StackPoints.ofScheme (pComp C hC) (uGen C hC), rfl, hι_comp (uGen C hC)⟩
      have hmem : ι x ∈ ι '' closure ({StackPoints.ofScheme (pComp C hC) (uGen C hC)} :
          Set (dmFiniteTypeProperStacks.points (VComp C hC).W.toStack)) := by
        rw [← hι.closure_image_eq, himg]
        change ι x ∈ closure ({eφ (ξComp C hC)} : Set (StackPoints TStack.X))
        rw [hcl_stack]
        exact hιx_mem
      obtain ⟨y, hy, hyx⟩ := hmem
      rwa [← hι.injective hyx]
    have hpt_eq : dmFiniteTypeProperStacks.pointOfScheme TStack.X (UComp C hC).toScheme
          ((pComp C hC).vcomp ((VComp C hC).W.inclusionOver TStack).left)
          (uGen C hC) =
        dmFiniteTypeProperStacks.pointOfScheme TStack.X T.left
          (p_whole.vcomp (wholeT.inclusionOver TStack).left) (ξComp C hC) := by
      have h1 : dmFiniteTypeProperStacks.pointOfScheme TStack.X (UComp C hC).toScheme
            ((pComp C hC).vcomp ((VComp C hC).W.inclusionOver TStack).left)
            (uGen C hC) = (eφ (ξComp C hC) : dmFiniteTypeProperStacks.points TStack.X) := by
        have h1a : ι (StackPoints.ofScheme (pComp C hC) (uGen C hC)) =
            StackPoints.ofScheme ((pComp C hC).vcomp ((VComp C hC).W.inclusionOver TStack).left)
              (uGen C hC) :=
          hιmk ⟨Spec ((UComp C hC).toScheme.residueField (uGen C hC)),
            ⟨(UComp C hC).toScheme.residueField (uGen C hC), Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
        exact h1a.symm.trans (hι_comp (uGen C hC))
      have h2 : p_whole.vcomp (wholeT.inclusionOver TStack).left =
          Pseudofunctor.StrongTrans.id TStack.X.toSchPseudofunctor :=
        wholeT.lift_comp_inclusion _ hWholeMem
      rw [h1]
      change (eφ (ξComp C hC) : StackPoints TStack.X) =
        StackPoints.ofScheme (p_whole.vcomp (wholeT.inclusionOver TStack).left) (ξComp C hC)
      rw [h2]
      rfl
    have hEval := ((hα (VComp' C hC)).1 hMax).2 T.left inferInstance p_whole (ξComp C hC)
      hpw_et hpw_surj ⟨hξ_gen C hC, (UComp C hC).toScheme, pComp C hC,
        uGen C hC, hgen_VC, hpt_eq⟩
    rw [hEval, hξ_len C hC]
    norm_num
  have hα_eq : α = ∑ C ∈ hFinComp.toFinset.attach,
      Finsupp.single (VComp' C.1 (hFinComp.mem_toFinset.mp C.2)) (1 : ℚ) := by
    ext Z
    rw [show (∑ C ∈ hFinComp.toFinset.attach,
        Finsupp.single (VComp' C.1 (hFinComp.mem_toFinset.mp C.2)) (1 : ℚ)) Z =
      ∑ C ∈ hFinComp.toFinset.attach,
        Finsupp.single (VComp' C.1 (hFinComp.mem_toFinset.mp C.2)) (1 : ℚ) Z from
      map_sum (Finsupp.applyAddHom Z) _ _]
    by_cases hZ : ∃ C, ∃ hC : C ∈ irreducibleComponents T.left, Z = VComp' C hC
    · obtain ⟨C, hC, rfl⟩ := hZ
      rw [hα_val C hC]
      let C' : {x // x ∈ hFinComp.toFinset} := ⟨C, hFinComp.mem_toFinset.mpr hC⟩
      rw [Finset.sum_eq_single C']
      · rw [Finsupp.single_eq_same]
      · intro D _ hDne
        rw [Finsupp.single_apply, ite_eq_right]
        intro hEq
        exact hDne (Subtype.ext (hVComp_inj D.1 (hFinComp.mem_toFinset.mp D.2) C hC hEq))
      · intro hNotMem
        exact absurd (Finset.mem_attach _ C') hNotMem
    · rw [(hα Z).2 (fun hM => hZ ((hMax_iff Z).1 hM))]
      symm
      apply Finset.sum_eq_zero
      intro D _
      rw [Finsupp.single_apply, ite_eq_right]
      intro hEq
      exact hZ ⟨D.1, hFinComp.mem_toFinset.mp D.2, hEq.symm⟩
  -- For each component `C`, `ξComp C hC ∈ pointsOfDimension T.left d`, and the basis cycle
  -- `Finsupp.single (VComp' C hC) 1` maps to `1 ⊗ cycleClass (single (ξComp C hC) 1)`.
  have hξ_dim : ∀ C (hC : C ∈ irreducibleComponents T.left),
      ξComp C hC ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T.left (d : ℤ) := by
    intro C hC
    have := hUC_int C hC
    have := hUC_irr C hC
    have hMaxGen : IsMax (uGen C hC) := fun y hy =>
      le_of_eq (Specializes.antisymm (genericPoint_specializes y) hy).eq.symm
    have h0 : Order.coheight (uGen C hC) = 0 := Order.coheight_eq_zero.mpr hMaxGen
    let : (UComp C hC).toScheme.Over (Spec (CommRingCat.of ℂ)) := ⟨(UComp C hC).ι ≫ T.hom⟩
    have : LocallyOfFiniteType ((UComp C hC).toScheme ↘ Spec (CommRingCat.of ℂ)) :=
      (inferInstance : LocallyOfFiniteType ((UComp C hC).ι ≫ T.hom))
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ (uGen C hC)
    rw [h0, hUC_dim C hC] at hsum
    have hhtU : Order.height (uGen C hC) = d := by
      have hsum' : ((Order.height (uGen C hC) : ℕ∞) : WithBot ℕ∞) =
          ((d : ℕ∞) : WithBot ℕ∞) := by simpa using hsum
      exact WithBot.coe_injective hsum'
    have hClosedUC : IsClosedImmersion (UComp C hC).ι :=
      IsClosedImmersion.of_isPreimmersion (UComp C hC).ι (by
        rw [hUC_range C hC]
        exact isClosed_of_mem_irreducibleComponents C hC)
    have hhtT : Order.height (ξComp C hC) = d := by
      dsimp only [ξComp]
      rw [Scheme.Hom.height_apply_eq_height, hhtU]
    exact TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨d, hhtT, rfl⟩
  let βComp (C : Set T.left) (hC : C ∈ irreducibleComponents T.left) :
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T.left (d : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (ξComp C hC) 1, by
      rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff]
      intro x hx
      by_cases hxeq : x = ξComp C hC
      · rw [hxeq]
        exact hξ_dim C hC
      · exfalso
        have h0 : Function.locallyFinsuppWithin.single (ξComp C hC) (1 : ℤ) x = 0 := by
          rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right hxeq]
        exact hx h0⟩
  have hSingleImage : ∀ C (hC : C ∈ irreducibleComponents T.left),
      LinearMap.lTensor ℚ eT.toAddMonoidHom.toIntLinearMap
          ((rationalChowQuotientComparison TStack hT (d : ℤ)).exists.choose
            (Submodule.Quotient.mk (Finsupp.single (VComp' C hC) (1 : ℚ)))) =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass (βComp C hC) := by
    intro C hC
    obtain ⟨ξ, α_stack, hξ, hα_stack, hQuot⟩ :=
      (rationalChowQuotientComparison TStack hT (d : ℤ)).exists.choose_spec.2
        (VComp' C hC) (UComp C hC).toScheme (pComp C hC) (hpComp_et C hC) (hpComp_surj C hC)
    rw [hQuot]
    have hp_comp : (pComp C hC).vcomp ((VComp C hC).W.inclusionOver TStack).left =
        schemeStackMap (UComp C hC).ι :=
      (VComp C hC).W.lift_comp_inclusion _ _
    have hξ_cl_stack : closure ({ξ} : Set (StackPoints TStack.X)) = eφ '' C := by
      rw [hξ, hp_comp]
      have hRange : Set.range (StackPoints.ofScheme (schemeStackMap (UComp C hC).ι)) = eφ '' C := by
        ext p
        constructor
        · rintro ⟨u, rfl⟩
          have hspec : IsSpecOfField (Spec ((UComp C hC).toScheme.residueField u)) :=
            ⟨(UComp C hC).toScheme.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
          have hu₀ : ((UComp C hC).toScheme.fromSpecResidueField u)
              (default : Spec ((UComp C hC).toScheme.residueField u)) = u :=
            Scheme.fromSpecResidueField_apply u _
          have hPt := hFieldPointEq hspec
            ((UComp C hC).toScheme.fromSpecResidueField u ≫ (UComp C hC).ι)
            (default : Spec ((UComp C hC).toScheme.residueField u))
          rw [Scheme.Hom.comp_apply, hu₀] at hPt
          exact ⟨(UComp C hC).ι u, u.2, hPt.symm⟩
        · rintro ⟨x, hxC, rfl⟩
          let u : (UComp C hC).toScheme := ⟨x, hxC⟩
          refine ⟨u, ?_⟩
          have hspec : IsSpecOfField (Spec ((UComp C hC).toScheme.residueField u)) :=
            ⟨(UComp C hC).toScheme.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
          have hu₀ : ((UComp C hC).toScheme.fromSpecResidueField u)
              (default : Spec ((UComp C hC).toScheme.residueField u)) = u :=
            Scheme.fromSpecResidueField_apply u _
          have hPt := hFieldPointEq hspec
            ((UComp C hC).toScheme.fromSpecResidueField u ≫ (UComp C hC).ι)
            (default : Spec ((UComp C hC).toScheme.residueField u))
          rw [Scheme.Hom.comp_apply, hu₀] at hPt
          exact hPt
      exact hRange
    have hξ_eq : ξ = φ (ξComp C hC) := by
      let y₀ := eφ.symm ξ
      have hy₀_cl : closure ({y₀} : Set T.left) = C := by
        have h := eφ.symm.image_closure ({ξ} : Set (StackPoints TStack.X))
        rw [hξ_cl_stack, Set.image_singleton] at h
        have hImg : eφ.symm '' (eφ '' C) = C := by
          ext z; simp
        rw [hImg] at h
        exact h.symm
      have hy₀_eq : y₀ = ξComp C hC :=
        IsGenericPoint.eq hy₀_cl (hξ_cl C hC)
      calc ξ = eφ y₀ := (eφ.apply_symm_apply ξ).symm
        _ = eφ (ξComp C hC) := congrArg eφ hy₀_eq
        _ = φ (ξComp C hC) := rfl
    have hβ_spec : ∀ y : T.left, (βComp C hC : AlgebraicCycle T.left ℤ) y =
        (α_stack : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack T.left))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) y) := by
      intro y
      rw [hα_stack, hξ_eq]
      show Function.locallyFinsuppWithin.single (ξComp C hC) 1 y =
        Function.locallyFinsuppWithin.single (φ (ξComp C hC)) 1 (φ y)
      simp only [Function.locallyFinsuppWithin.single_apply]
      have hiff : φ y = φ (ξComp C hC) ↔ y = ξComp C hC := eφ.injective.eq_iff
      simp [hiff]
    have heT_val : eT _ =
        TauCeti.AlgebraicGeometry.Chow.cycleClass (βComp C hC) :=
      (exists_addEquiv_chowGroup_schemeStack ℂ T.left (d : ℤ)).choose_spec α_stack (βComp C hC) hβ_spec
    rw [LinearMap.lTensor_tmul]
    exact congrArg ((1 : ℚ) ⊗ₜ[ℤ] ·) heT_val
  -- Sum over all irreducible components and match with `closedSubschemeCycle (𝟙 T.left) d`.
  have hSumCycles :
      (∑ C ∈ hFinComp.toFinset.attach, βComp C.1 (hFinComp.mem_toFinset.mp C.2)) =
        HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ) := by
    apply Subtype.ext
    ext x
    let evalX : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T.left (d : ℤ) →+ ℤ :=
      { toFun := fun γ => (γ : AlgebraicCycle T.left ℤ) x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change evalX (∑ C ∈ hFinComp.toFinset.attach, βComp C.1 (hFinComp.mem_toFinset.mp C.2)) = _
    rw [map_sum]
    have hRHS : (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ) : AlgebraicCycle T.left ℤ) x =
        if x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T.left (d : ℤ) then
          (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle T.left inferInstance) x
        else 0 := by
      change (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ) : AlgebraicCycle T.left ℤ)
          ((𝟙 T.left) x) = _
      rw [HodgeAtoms.Chow.closedSubschemeCycle, TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
      rfl
    rw [hRHS]
    by_cases hxgen : x ∈ genericPoints T.left
    · let C := closure ({x} : Set T.left)
      have hC : C ∈ irreducibleComponents T.left := by
        rw [TauCeti.mem_genericPoints_iff] at hxgen
        refine ⟨isIrreducible_singleton.closure, fun S hS hCS => ?_⟩
        let y := hS.genericPoint
        have hy : IsGenericPoint y (closure S) := hS.isGenericPoint_genericPoint_closure
        have hxy : y ⤳ x := by
          rw [specializes_iff_mem_closure]
          have hxS : x ∈ S := hCS (subset_closure rfl)
          rw [hy.def]
          exact subset_closure hxS
        have hEq : y = x := hxgen y hxy
        calc S ⊆ closure S := subset_closure
          _ = closure {y} := hy.def.symm
          _ = C := by rw [hEq]
      have hxEq : x = ξComp C hC :=
        IsGenericPoint.eq rfl (hξ_cl C hC)
      rw [hxEq, ite_eq_left (hξ_dim C hC), hξ_len C hC]
      let C' : {S // S ∈ hFinComp.toFinset} := ⟨C, hFinComp.mem_toFinset.mpr hC⟩
      rw [Finset.sum_eq_single C']
      · change Function.locallyFinsuppWithin.single (ξComp C hC) (1 : ℤ) x = 1
        rw [hxEq, Function.locallyFinsuppWithin.single_apply, ite_eq_left rfl]
      · intro D _ hDne
        change Function.locallyFinsuppWithin.single (ξComp D.1 (hFinComp.mem_toFinset.mp D.2)) (1 : ℤ) x = 0
        rw [hxEq, Function.locallyFinsuppWithin.single_apply, ite_eq_right]
        intro hEq
        have hCeq : C = D.1 := by
          rw [← hξ_cl C hC, hEq, hξ_cl D.1 (hFinComp.mem_toFinset.mp D.2)]
        exact hDne (Subtype.ext hCeq.symm)
      · intro hNotMem
        exact absurd (Finset.mem_attach _ C') hNotMem
    · have hLen0 : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle T.left inferInstance) x = 0 := by
        simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
        change (if h : x ∈ genericPoints T.left then _ else 0) = 0
        exact dite_eq_right hxgen
      rw [hLen0, ite_self]
      apply Finset.sum_eq_zero
      intro D _
      change Function.locallyFinsuppWithin.single (ξComp D.1 (hFinComp.mem_toFinset.mp D.2)) (1 : ℤ) x = 0
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right]
      intro hEq
      exact hxgen (hEq ▸ hξ_gen D.1 (hFinComp.mem_toFinset.mp D.2))
  -- Combine everything!
  have hClosedClass :
      ordinaryFundamentalClass TStack (d : ℤ) hT.1 hT.2.1 hT.2.2 _hSmoothT =
        (rationalChowQuotientComparison TStack hT (d : ℤ)).exists.choose
          ((rationalEquivalenceSubspace ℂ TStack hT (d : ℤ)).mkQ α) := rfl
  rw [hClosedClass, hα_eq, map_sum, map_sum, map_sum]
  calc ∑ C ∈ hFinComp.toFinset.attach,
        LinearMap.lTensor ℚ eT.toAddMonoidHom.toIntLinearMap
          ((rationalChowQuotientComparison TStack hT (d : ℤ)).exists.choose
            ((rationalEquivalenceSubspace ℂ TStack hT (d : ℤ)).mkQ
              (Finsupp.single (VComp' C.1 (hFinComp.mem_toFinset.mp C.2)) (1 : ℚ))))
      = ∑ C ∈ hFinComp.toFinset.attach,
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (βComp C.1 (hFinComp.mem_toFinset.mp C.2)) := by
        refine Finset.sum_congr rfl fun C _ => hSingleImage C.1 (hFinComp.mem_toFinset.mp C.2)
    _ = (1 : ℚ) ⊗ₜ[ℤ] (∑ C ∈ hFinComp.toFinset.attach,
          TauCeti.AlgebraicGeometry.Chow.cycleClass
            (βComp C.1 (hFinComp.mem_toFinset.mp C.2))) := by
        rw [TensorProduct.tmul_sum]
    _ = (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (∑ C ∈ hFinComp.toFinset.attach, βComp C.1 (hFinComp.mem_toFinset.mp C.2)) := by
        rw [map_sum]
    _ = (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) := by
        rw [hSumCycles]

end HodgeAtoms
