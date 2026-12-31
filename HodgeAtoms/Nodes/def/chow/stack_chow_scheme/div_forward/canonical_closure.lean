module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-! # A canonical generic-point presentation of the reduced closure

The reduced closure of a stack point of height `n + 1` in the stack of a locally finite type
scheme is represented by an integral closed subscheme whose generic point induces the given
stack point. The generic-point evaluation map identifies its function field with the stack
function field.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- A point of height `n + 1` in the stack of a scheme has a reduced-closure presentation whose
function-field identification is induced by evaluation at its generic-point representative. -/
@[blueprint "div_forward_canonical_closure"]
theorem div_forward_canonical_closure (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [IsLocallyNoetherian U] (n : ℤ) (ξ : StackPoints (schemeStack U))
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints (schemeStack U))) ξ = m ∧
      (m : ℤ) = n + 1) :
    ∃ (W : Scheme.{u}) (i : W ⟶ U) (hInt : IsIntegral W)
      (hNoeth : IsLocallyNoetherian W) (hCI : AlgebraicGeometry.IsClosedImmersion i),
      genericPoint W ∈ Chow.pointsOfDimension W (n + 1) ∧
        letI := hInt
        letI := hNoeth
        ∃ hξi : StackPoints.ofScheme (schemeStackMap i) (genericPoint W) = ξ,
          ∃ hclosure : closure {ξ} = Set.range
              (StackPoints.ofScheme (schemeStackMap i)),
          ∃ hξW : ∀ t : Spec W.functionField,
            StackPoints.ofObj
              (((schemeStackMap i).app (.mk (op (Spec W.functionField)))).toFunctor.obj
                (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
                  ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)) t = ξ,
            ∃ e : W.functionField ≃+* (functionField (schemeStack U) ξ),
              e.symm.toRingHom =
                genericPointEvaluation (schemeStack U) ξ W (schemeStackMap i) hξW := by
  classical
  let φ : U → StackPoints (schemeStack U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  have hhomeo : IsHomeomorph φ := isHomeomorph_stackPointsOfScheme_id U
  let eHomeo : U ≃ₜ StackPoints (schemeStack U) := hhomeo.homeomorph
  obtain ⟨x, hx⟩ := hhomeo.surjective ξ
  let Z : TopologicalSpace.Closeds U := ⟨closure ({x} : Set U), isClosed_closure⟩
  let I : U.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  let W : Scheme.{u} := I.subscheme
  let i : W ⟶ U := I.subschemeι
  have hCI : AlgebraicGeometry.IsClosedImmersion i := inferInstance
  have hNoeth : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian i
  have hRedW : IsReduced W := by
    rw [IsReduced.iff_of_openCover I.subscheme I.subschemeCover.openCover]
    intro V
    change IsReduced (Spec (CommRingCat.of (Γ(U, V.1) ⧸ I.ideal V)))
    rw [affine_isReduced_iff, ← Ideal.isRadical_iff_quotient_reduced]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  have hIrrW : IrreducibleSpace W := Subtype.irreducibleSpace isIrreducible_singleton.closure
  have hInt : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have hrange_i : Set.range i = closure ({x} : Set U) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hi_gen : i (genericPoint W) = x := by
    have h1 : IsGenericPoint (i (genericPoint W)) (closure (i '' (Set.univ : Set W))) :=
      (genericPoint_spec W).image i.continuous
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq, hrange_i] at h1
    exact h1.eq isGenericPoint_closure
  -- Height of `genericPoint W` equals `n + 1`.
  have hWdim : genericPoint W ∈ Chow.pointsOfDimension W (n + 1) := by
    obtain ⟨m, hm, hmn⟩ := hξ
    refine Chow.mem_pointsOfDimension.mpr ⟨m, ?_, hmn⟩
    let _ : Preorder (StackPoints (schemeStack U)) :=
      specializationPreorder (StackPoints (schemeStack U))
    let eOrd : U ≃o StackPoints (schemeStack U) :=
      { toEquiv := eHomeo.toEquiv
        map_rel_iff' := by
          intro a b
          change eHomeo b ⤳ eHomeo a ↔ b ⤳ a
          rw [specializes_iff_mem_closure, specializes_iff_mem_closure]
          have hcl : closure ({eHomeo b} : Set (StackPoints (schemeStack U))) =
              eHomeo '' closure ({b} : Set U) := by
            rw [← Set.image_singleton, ← eHomeo.image_closure]
          rw [hcl, eHomeo.injective.mem_set_image] }
    have h1 : @height _ (specializationPreorder (StackPoints (schemeStack U))) (φ x) =
        height x :=
      Order.height_orderIso eOrd x
    rw [← i.height_apply_eq_height (genericPoint W), hi_gen, ← h1, hx, hm]
  -- Helper: `StackPoints.ofObj ⟨⟨f⟩⟩ t = φ (f t)` in `schemeStack U`.
  have hofObj : ∀ {T : Scheme.{u}} (y : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))) (t : T),
      StackPoints.ofObj (X := schemeStack U) y t =
        φ ((show T ⟶ U from pt (yoneda.obj U) y) t) := by
    intro T y t
    let f : T ⟶ U := pt (yoneda.obj U) y
    apply Quot.sound
    let L : Scheme.{u} := Spec (T.residueField t)
    have hL : IsSpecOfField L := ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let j : L ⟶ Spec (U.residueField (f t)) := Spec.map (f.residueFieldMap t)
    refine ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
    have hcomm : j ≫ U.fromSpecResidueField (f t) = T.fromSpecResidueField t ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f t
    have heq : pt (yoneda.obj U)
        (((schemeStack U).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj y)) =
        pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map
              (U.fromSpecResidueField (f t)).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor).app
                (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩))) := by
      change 𝟙 L ≫ T.fromSpecResidueField t ≫ f = j ≫ U.fromSpecResidueField (f t) ≫ 𝟙 U
      simpa [Category.assoc] using hcomm.symm
    have hsub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj (.mk (op L))}
        (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
    exact ⟨homOfEq (yoneda.obj U) heq, homOfEq (yoneda.obj U) heq.symm, hsub _ _, hsub _ _⟩
  have hofScheme_i : ∀ w : W, StackPoints.ofScheme (schemeStackMap i) w = φ (i w) := fun w =>
    (hofObj _ w).trans (congrArg φ (congrArg (fun f : W ⟶ U => f w) (Category.id_comp i)))
  have hξi : StackPoints.ofScheme (schemeStackMap i) (genericPoint W) = ξ := by
    rw [hofScheme_i, hi_gen, hx]
  have hclosure : closure ({ξ} : Set _) = Set.range (StackPoints.ofScheme (schemeStackMap i)) := by
    have hcomp : StackPoints.ofScheme (schemeStackMap i) = φ ∘ i := funext hofScheme_i
    rw [hcomp, Set.range_comp, hrange_i, ← hx]
    have hcl : closure ({eHomeo x} : Set (StackPoints (schemeStack U))) =
        eHomeo '' closure ({x} : Set U) := by
      rw [← Set.image_singleton, ← eHomeo.image_closure]
    exact hcl
  have hξW : ∀ t : Spec W.functionField,
      StackPoints.ofObj
        (((schemeStackMap i).app (.mk (op (Spec W.functionField)))).toFunctor.obj
          (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
            ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)) t = ξ := by
    intro t
    rw [hofObj, ← hx]
    congr 1
    change (W.fromSpecStalk (genericPoint W) ≫ i) t = x
    rw [Scheme.Hom.comp_apply]
    have ht : t = IsLocalRing.closedPoint (W.presheaf.stalk (genericPoint W)) := by
      have : t.asIdeal.IsPrime := t.isPrime
      have : (IsLocalRing.closedPoint W.functionField).asIdeal.IsPrime := PrimeSpectrum.isPrime _
      apply PrimeSpectrum.ext
      exact (Ideal.eq_bot_of_prime t.asIdeal).trans
        (Ideal.eq_bot_of_prime (IsLocalRing.closedPoint W.functionField).asIdeal).symm
    rw [ht, W.fromSpecStalk_closedPoint, hi_gen]
  -- Unique factorization of any `f : T ⟶ U` from a reduced scheme `T` sending all points to `x`.
  have hfactor : ∀ {T : Scheme.{u}} [IsReduced T] (f : T ⟶ U),
      (∀ t : T, f t = x) →
      ∃! g : T ⟶ Spec W.functionField, g ≫ (W.fromSpecStalk (genericPoint W) ≫ i) = f := by
    intro T _ f hf
    have hrange_f : Set.range f ⊆ (Z : Set U) := by
      rintro _ ⟨t, rfl⟩
      rw [hf t]
      exact subset_closure (Set.mem_singleton x)
    let fW : T ⟶ W := IsClosedImmersion.lift i f
      (by simpa [i, I] using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f hrange_f)
    have hfW : fW ≫ i = f := IsClosedImmersion.lift_fac _ _ _
    have hfW_pt : ∀ t : T, fW t = genericPoint W := by
      intro t
      apply i.isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hfW, hf t, hi_gen]
    let V : W.Opens := (W.affineCover.f (W.affineCover.idx (genericPoint W))).opensRange
    have hV : IsAffineOpen V := isAffineOpen_opensRange (W.affineCover.f _)
    have hgenV : genericPoint W ∈ V := W.affineCover.covers (genericPoint W)
    have : Nonempty V := ⟨⟨genericPoint W, hgenV⟩⟩
    have : IsFractionRing Γ(W, V) W.functionField :=
      functionField_isFractionRing_of_isAffineOpen W V hV
    have hfs : W.fromSpecStalk (genericPoint W) =
        Spec.map (W.presheaf.germ V (genericPoint W) hgenV) ≫ hV.fromSpec :=
      (hV.fromSpecStalk_eq_fromSpecStalk hgenV).symm
    have hrange_fW : Set.range fW ⊆ (V : Set W) := by
      rintro _ ⟨t, rfl⟩
      rw [hfW_pt t]
      exact hgenV
    let fV : T ⟶ Spec Γ(W, V) := IsOpenImmersion.lift hV.fromSpec fW (by
      rw [hV.range_fromSpec]
      exact hrange_fW)
    have hfV : fV ≫ hV.fromSpec = fW := IsOpenImmersion.lift_fac _ _ _
    let φV : Γ(W, V) ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso Γ(W, V)).inv ≫ fV.appTop
    have hφ_unit : ∀ r : nonZeroDivisors Γ(W, V), IsUnit (φV.hom r.1) := by
      intro r
      have htop : T.basicOpen (φV.hom r.1) = ⊤ := by
        apply top_le_iff.mp
        intro t _
        rw [Scheme.mem_basicOpen T (φV.hom r.1) t trivial]
        have hfVt : fV t = genericPoint (Spec Γ(W, V)) := by
          apply hV.fromSpec.isOpenEmbedding.injective
          have h1 : hV.fromSpec (fV t) = genericPoint W := by
            rw [← Scheme.Hom.comp_apply, hfV, hfW_pt t]
          have h2 : hV.fromSpec (genericPoint (Spec Γ(W, V))) = genericPoint W :=
            genericPoint_eq_of_isOpenImmersion hV.fromSpec
          exact h1.trans h2.symm
        have hr_notMem : r.1 ∉ (fV t).asIdeal := by
          rw [hfVt, genericPoint_eq_bot_of_affine]
          intro hmem
          exact nonZeroDivisors.ne_zero r.2 (Ideal.mem_bot.mp hmem)
        have hgerm_eq : T.presheaf.germ ⊤ t trivial (φV.hom r.1) =
            (fV.stalkMap t).hom
              ((Spec Γ(W, V)).presheaf.germ ⊤ (fV t) trivial
                ((Scheme.ΓSpecIso Γ(W, V)).inv.hom r.1)) := by
          have h := congrArg (fun m => m ((Scheme.ΓSpecIso Γ(W, V)).inv r.1))
            (Scheme.Hom.germ_stalkMap fV ⊤ t trivial)
          exact h.symm
        rw [hgerm_eq]
        apply RingHom.isUnit_map
        have hmem_open : fV t ∈ (Spec Γ(W, V)).basicOpen ((Scheme.ΓSpecIso Γ(W, V)).inv.hom r.1) := by
          rw [basicOpen_eq_of_affine]
          exact hr_notMem
        exact (Scheme.mem_basicOpen (Spec Γ(W, V)) ((Scheme.ΓSpecIso Γ(W, V)).inv.hom r.1)
          (fV t) trivial).mp hmem_open
      have hu : IsUnit (T.presheaf.map (homOfLE (T.basicOpen_le (φV.hom r.1))).op (φV.hom r.1)) :=
        T.toRingedSpace.isUnit_res_basicOpen (φV.hom r.1)
      have hmap : T.presheaf.map (homOfLE (T.basicOpen_le (φV.hom r.1))).op =
          T.presheaf.map (eqToHom htop).op := by
        congr 1
      rw [hmap] at hu
      let eR := (asIso (T.presheaf.map (eqToHom htop).op)).commRingCatIsoToRingEquiv
      exact (MulEquiv.isUnit_map eR.toMulEquiv).mp hu
    let ψ : W.functionField →+* Γ(T, ⊤) :=
      IsLocalization.lift (M := nonZeroDivisors Γ(W, V)) (S := W.functionField) (g := φV.hom) hφ_unit
    have hψ_comp : W.presheaf.germ V (genericPoint W) hgenV ≫ CommRingCat.ofHom ψ = φV := by
      ext z
      exact IsLocalization.lift_eq (M := nonZeroDivisors Γ(W, V)) (S := W.functionField)
        (g := φV.hom) hφ_unit z
    let g : T ⟶ Spec W.functionField :=
      (ΓSpec.adjunction.homEquiv T (op W.functionField)) (CommRingCat.ofHom ψ).op
    have hg_app : (Scheme.ΓSpecIso W.functionField).inv ≫ g.appTop = CommRingCat.ofHom ψ :=
      ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom ψ)
    have hsymm : ∀ {R : CommRingCat.{u}} (h : T ⟶ Spec R),
        ((ΓSpec.adjunction.homEquiv T (op R)).symm h).unop =
          (Scheme.ΓSpecIso R).inv ≫ h.appTop := by
      intro R h
      have h' := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := T) (B := R)
        ((ΓSpec.adjunction.homEquiv T (op R)).symm h).unop
      have heq : (ΓSpec.adjunction.homEquiv T (op R))
          ((ΓSpec.adjunction.homEquiv T (op R)).symm h).unop.op = h :=
        Equiv.apply_symm_apply _ h
      exact h'.symm.trans (congrArg (fun m => (Scheme.ΓSpecIso R).inv ≫ m.appTop) heq)
    have hSpec_inj : ∀ {R : CommRingCat.{u}} {a b : T ⟶ Spec R},
        (Scheme.ΓSpecIso R).inv ≫ a.appTop = (Scheme.ΓSpecIso R).inv ≫ b.appTop → a = b := by
      intro R a b hab
      apply (ΓSpec.adjunction.homEquiv T (op R)).symm.injective
      apply Quiver.Hom.unop_inj
      rw [hsymm a, hsymm b, hab]
    have hnat_germ : (Scheme.ΓSpecIso Γ(W, V)).inv ≫
        (Spec.map (W.presheaf.germ V (genericPoint W) hgenV)).appTop =
        W.presheaf.germ V (genericPoint W) hgenV ≫ (Scheme.ΓSpecIso W.functionField).inv :=
      (Scheme.ΓSpecIso_inv_naturality (W.presheaf.germ V (genericPoint W) hgenV)).symm
    have hg_spec : g ≫ Spec.map (W.presheaf.germ V (genericPoint W) hgenV) = fV := by
      apply hSpec_inj
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, hnat_germ, Category.assoc, hg_app]
      exact hψ_comp
    refine ⟨g, ?_, ?_⟩
    · show g ≫ W.fromSpecStalk (genericPoint W) ≫ i = f
      rw [← Category.assoc, hfs, ← Category.assoc, hg_spec, hfV, hfW]
    · intro g' hg'
      have hg'_W : g' ≫ W.fromSpecStalk (genericPoint W) = fW := by
        apply (cancel_mono i).mp
        rw [Category.assoc, hg', hfW]
      have hg'_spec : g' ≫ Spec.map (W.presheaf.germ V (genericPoint W) hgenV) = fV := by
        apply (cancel_mono hV.fromSpec).mp
        rw [Category.assoc, ← hfs, hg'_W, hfV]
      apply hSpec_inj
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(W, V))
      ext z
      have h1 : W.presheaf.germ V (genericPoint W) hgenV ≫
          (Scheme.ΓSpecIso W.functionField).inv ≫ g'.appTop =
          W.presheaf.germ V (genericPoint W) hgenV ≫
          (Scheme.ΓSpecIso W.functionField).inv ≫ g.appTop := by
        rw [← Category.assoc, ← hnat_germ, Category.assoc, ← Scheme.Hom.comp_appTop, hg'_spec,
          ← hg_spec, Scheme.Hom.comp_appTop, ← Category.assoc, hnat_germ, Category.assoc]
      exact congrArg (fun m => m z) h1
  -- Show `genericPointEvaluation` is bijective.
  let ev : functionField (schemeStack U) ξ →+* W.functionField :=
    genericPointEvaluation (schemeStack U) ξ W (schemeStackMap i) hξW
  have hbij : Function.Bijective ev := by
    let a₀ : {a : (T : Scheme.{u}) × (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
      ⟨⟨Spec W.functionField,
        ((schemeStackMap i).app (.mk (op (Spec W.functionField)))).toFunctor.obj
          ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩⟩,
        inferInstance, hξW⟩
    have ha₀_pt : pt (yoneda.obj U) a₀.1.2 = W.fromSpecStalk (genericPoint W) ≫ i := rfl
    have hfactor_a : ∀ a : {a : (T : Scheme.{u}) × (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ},
        ∃! g : a.1.1 ⟶ Spec W.functionField,
          g ≫ (W.fromSpecStalk (genericPoint W) ≫ i) = pt (yoneda.obj U) a.1.2 := by
      intro a
      have : IsReduced a.1.1 := a.2.1
      refine hfactor (pt (yoneda.obj U) a.1.2) fun t => ?_
      have h1 := (hofObj a.1.2 t).symm.trans (a.2.2 t)
      exact hhomeo.injective (h1.trans hx.symm)
    have hiso_of_eq : ∀ {T : Scheme.{u}}
        {y₁ y₂ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))},
        pt (yoneda.obj U) y₁ = pt (yoneda.obj U) y₂ → Nonempty (y₁ ≅ y₂) := by
      intro T y₁ y₂ h
      have hsub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj (.mk (op T))}
          (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
      exact ⟨⟨homOfEq (yoneda.obj U) h, homOfEq (yoneda.obj U) h.symm, hsub _ _, hsub _ _⟩⟩
    constructor
    · intro s₁ s₂ heq
      have ha₀_eq : s₁.1 a₀ = s₂.1 a₀ := by
        have h1 := genericPointEvaluation_apply ξ W (schemeStackMap i) hξW s₁
        have h2 := genericPointEvaluation_apply ξ W (schemeStackMap i) hξW s₂
        have h3 : (Scheme.ΓSpecIso W.functionField).hom (s₁.1 a₀) =
            (Scheme.ΓSpecIso W.functionField).hom (s₂.1 a₀) := by
          rw [← h1, ← h2]
          exact heq
        exact (Scheme.ΓSpecIso W.functionField).commRingCatIsoToRingEquiv.injective h3
      apply Subtype.ext
      funext a
      obtain ⟨g, hg, -⟩ := hfactor_a a
      have hiso : Nonempty (a.1.2 ≅
          ((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a₀.1.2) := by
        apply hiso_of_eq
        exact hg.symm.trans (congrArg (g ≫ ·) ha₀_pt.symm)
      rw [s₁.2 a₀ a g hiso, s₂.2 a₀ a g hiso, ha₀_eq]
    · intro c
      let cTop : Γ(Spec W.functionField, ⊤) := (Scheme.ΓSpecIso W.functionField).inv c
      let sfun : ∀ a : {a : (T : Scheme.{u}) × (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) //
          IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}, Γ(a.1.1, ⊤) :=
        fun a => (hfactor_a a).choose.appTop cTop
      have hs_mem : sfun ∈ functionField (schemeStack U) ξ := by
        intro a b h ⟨eM⟩
        have hga := (hfactor_a a).choose_spec.1
        have hgb_uniq := (hfactor_a b).choose_spec.2
        have hpt_b : pt (yoneda.obj U) b.1.2 = h ≫ pt (yoneda.obj U) a.1.2 :=
          hom_eq (yoneda.obj U) eM.hom
        have hcomp_eq : h ≫ (hfactor_a a).choose = (hfactor_a b).choose := by
          apply hgb_uniq
          rw [Category.assoc, hga, hpt_b]
        change (hfactor_a b).choose.appTop cTop = h.appTop ((hfactor_a a).choose.appTop cTop)
        rw [← hcomp_eq, Scheme.Hom.comp_appTop]
        rfl
      refine ⟨⟨sfun, hs_mem⟩, ?_⟩
      rw [show ev ⟨sfun, hs_mem⟩ = (Scheme.ΓSpecIso W.functionField).hom (sfun a₀) from
        genericPointEvaluation_apply ξ W (schemeStackMap i) hξW ⟨sfun, hs_mem⟩]
      have hga₀ : (hfactor_a a₀).choose = 𝟙 (Spec W.functionField) := by
        symm
        apply (hfactor_a a₀).choose_spec.2
        rw [Category.id_comp, ha₀_pt]
      dsimp only [sfun]
      rw [hga₀]
      simp [cTop]
  exact ⟨W, i, hInt, hNoeth, hCI, hWdim, hξi, hclosure, hξW, (RingEquiv.ofBijective ev hbij).symm, rfl⟩

end HodgeAtoms.Stack
