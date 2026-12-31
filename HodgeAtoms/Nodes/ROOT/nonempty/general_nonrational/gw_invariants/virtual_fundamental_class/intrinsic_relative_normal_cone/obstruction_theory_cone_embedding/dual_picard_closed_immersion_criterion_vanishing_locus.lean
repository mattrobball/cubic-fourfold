module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ring_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_closed_condition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_vanishing_generators
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange

/-!
# The vanishing locus of a map to the structure sheaf on the big fppf site
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- On the big fppf site of a groupoid stack, the locus over a scheme `T` where a morphism from
a locally generated sheaf of modules to the structure sheaf vanishes is a closed subscheme of
`T`. -/
theorem exists_isClosedImmersion_vanishing_on_bigFlatSlice
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{1} F.CoGrothendieck)
    (M : SheafOfModules.{1}
      ((ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).over U))
    (d : M.LocalGeneratorsData) (φ : M ⟶ SheafOfModules.unit _) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ (AsSmall.down.obj U).base.left), IsClosedImmersion ζ ∧
      ∀ (V : Scheme.{0}) (g : V ⟶ (AsSmall.down.obj U).base.left),
        (∀ (W : Over U) (a : (AsSmall.down.obj W.left).base.left ⟶ V),
            a ≫ g = (AsSmall.down.map W.hom).base.left →
            ∀ x : M.val.obj (op W), φ.val.app (op W) x = 0) ↔
          ∃ b : V ⟶ Z, b ≫ ζ = g := by
  classical
  let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let p : Over U ⥤ Over ((q.obj U).base.left) :=
    Over.post q ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
  have : q.IsEquivalence := AsSmall.equiv.isEquivalence_inverse
  have hp : p.IsEquivalence := by
    have h0 := (flatSlice_ringedSchemeSite F site (q.obj U)).1
    exact Functor.isEquivalence_trans (Over.post q)
      (Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward (q.obj U).base)
  have : HasPullbacks (Over U) := Adjunction.hasLimitsOfShape_of_equivalence p
  obtain ⟨r, -⟩ := flatSlice_ringIso F site U
  let O := (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).over U
  let γ : ∀ W : Over U, O.obj.obj (op W) →+* Γ((p.obj W).left, ⊤) := fun W =>
    (ULift.ringEquiv.toRingHom).comp (r.hom.app (op W)).hom
  have γinj : ∀ W, Function.Injective (γ W) := by
    intro W x y h
    have h' : (r.hom.app (op W)).hom x = (r.hom.app (op W)).hom y := ULift.ringEquiv.injective h
    have e := (r.app (op W)).hom_inv_id
    have hx := congrArg (fun m => m.hom x) e
    have hy := congrArg (fun m => m.hom y) e
    exact hx.symm.trans ((congrArg (r.app (op W)).inv.hom h').trans hy)
  have γnat : ∀ {W W' : Over U} (h : W' ⟶ W) (f : O.obj.obj (op W)),
      γ W' (O.obj.map h.op f) = (p.map h).left.appTop (γ W f) := by
    intro W W' h f
    have e := congrArg (fun m => m.hom f) (r.hom.naturality h.op)
    exact congrArg ULift.down e
  have φnat : ∀ {W W' : Over U} (h : W' ⟶ W) (x : M.val.obj (op W)),
      φ.val.app (op W') (M.val.map h.op x) = O.obj.map h.op (φ.val.app (op W) x) :=
    fun h x => PresheafOfModules.naturality_apply φ.val h.op x
  let P : ∀ ⦃V : Scheme.{0}⦄, (V ⟶ (q.obj U).base.left) → Prop := fun V g =>
    ∀ (W : Over U) (a : (p.obj W).left ⟶ V), a ≫ g = (p.obj W).hom →
      ∀ x : M.val.obj (op W), φ.val.app (op W) x = 0
  have botIff : ∀ (V : Scheme.{0}) (K : Ideal Γ(V, ⊤)),
      Scheme.IdealSheafData.ofIdealTop K = ⊥ ↔ K = ⊥ := by
    intro V K
    constructor
    · intro h
      refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
      refine V.sheaf.eq_of_locally_eq' (fun W : V.affineOpens => W.1) ⊤
        (fun W => homOfLE le_top) (iSup_affineOpens_eq_top V).ge a 0 fun W => ?_
      have h1 : (Scheme.IdealSheafData.ofIdealTop K).ideal W = ⊥ := by
        rw [h]
        rfl
      rw [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
      rw [map_zero]
      exact (Submodule.eq_bot_iff _).1 h1 _ (Ideal.mem_map_of_mem _ ha)
    · rintro rfl
      refine Scheme.IdealSheafData.ext (funext fun W => ?_)
      rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_bot]
      rfl
  let f : ∀ (W : Over U) (i : d.I) (m : W ⟶ d.X i), (d.generators i).I → Γ((p.obj W).left, ⊤) :=
    fun W i m j => γ W (φ.val.app (op W) (((d.generators i).s j).val (op (Over.mk m))))
  have claim : ∀ (W : Over U) (i : d.I) (m : W ⟶ d.X i) (V : Scheme.{0})
      (g' : V ⟶ (p.obj W).left),
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (f W i m)))).comap g' = ⊥ ↔
        P (g' ≫ (p.obj W).hom) := by
    intro W i m V g'
    rw [Stacks.IdealSheaf.comap_ofIdealTop, botIff, Ideal.map_span, Ideal.span_eq_bot,
      Set.forall_mem_image, Set.forall_mem_range]
    constructor
    · intro h0 W'' a ha x
      let h : W'' ⟶ W := p.preimage (Over.homMk (U := p.obj W'') (V := p.obj W) (a ≫ g')
        (by rw [Category.assoc]; exact ha))
      have hh : (p.map h).left = a ≫ g' := by
        rw [p.map_preimage]
        rfl
      refine app_eq_zero_of_generatingSections_of_hom (d.generators i) φ (h ≫ m) (fun j => ?_)
        (𝟙 W'') x
      have hs := ((d.generators i).s j).property
        (Over.homMk h : Over.mk (h ≫ m) ⟶ Over.mk m).op
      change M.val.map h.op (((d.generators i).s j).val (op (Over.mk m))) =
        ((d.generators i).s j).val (op (Over.mk (h ≫ m))) at hs
      rw [← hs]
      refine (φnat h _).trans (γinj W'' ?_)
      refine (γnat h _).trans (Eq.trans ?_ (map_zero (γ W'')).symm)
      rw [hh, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact (congrArg a.appTop (h0 j)).trans (map_zero _)
    · intro hP j
      let W' := p.objPreimage (Over.mk (g' ≫ (p.obj W).hom))
      let e : p.obj W' ≅ Over.mk (g' ≫ (p.obj W).hom) := p.objObjPreimageIso _
      let h : W' ⟶ W := p.preimage (e.hom ≫ Over.homMk g' rfl)
      have hh : (p.map h).left = e.hom.left ≫ g' := by
        rw [p.map_preimage]
        rfl
      have h1 := hP W' e.hom.left (Over.w e.hom)
        (M.val.map h.op (((d.generators i).s j).val (op (Over.mk m))))
      have h2 := (γnat h _).symm.trans (congrArg (γ W') ((φnat h _).symm.trans h1))
      rw [hh, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
      have h3 := h2.trans (map_zero (γ W'))
      have e4 : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg CommaMorphism.left e.inv_hom_id
      have h4 := congrArg (fun y => e.inv.left.appTop y) h3
      dsimp only at h4
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e4, map_zero] at h4
      simpa using h4
  have mem : ∀ (W : Over U) (R : Sieve W),
      R ∈ ((q.inducedTopology site.siteTopology).over U) W ↔
        R.functorPushforward p ∈
          (Scheme.fppfTopology.over (q.obj U).base.left) (p.obj W) := by
    intro W R
    let a := Over.post (X := U) q
    let b := Over.post (X := q.obj U) (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    have : b.IsEquivalence := (flatSlice_ringedSchemeSite F site (q.obj U)).1
    have h0 : b.inducedTopology (Scheme.fppfTopology.over (q.obj U).base.left) =
        site.siteTopology.over (q.obj U) := (flatSlice_ringedSchemeSite F site (q.obj U)).2.1
    have e1 : R.functorPushforward p = (R.functorPushforward a).functorPushforward b :=
      Sieve.functorPushforward_comp a b R
    rw [e1]
    change _ ↔ (R.functorPushforward a).functorPushforward b ∈
      (Scheme.fppfTopology.over (q.obj U).base.left) (b.obj (a.obj W))
    rw [← Functor.mem_inducedTopology_iff_of_isCoverDense b, h0,
      GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff]
    change R.functorPushforward (Over.forget U) ∈ (q.inducedTopology site.siteTopology) W.left ↔
      (R.functorPushforward a).functorPushforward (Over.forget (q.obj U)) ∈
        site.siteTopology (q.obj W.left)
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense, ← Sieve.functorPushforward_comp,
      ← Sieve.functorPushforward_comp]
    rfl
  have unpack : ∀ (W : Over U) (R : Sieve W) (V : Scheme.{0}) (f : V ⟶ (p.obj W).left),
      (Sieve.overEquiv (p.obj W) (R.functorPushforward p)) f →
        ∃ (W' : Over U) (h : W' ⟶ W) (e : V ⟶ (p.obj W').left),
          R h ∧ e ≫ (p.map h).left = f := by
    rintro W R V f ⟨Z, g, e, ⟨W', h, k, hR, rfl⟩, rfl⟩
    exact ⟨W', h, e ≫ k.left, hR, Category.assoc _ _ _⟩
  have hR := (mem _ _).1 (d.coversTop (Over.mk (𝟙 U)))
  rw [GrothendieckTopology.mem_over_iff] at hR
  have i1 : MorphismProperty.IsStableUnderBaseChange (@Flat : MorphismProperty Scheme.{0}) :=
    inferInstance
  have i2 : MorphismProperty.IsStableUnderBaseChange
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) := inferInstance
  have i3 : MorphismProperty.IsStableUnderComposition (@Flat : MorphismProperty Scheme.{0}) :=
    inferInstance
  have i4 : MorphismProperty.IsStableUnderComposition
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) := inferInstance
  have i5 : MorphismProperty.IsStableUnderBaseChange
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have i6 : MorphismProperty.IsStableUnderComposition
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderComposition.inf
  have i7 : MorphismProperty.IsMultiplicative
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) :=
    { id_mem := fun X => ⟨inferInstanceAs (Flat (𝟙 X)),
        inferInstanceAs (LocallyOfFinitePresentation (𝟙 X))⟩
      comp_mem := fun f g hf hg => i6.comp_mem f g hf hg }
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff
    (P := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}))).1 hR
  have h1U : (p.obj (Over.mk (𝟙 U))).hom = 𝟙 _ := by
    change (q.map (𝟙 U)).base.left = 𝟙 _
    rw [q.map_id]
    rfl
  have lifts : ∀ k : 𝒰.I₀, ∃ (W : Over U) (i : d.I) (_ : W ⟶ d.X i),
      Nonempty (p.obj W ≅ Over.mk (𝒰.f k)) := by
    intro k
    have hk : (Sieve.overEquiv (p.obj (Over.mk (𝟙 U)))
        ((Sieve.ofObjects d.X (Over.mk (𝟙 U))).functorPushforward p)) (𝒰.f k) :=
      h𝒰 (𝒰.X k) (𝒰.f k) (Presieve.ofArrows.mk (f := 𝒰.f) k)
    obtain ⟨W', h, e, hW', he⟩ := unpack (Over.mk (𝟙 U))
      (Sieve.ofObjects d.X (Over.mk (𝟙 U))) (𝒰.X k) (𝒰.f k) hk
    rw [Sieve.mem_ofObjects_iff] at hW'
    obtain ⟨i, ⟨m⟩⟩ := hW'
    have hw : (p.map h).left =
        ((p.obj W').hom : (p.obj W').left ⟶ (p.obj (Over.mk (𝟙 U))).left) := by
      have := Over.w (p.map h)
      rw [h1U] at this
      exact (Category.comp_id _).symm.trans this
    have he' : e ≫ (p.obj W').hom = 𝒰.f k := by
      rw [← hw]
      exact he
    let W := p.objPreimage (Over.mk (𝒰.f k))
    let ι : p.obj W ≅ Over.mk (𝒰.f k) := p.objObjPreimageIso _
    exact ⟨W, i, p.preimage (ι.hom ≫ Over.homMk e he') ≫ m, ⟨ι⟩⟩
  choose W i m ι using lifts
  let ι' := fun k => (ι k).some
  have hloc : ∀ (V : Scheme.{0}) (g : V ⟶ (q.obj U).base.left),
      (∀ k, P (pullback.fst g (𝒰.f k) ≫ g)) → P g := by
    intro V g h W0 a ha x
    let V' := fun k => pullback (p.obj W0).hom (𝒰.f k)
    let W' := fun k => p.objPreimage (Over.mk (pullback.fst (p.obj W0).hom (𝒰.f k) ≫ (p.obj W0).hom))
    let e : ∀ k, p.obj (W' k) ≅ Over.mk (pullback.fst (p.obj W0).hom (𝒰.f k) ≫ (p.obj W0).hom) :=
      fun k => p.objObjPreimageIso _
    let f' : ∀ k, W' k ⟶ W0 := fun k =>
      p.preimage ((e k).hom ≫ Over.homMk (pullback.fst (p.obj W0).hom (𝒰.f k)) rfl)
    let R1 := Sieve.generate (Presieve.ofArrows W' f')
    have hR1 : R1 ∈ ((q.inducedTopology site.siteTopology).over U) W0 := by
      rw [mem, GrothendieckTopology.mem_over_iff]
      refine Scheme.fppfTopology.superset_covering ?_
        (Precoverage.generate_mem_toGrothendieck (𝒰.pullback₁ (p.obj W0).hom).mem₀)
      rintro V1 g1 ⟨V2, a1, b1, ⟨k⟩, rfl⟩
      refine Sieve.downward_closed _ ?_ a1
      let pr := pullback.fst (p.obj W0).hom (𝒰.f k)
      have h0 : R1 (f' k) :=
        ⟨_, 𝟙 _, f' k, Presieve.ofArrows.mk (f := f') k, Category.id_comp _⟩
      have h1 : (R1.functorPushforward p)
          (Over.homMk (U := Over.mk (pr ≫ (p.obj W0).hom)) (V := p.obj W0) pr rfl) := by
        refine ⟨W' k, f' k, (e k).inv, h0, ?_⟩
        rw [p.map_preimage]
        exact ((e k).inv_hom_id_assoc _).symm
      exact ⟨Over.mk (pr ≫ (p.obj W0).hom), Over.homMk pr rfl, 𝟙 _, h1,
        (Category.id_comp pr).symm⟩
      
    have key : ∀ ⦃V1 : Over U⦄ (g1 : V1 ⟶ W0), R1 g1 →
        O.obj.map g1.op (φ.val.app (op W0) x) = 0 := by
      rintro V1 g1 ⟨V2, a1, b1, ⟨k⟩, rfl⟩
      rw [← φnat]
      have hcond : (pullback.fst (p.obj W0).hom (𝒰.f k) ≫ a) ≫ g =
          pullback.snd (p.obj W0).hom (𝒰.f k) ≫ 𝒰.f k := by
        rw [Category.assoc, ha]
        exact pullback.condition
      let aa : (p.obj (W' k)).left ⟶ pullback g (𝒰.f k) :=
        (e k).hom.left ≫ pullback.lift (pullback.fst (p.obj W0).hom (𝒰.f k) ≫ a)
          (pullback.snd _ _) hcond
      have haa : aa ≫ pullback.fst g (𝒰.f k) ≫ g = (p.obj (W' k)).hom := by
        have h5 : (e k).hom.left ≫ pullback.fst (p.obj W0).hom (𝒰.f k) ≫ (p.obj W0).hom =
            (p.obj (W' k)).hom := Over.w (e k).hom
        have h7 : pullback.lift (pullback.fst (p.obj W0).hom (𝒰.f k) ≫ a)
              (pullback.snd _ _) hcond ≫ pullback.fst g (𝒰.f k) ≫ g =
            pullback.fst (p.obj W0).hom (𝒰.f k) ≫ (p.obj W0).hom := by
          erw [pullback.lift_fst_assoc, Category.assoc, ha]
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun m => (e k).hom.left ≫ m) h7).trans h5)
      refine h k V1 ((p.map a1).left ≫ aa) ?_ _
      rw [Category.assoc, haa]
      exact Over.w (p.map a1)
    have hs := (Presheaf.isSheaf_iff_isSheaf_forget ((q.inducedTopology site.siteTopology).over U)
      _ (forget AddCommGrpCat.{1})).1 (SheafOfModules.unit O).isSheaf
    rw [isSheaf_iff_isSheaf_of_type] at hs
    refine (hs R1 hR1).isSeparatedFor.ext fun V1 g1 hg1 => ?_
    exact (key g1 hg1).trans (map_zero (O.obj.map g1.op).hom).symm
  obtain ⟨Z, ζ, hζ, hZ⟩ := exists_isClosedImmersion_of_fpqc_local_condition P
    (fun V V' h g hg W0 a ha x => hg W0 (a ≫ h) (by rw [Category.assoc, ha]) x)
    𝒰.f (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ 𝒰.mem₀)
    (fun k => (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span (Set.range (f (W k) (i k) (m k))))).comap (ι' k).inv.left)
    (fun k V g => by
      rw [← Scheme.IdealSheafData.comap_comp, claim, Category.assoc]
      have h6 : (ι' k).inv.left ≫ (p.obj (W k)).hom = 𝒰.f k := Over.w (ι' k).inv
      rw [h6])
    hloc
  exact ⟨Z, ζ, hζ, hZ⟩

end HodgeAtoms
