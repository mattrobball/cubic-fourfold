module
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_derivation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_embedding

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_zero_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chart_fppf
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.chosen_quotient

public section
open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- The ordinary affine charts of a smooth stack morphism give a covering sieve on
a test of the centre. The specified conormal correction there is a derivation. -/
theorem coneSpecialization_derivationCover
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    {T : Scheme.{0}} (m : T ⟶ c.U) (t : Γ(M, ⊤) →ₛₗ[m.appTop.hom] Γ(T, ⊤)) :
    let I := IT c.i
    let val := fun x : I => t (Scheme.Modules.Hom.app d ⊤
      (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
        (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
          ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property)))))
    ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃U : Scheme.{0}⦄ (f : U ⟶ T), R f → IsAffine U →
      ∃ (A : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec A)
        (Q : Scheme.{0}) (_ : IsAffine Q) (r : Q ⟶ c.P) (_ : Smooth r)
        (s : Q ⟶ V) (_ : Smooth s)
        (v : StackInGroupoids.Hom (schemeStack V) S) (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp c.toTarget) ((schemeStackMap s).vcomp v)))
        (z : U ⟶ Q), z ≫ r = f ≫ m ≫ c.i ∧
        letI : Q.Over (Spec A) := ⟨s ≫ eV.hom⟩
        letI : Algebra A Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
        letI := z.appTop.hom.toAlgebra
        letI : Algebra A Γ(U, ⊤) :=
          (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom).toAlgebra
        ∃ D : Derivation A Γ(Q, ⊤) Γ(U, ⊤), ∀ x : I, D (r.appTop x.val) = f.appTop (val x) := by
  intro I val
  let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
  let := derivedSheafLocallySmall.{1} R
  let loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
  obtain ⟨Ω, hΩ, model, d₀, law, u, hu⟩ := isChartCotangentDifferential_exists_law hS a c M d hd
  subst d₀
  have key : ∀ z : c.U, ∃ (Z : Scheme.{0}) (g : Z ⟶ c.U), z ∈ Set.range g ∧
      Flat g ∧ LocallyOfFinitePresentation g ∧
      ∀ {U : Scheme.{0}} (f : U ⟶ T) (l : U ⟶ Z), l ≫ g = f ≫ m →
      ∃ (A : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec A)
        (Q : Scheme.{0}) (_ : IsAffine Q) (r : Q ⟶ c.P) (_ : Smooth r)
        (s : Q ⟶ V) (_ : Smooth s)
        (v : StackInGroupoids.Hom (schemeStack V) S) (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp c.toTarget) ((schemeStackMap s).vcomp v)))
        (z : U ⟶ Q), z ≫ r = f ≫ m ≫ c.i ∧
        letI : Q.Over (Spec A) := ⟨s ≫ eV.hom⟩
        letI : Algebra A Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
        letI := z.appTop.hom.toAlgebra
        letI : Algebra A Γ(U, ⊤) :=
          (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom).toAlgebra
        ∃ D : Derivation A Γ(Q, ⊤) Γ(U, ⊤), ∀ x : I, D (r.appTop x.val) = f.appTop (val x) := by
    intro z
    let cell : (show (schemeStack c.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap (𝟙 c.P)).vcomp c.toTarget) ≅ c.toTarget :=
      Bicategory.whiskerRightIso (coneSchemeMapId c.P) c.toTarget ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) c.toTarget
    obtain ⟨R, V, eV, k, hk, v, ev, hv, Q, Q', hQ, hQ', x, x', hx, hx', r, s, er, es, r', er',
      f₀, f₁, hf₀, hf₁, hV', hj, hsq, z', hz'⟩ :=
      (relativeAmbientDifferenceZeroAtlasCover a (𝟙 c.P) cell
        (show c.i ≫ 𝟙 c.P = 𝟙 c.U ≫ c.i by simp)).exists_chart z
    obtain ⟨-, hfl, hfp⟩ := relativeAmbientDifferenceChartFppf (i' := c.i) v hv x hx r er
    have hg : IsGroupoidValued (schemeStack c.P).toSchPseudofunctor :=
      fun T => isGroupoid (yoneda.obj c.P) T
    have hr : Smooth r := schemeMap_smooth_of_isRepresentableSmooth r
      (isRepresentableWith_of_iso er (compositionRepresentableEtaleSmooth x
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} c.toTarget v) hx
        (twoFibreProductFst_isRepresentableWith_of_groupoidValued hg hv)))
    have hs : Smooth s := schemeMap_smooth_of_isRepresentableSmooth s
      (isRepresentableWith_of_iso es (compositionRepresentableEtaleSmooth x
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} c.toTarget v) hx
        (twoFibreProductSnd_isRepresentableWith c.toTarget v (P := HoldsViaSome @Smooth) c.smooth)))
    let : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    obtain ⟨e, aV, he⟩ := law.chart_compatible R V eV v hv Q x hx r s er es
    let j := pullback.fst r c.i
    let g := pullback.snd r c.i
    let sq := IsPullback.of_hasPullback r c.i
    refine ⟨_, g, ?_, hfl, hfp, ?_⟩
    · refine ⟨pullback.lift (pullback.fst r' c.i ≫ f₀) (pullback.snd r' c.i ≫ 𝟙 c.U) hsq.symm z', ?_⟩
      dsimp only [g]
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Category.comp_id]
      exact hz'
    intro U f l hl
    refine ⟨R, V, eV, Q, hQ, r, hr, s, hs, v, hv, ⟨?_⟩, l ≫ j, ?_, ?_⟩
    · let chartSquare := fun {T F B A₀ S₀ : SchPseudofunctor.{0}}
          (c : T ⟶ F) (ρ : F ⟶ B) (τ : F ⟶ A₀) (f : B ⟶ S₀) (v : A₀ ⟶ S₀)
          (r : T ⟶ B) (s : T ⟶ A₀)
          (cell : ρ ≫ f ≅ τ ≫ v) (er : c ≫ ρ ≅ r) (es : c ≫ τ ≅ s) =>
        show r ≫ f ≅ s ≫ v from
          whiskerRightIso er.symm f ≪≫ associator c ρ f ≪≫
            whiskerLeftIso c cell ≪≫ (associator c τ v).symm ≪≫ whiskerRightIso es v
      exact @chartSquare (schemeStack Q).toSchPseudofunctor
          (twoFibreProductStack c.toTarget v).toSchPseudofunctor (schemeStack c.P).toSchPseudofunctor
          (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
          x (TauCeti.Stack.twoFiberProduct.fst.{1,0} c.toTarget v)
          (TauCeti.Stack.twoFiberProduct.snd.{1,0} c.toTarget v) c.toTarget v (schemeStackMap r)
          (schemeStackMap s) (twoFibreProductComm.{0,1} c.toTarget v) er es
    · rw [Category.assoc, show j ≫ r = g ≫ c.i from sq.w, ← Category.assoc, hl, Category.assoc]
    let β : (Scheme.Modules.pullback g).obj M ≅
        (Scheme.Modules.pullback j).obj (Q.relativeDifferentials R) :=
      (Scheme.Modules.pullback g).mapIso u ≪≫ (Scheme.Modules.pullbackComp g c.i).app Ω ≪≫
        (Scheme.Modules.pullbackCongr sq.w.symm).app Ω ≪≫
        (Scheme.Modules.pullbackComp j r).symm.app Ω ≪≫ (Scheme.Modules.pullback j).mapIso e
    have hb : (Scheme.Modules.pullback g).map d ≫ β.hom =
        conormalCartesianMap sq ≫ (existsOrdinaryConormalDifferential (R := R) j).exists.choose := by
      dsimp only [β, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc, ← (Scheme.Modules.pullback g).map_comp d u.hom]
      exact he.conormal_comp
    let t' : Γ(M, ⊤) →ₛₗ[(l ≫ g).appTop.hom] Γ(U, ⊤) :=
      { toFun := fun y => f.appTop (t y)
        map_add' := by intros; simp
        map_smul' := by
          intro a x
          rw [t.map_smulₛₗ, hl, Scheme.Hom.comp_appTop]
          exact map_mul f.appTop.hom _ _ }
    obtain ⟨D, hD⟩ := regularSpecialization_chartDerivation R sq M d β hb l t'
    refine ⟨D, fun y => ?_⟩
    have h := hD (c.i.ker.sectionMk y.val
      ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge y.property))
    rw [Scheme.IdealSheafData.sheafι_app_sectionMk] at h
    exact h
  choose Z g hz hfl hfp pts using key
  let Y := fun z => pullback m (g z)
  let F := fun z => pullback.fst m (g z)
  refine ⟨Sieve.ofArrows Y F, ?_, ?_⟩
  · apply Precoverage.generate_mem_toGrothendieck (J := Scheme.fppfPrecoverage)
    change Presieve.ofArrows _ _ ∈ Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun t => ⟨m t, ?_⟩, fun z => ?_⟩
    · dsimp only [F]
      rw [Scheme.Pullback.range_fst]
      exact hz (m t)
    · have := hfl z
      have := hfp z
      exact ⟨inferInstanceAs (Flat (pullback.fst m (g z))),
        inferInstanceAs (LocallyOfFinitePresentation (pullback.fst m (g z)))⟩
  · intro U f hf _
    obtain ⟨z, l, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
    refine pts z _ (l ≫ pullback.snd m (g z)) ?_
    rw [Category.assoc, ← pullback.condition, Category.assoc]

end HodgeAtoms.Stack
