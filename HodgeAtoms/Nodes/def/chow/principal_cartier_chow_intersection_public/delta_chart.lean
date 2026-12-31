module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinComponentDischarge
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisorUnit
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart.scheme_class
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_cycle
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.finite_closed_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ChowToGradedCoherentKZero
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductDedekind.GysinTrivial
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme

/-! # The supported Cartier intersection on a finite scheme cover -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The stack map of a closed immersion of separated finite-type schemes over a field is proper. -/
private theorem closedImmersion_stackMap {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (f : Z ⟶ Spec (CommRingCat.of K)) (i : Y ⟶ Z) [AlgebraicGeometry.IsClosedImmersion i]
    (hY : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (i ≫ f)))))
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map f)))) :
    ∃ j : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (i ≫ f))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map f))),
      j.left = schemeStackMap i ∧ IsProperMorphismDMStacks hY hZ j := by
  let j : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (i ≫ f))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map f))) :=
    StackOver.Hom.mk' (schemeStackMap i) (by intro T x; exact Category.assoc x.down.as i f)
  have h := finite_scheme_stack_closed_immersion i
  have hf : IsRepresentableWith
      (fun {P : SchemePresheaf.{u}} {T : Scheme.{u}} (a : P ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ P), IsFinite (yoneda.preimage (e.hom ≫ a))) j.left :=
    ⟨h.1, h.2.1, fun T t =>
      let ⟨R, hr⟩ := h.2.2 T t
      ⟨R, (IntegralSubstack.finite_presheaf_iff _).mp hr⟩⟩
  exact ⟨j, rfl, isProperMorphismDMStacks_of_representable_finite_qc hY hZ j hf,
    isProperMorphismDMStacks_of_representable_finite_lft hY hZ j hf,
    isProperMorphismDMStacks_of_representable_finite_separated hY hZ j hf,
    isProperMorphismDMStacks_of_representable_finite_closed hY hZ j hf⟩

/-- Let `p : Z → D` be a finite map from a scheme, `I ⊆ Z` the zero scheme of the pulled-back parameter
and `q : I → C` the induced map to the zero fibre. Then the supported Cartier intersection satisfies
`δ (p_* b) = q_* (i^* b)`, with `i^*` the Gysin map of `I ⊆ Z` on Chow groups of schemes. -/
theorem principalCartierChowIntersection_chart
    {K : Type u} [Field K] {D : StackOver (Spec (CommRingCat.of K))}
    (hD : IsSeparatedDMFiniteType D) (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (hproper : IsProperMorphismDMStacks hC hD (C.inclusionOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (.of K))))
    (hflat : IsFlatMorphismDMStacks t)
    (z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (.of K))))
    (hz : IsTwoCartesian z (C.inclusionOver D).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0)) t)
    (a : ℤ)
    (δ : rationalChowGroup D.X (a + 1) →ₗ[ℚ] rationalChowGroup C.toStack a)
    (hδ : δ.comp (chowProperPushforward K (a + 1) hC hD (C.inclusionOver D) hproper) = 0 ∧
      ∀ V : IntegralSubstack.IntegralClosedSubstack D,
        V.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) → 0 ≤ a + 1 →
          let cl := closedSubstackFundamentalChowClass D hD V.W (a + 1)
          (V.W ≤ C → δ cl = 0) ∧
          (¬ V.W ≤ C →
            ∃ F : ClosedSubstack C.toStack,
            ∃ f : StackInGroupoids.Hom F.toStack V.W.toStack,
              IsTwoCartesian f (F.inclusionOver (C.toStackOver D)).left
                (V.W.inclusionOver D).left (C.inclusionOver D).left ∧
              δ cl = closedSubstackFundamentalChowClass (C.toStackOver D) hC F a))
    (Z : Over (Spec (CommRingCat.of K))) [IsSeparated Z.hom]
    [hZft : LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsLocallyNoetherian Z.left] :
    let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
    ∀ (hX : IsSeparatedDMFiniteType X) (p : StackOver.Hom X D)
      (hp : IsProperMorphismDMStacks hX hD p)
      (_ : IsRepresentableWith
        (fun {Y : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Y ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q))) p.left)
      (τ : Z.left ⟶ 𝔸(PUnit.{u + 1}; Spec (.of K)))
      (_ : p.left.vcomp t = schemeStackMap τ),
    let g := τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    let I := Stacks.Divisors.zeroScheme Z.left (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
    let XI := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (I.subschemeι ≫ Z.hom)))
    letI : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ Z.hom)
    letI : Z.left.Over (Spec (CommRingCat.of K)) := ⟨Z.hom⟩
    letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of K)) := hZft
    letI : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
    ∀ (hI : IsSeparatedDMFiniteType XI) (q : StackOver.Hom XI (C.toStackOver D))
      (hq : IsProperMorphismDMStacks hI hC q)
      (_ : IsTwoCartesian q.left (schemeStackMap I.subschemeι) (C.inclusionOver D).left p.left)
      (b : TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (a + 1))
      (c : TauCeti.AlgebraicGeometry.Chow.ChowGroup I.subscheme a)
      (_ : tauCeti_chowEquiv (I.subschemeι ≫ Z.hom) a c =
        Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) Z.hom a
          (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g (tauCeti_chowEquiv Z.hom (a + 1) b))
      (x : rationalChowGroup X.X (a + 1)) (y : rationalChowGroup XI.X a)
      (_ : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K Z.left (a + 1)).choose.toAddMonoidHom.toIntLinearMap
          x = (1 : ℚ) ⊗ₜ[ℤ] b)
      (_ : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K I.subscheme a).choose.toAddMonoidHom.toIntLinearMap
          y = (1 : ℚ) ⊗ₜ[ℤ] c),
      δ (chowProperPushforward K (a + 1) hX hD p hp x) = chowProperPushforward K a hI hC q hq y := by
  classical
  intro X hX p hp hfin τ hτ g I XI
  let : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ Z.hom)
  let : Z.left.Over (Spec (CommRingCat.of K)) := ⟨Z.hom⟩
  let : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of K)) := hZft
  let : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
  intro hI q hq hcart b c hbc x y hx hy
  by_cases ha : a < 0
  · exact @Subsingleton.elim _ (rationalChowGroup_subsingleton_of_neg C.toStack a ha) _ _
  have ha0 : 0 ≤ a := not_lt.mp ha
  have : CompactSpace Z.left := (quasiCompact_iff_compactSpace Z.hom).mp inferInstance
  let ZI : Over (Spec (CommRingCat.of K)) := Over.mk (I.subschemeι ≫ Z.hom)
  have : IsLocallyNoetherian ZI.left := ‹IsLocallyNoetherian I.subscheme›
  have : LocallyOfFiniteType ZI.hom := inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
  let S := Stacks.Chow.fieldChowSituation K
  let B := (exists_addEquiv_cyclesOfDimension_schemeStack Z.left (a + 1)).choose
  let E := AddEquiv.addSubgroupCongr (tauCeti_cycles_eq Z.hom (a + 1))
  let B' := (exists_addEquiv_cyclesOfDimension_schemeStack I.subscheme a).choose
  let E' := AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (I.subschemeι ≫ Z.hom) a)
  let G := Stacks.Chow.gysinCycleMap S Z.hom a (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left)
    g (Stacks.Chow.isTrivial_pullback_unitModule I.subschemeι)
  let source : Stacks.Chow.CycleGroup S Z.hom (a + 1) →+
      rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (a + 1) :=
    (rationalCycleBasisComparison X hX (a + 1)).choose.symm.toAddEquiv.toAddMonoidHom.comp
      (((TensorProduct.mk ℤ ℚ (cyclesOfDimension X.X (a + 1)) 1).toAddMonoidHom).comp
        (B.symm.toAddMonoidHom.comp E.symm.toAddMonoidHom))
  let target : Stacks.Chow.CycleGroup S (I.subschemeι ≫ Z.hom) a →+
      rationalCycleGroupDMStack XI hI.1 hI.2.1 hI.2.2 a :=
    (rationalCycleBasisComparison XI hI a).choose.symm.toAddEquiv.toAddMonoidHom.comp
      (((TensorProduct.mk ℤ ℚ (cyclesOfDimension XI.X a) 1).toAddMonoidHom).comp
        (B'.symm.toAddMonoidHom.comp E'.symm.toAddMonoidHom))
  let clX : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (a + 1) →ₗ[ℚ]
      rationalChowGroup X.X (a + 1) :=
    (rationalChowQuotientComparison X hX (a + 1)).exists.choose.toLinearMap ∘ₗ
      (rationalEquivalenceSubspace K X hX (a + 1)).mkQ
  let clI : rationalCycleGroupDMStack XI hI.1 hI.2.1 hI.2.2 a →ₗ[ℚ] rationalChowGroup XI.X a :=
    (rationalChowQuotientComparison XI hI a).exists.choose.toLinearMap ∘ₗ
      (rationalEquivalenceSubspace K XI hI a).mkQ
  obtain ⟨β, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective b
  -- `c` is the class of the Gysin cycle
  have hc : c = TauCeti.AlgebraicGeometry.Chow.cycleClass (E'.symm (G (E β))) := by
    apply (tauCeti_chowEquiv (I.subschemeι ≫ Z.hom) a).injective
    rw [hbc, tauCeti_chowEquiv_mk, tauCeti_chowEquiv_mk, AddEquiv.apply_symm_apply]
    exact (Stacks.Chow.mk_gysinCycleMap S Z.hom a
      (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
      (Stacks.Chow.isTrivial_pullback_unitModule I.subschemeι) (E β)).symm
  have hxs : x = clX (source (E β)) := by
    apply ((exists_addEquiv_chowGroup_schemeStack K Z.left (a + 1)).choose.toIntLinearEquiv.lTensor
      ℚ).injective
    refine hx.trans (Eq.trans ?_ (schemeStack_chowClass_mk Z (a + 1) hX (E.symm (E β))).symm)
    rw [AddEquiv.symm_apply_apply]
  have hys : y = clI (target (G (E β))) := by
    apply ((exists_addEquiv_chowGroup_schemeStack K I.subscheme a).choose.toIntLinearEquiv.lTensor
      ℚ).injective
    refine hy.trans (Eq.trans ?_ (schemeStack_chowClass_mk ZI a hI (E'.symm (G (E β)))).symm)
    rw [hc]
  let lhs : Stacks.Chow.CycleGroup S Z.hom (a + 1) →+ rationalChowGroup C.toStack a :=
    (δ ∘ₗ chowProperPushforward K (a + 1) hX hD p hp ∘ₗ clX).toAddMonoidHom.comp source
  let tail : Stacks.Chow.CycleGroup S (I.subschemeι ≫ Z.hom) a →+ rationalChowGroup C.toStack a :=
    (chowProperPushforward K a hI hC q hq ∘ₗ clI).toAddMonoidHom.comp target
  suffices hmaps : lhs = tail.comp G by
    rw [hxs, hys]
    exact DFunLike.congr_fun hmaps (E β)
  apply Stacks.Chow.cycleGroup_hom_ext S Z.hom (a + 1)
  intro w hw
  have hdim := Stacks.Chow.schemeDeltaDimension_integralComponentAt S Z.hom w
  rw [hw] at hdim
  have hint := Stacks.Chow.isIntegral_integralComponentAt w
  by_cases hcont : I ≤ Stacks.Chow.integralComponentAt w
  · -- a component inside the zero scheme contributes zero on both sides
    refine Eq.trans ?_ ((congrArg tail (Stacks.Chow.gysinCycleMap_of_le S Z.hom a
      (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
      (Stacks.Chow.isTrivial_pullback_unitModule I.subschemeι) _ hint hdim hcont)).trans
        (map_zero tail)).symm
    obtain ⟨d, hdl, hd⟩ := closedImmersion_stackMap Z.hom I.subschemeι hI hX
    let v := Scheme.IdealSheafData.inclusion hcont
    have hi : v ≫ I.subschemeι = (Stacks.Chow.integralComponentAt w).subschemeι :=
      Scheme.IdealSheafData.inclusion_subschemeι hcont
    let e := AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (I.subschemeι ≫ Z.hom) (a + 1))
    let w0 := e.symm (Stacks.Chow.cycleAssociatedToClosedSubscheme S (I.subschemeι ≫ Z.hom) v (a + 1))
    letI : I.subschemeι.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
    have hci : ∀ (i i' : (Stacks.Chow.integralComponentAt w).subscheme ⟶ Z.left)
        [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i'],
        i = i' → Stacks.Chow.cycleAssociatedToClosedSubscheme S Z.hom i (a + 1) =
          Stacks.Chow.cycleAssociatedToClosedSubscheme S Z.hom i' (a + 1) := by
      rintro i _ _ _ rfl
      rfl
    have he : TauCeti.AlgebraicGeometry.Chow.cyclesMap K I.subschemeι w0 =
        E.symm (Stacks.Chow.cycleAssociatedToClosedSubscheme S Z.hom
          (Stacks.Chow.integralComponentAt w).subschemeι (a + 1)) := by
      rw [← hci _ _ hi,
        ← Stacks.Chow.properPushforward_cycleAssociatedToClosedSubscheme_of_isClosedImmersion_comp
          S (I.subschemeι ≫ Z.hom) Z.hom I.subschemeι rfl v (a + 1)]
      apply Subtype.ext
      rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap]
      exact tauCeti_closed_pushforward_eq Z.hom I.subschemeι w0.val
    let y0 : rationalChowGroup XI.X (a + 1) :=
      (rationalChowQuotientComparison XI hI (a + 1)).exists.choose
        (Submodule.Quotient.mk ((rationalCycleBasisComparison XI hI (a + 1)).choose.symm
          ((1 : ℚ) ⊗ₜ[ℤ]
            (exists_addEquiv_cyclesOfDimension_schemeStack I.subscheme (a + 1)).choose.symm w0)))
    have hiO : I.subschemeι ≫ Z.hom = ZI.hom := rfl
    let iO : ZI ⟶ Z := Over.homMk I.subschemeι hiO
    have : IsProper iO.left := inferInstanceAs (IsProper I.subschemeι)
    have hxw : clX (source (Stacks.Chow.cycleAssociatedToClosedSubscheme S Z.hom
          (Stacks.Chow.integralComponentAt w).subschemeι (a + 1))) =
        chowProperPushforward K (a + 1) hI hX d hd y0 :=
      schemeStack_chowClass_closedPushforward ZI Z iO (a + 1) hI hX d hdl hd w0 y0 _
        (schemeStack_chowClass_mk ZI (a + 1) hI w0)
        ((schemeStack_chowClass_mk Z (a + 1) hX _).trans
          (congrArg (fun s => (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass s) he.symm))
    obtain ⟨cell⟩ := hcart.twoCell
    have hpq : (chowProperPushforward K (a + 1) hX hD p hp).comp
          (chowProperPushforward K (a + 1) hI hX d hd) =
        (chowProperPushforward K (a + 1) hC hD (C.inclusionOver D) hproper).comp
          (chowProperPushforward K (a + 1) hI hC q hq) := by
      have hdp : IsProperMorphismDMStacks hI hD (show XI.toOver ⟶ D.toOver from d ≫ p) :=
        dmStackProperComposition hI hX hD d p hd hp
      have h1 := chowProperPushforward_comp_eq_of_iso hI hX hD d p
        (show XI.toOver ⟶ D.toOver from d ≫ p) hd hp hdp ⟨Iso.refl _⟩ (a + 1)
      have h2 := chowProperPushforward_comp_eq_of_iso hI hC hD q (C.inclusionOver D)
        (show XI.toOver ⟶ D.toOver from d ≫ p) hq hproper hdp
        (by
          have hl : (schemeStackMap I.subschemeι).vcomp p.left = d.left.vcomp p.left :=
            congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m p.left) hdl.symm
          exact ⟨cell.trans (eqToIso hl)⟩) (a + 1)
      exact h1.symm.trans h2
    refine (congrArg (fun m => δ (chowProperPushforward K (a + 1) hX hD p hp m)) hxw).trans ?_
    refine (congrArg δ (LinearMap.congr_fun hpq y0)).trans ?_
    exact LinearMap.congr_fun hδ.1 (chowProperPushforward K (a + 1) hI hC q hq y0)
  · -- the chart formula for a component not contained in the zero scheme
    refine Eq.trans ?_ (congrArg tail (Stacks.Chow.gysinCycleMap_of_not_le S Z.hom a
      (Stacks.AlgebraicGeometry.Scheme.unitModule Z.left) g
      (Stacks.Chow.isTrivial_pullback_unitModule I.subschemeι) _ hint hdim hcont)).symm
    refine (congrArg δ (chowProperPushforward_cycleClass hX hD p hp (a + 1) _)).trans ?_
    refine (principalCartierChowIntersection_mk hD C hC a δ hδ.2 _).trans ?_
    refine Eq.trans ?_ (chowProperPushforward_cycleClass hI hC q hq a _).symm
    exact congrArg (fun m => (rationalChowQuotientComparison (C.toStackOver D) hC a).exists.choose
      (Submodule.Quotient.mk m))
      (cartier_finite_chart_projection_general hD C hC t hflat z hz a ha0 Z hX p hp hfin τ hτ
        hI q hq hcart w hw hcont)

end HodgeAtoms.Stack
