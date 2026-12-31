module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_cotangent_char
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.special_point_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Filtration

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms

noncomputable section

universe u

/-- If a morphism `m : Q ⟶ Y ×_S U` has `Y`-component lying in the `T`-fixed-point subfunctor of
`Y`, then `m` is fixed by the target action `(TargetPresheafAction.ofModObj T Y).act U g` for every
`U`-point `g` of `T`. -/
theorem targetPresheafAction_ofModObj_eq_self_of_fixed
    {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
    {Q : Scheme.{u}} (m : Q ⟶ Limits.pullback Y.hom U.hom)
    (hfix :
      let Qover : Over S := Over.mk (m ≫ Limits.pullback.snd Y.hom U.hom ≫ U.hom)
      let mY : Qover ⟶ Y :=
        Over.homMk (m ≫ Limits.pullback.fst Y.hom U.hom)
          (by rw [Category.assoc, Limits.pullback.condition]; rfl)
      mY ∈ (fixedPointFunctor T.X Y).obj (op Qover)) :
    m ≫ ((TargetPresheafAction.ofModObj T Y).act U g).hom = m := by
  let Qover : Over S := Over.mk (m ≫ Limits.pullback.snd Y.hom U.hom ≫ U.hom)
  let mY : Qover ⟶ Y :=
    Over.homMk (m ≫ Limits.pullback.fst Y.hom U.hom)
      (by rw [Category.assoc, Limits.pullback.condition]; rfl)
  have hfix' : MonoidalCategory.whiskerLeft T.X mY ≫ ModObj.smul (M := T.X) (X := Y) =
      snd T.X Qover ≫ mY := hfix
  apply Limits.pullback.hom_ext
  · let S₀ : Over S := Over.mk (𝟙 S)
    let πY : Y ⟶ S₀ := Over.homMk Y.hom (Category.comp_id _)
    have hactOver : γ[T.X, Y] ≫ πY = CartesianMonoidalCategory.snd T.X Y ≫ πY := by
      apply Over.OverMorphism.ext
      simp [πY]
      exact Limits.pullback.condition
    let tU : U ⟶ S₀ := Over.homMk U.hom (Category.comp_id _)
    let isoPB : (Limits.pullback πY tU).left ≅ Limits.pullback Y.hom U.hom :=
      PreservesPullback.iso (Over.forget S) πY tU
    have hiso_hom_fst : isoPB.hom ≫ Limits.pullback.fst Y.hom U.hom =
        (Limits.pullback.fst πY tU).left :=
      PreservesPullback.iso_hom_fst (Over.forget S) πY tU
    have hiso_inv_fst : isoPB.inv ≫ (Limits.pullback.fst πY tU).left =
        Limits.pullback.fst Y.hom U.hom :=
      PreservesPullback.iso_inv_fst (Over.forget S) πY tU
    have hiso_inv_snd : isoPB.inv ≫ (Limits.pullback.snd πY tU).left =
        Limits.pullback.snd Y.hom U.hom :=
      PreservesPullback.iso_inv_snd (Over.forget S) πY tU
    let : ModObj T.X (Limits.pullback πY tU) := HodgeAtoms.Stack.pullbackModObj πY tU hactOver
    let g' : U ⟶ T.X := g
    let actOver : Limits.pullback πY tU ⟶ Limits.pullback πY tU :=
      (Limits.pullback.snd πY tU ≫ g') • 𝟙 (Limits.pullback πY tU)
    have hactOver_fst : actOver ≫ Limits.pullback.fst πY tU =
        (Limits.pullback.snd πY tU ≫ g') • Limits.pullback.fst πY tU := by
      change (CartesianMonoidalCategory.lift (Limits.pullback.snd πY tU ≫ g')
          (𝟙 (Limits.pullback πY tU)) ≫ HodgeAtoms.Stack.pullbackSMul πY tU hactOver) ≫
            Limits.pullback.fst πY tU = _
      rw [Category.assoc, HodgeAtoms.Stack.pullbackSMul, Limits.pullback.lift_fst]
      simp [Hom.smul_def, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
    let q : Qover ⟶ Limits.pullback πY tU :=
      Over.homMk (m ≫ isoPB.inv) (by
        have hw : (Limits.pullback πY tU).hom = (Limits.pullback.snd πY tU).left ≫ U.hom :=
          (Over.w (Limits.pullback.snd πY tU)).symm
        change (m ≫ isoPB.inv) ≫ (Limits.pullback πY tU).hom =
          m ≫ Limits.pullback.snd Y.hom U.hom ≫ U.hom
        rw [hw, Category.assoc, ← Category.assoc isoPB.inv, hiso_inv_snd])
    have hq_fst : q ≫ Limits.pullback.fst πY tU = mY := by
      apply Over.OverMorphism.ext
      change (m ≫ isoPB.inv) ≫ (Limits.pullback.fst πY tU).left =
        m ≫ Limits.pullback.fst Y.hom U.hom
      rw [Category.assoc, hiso_inv_fst]
    let tQ : Qover ⟶ T.X := q ≫ Limits.pullback.snd πY tU ≫ g'
    have hq_act : q ≫ actOver ≫ Limits.pullback.fst πY tU = mY := by
      rw [hactOver_fst, ModObj.comp_smul, hq_fst]
      change tQ • mY = mY
      rw [Hom.smul_def]
      calc CartesianMonoidalCategory.lift tQ mY ≫ ModObj.smul (M := T.X) (X := Y)
          = (CartesianMonoidalCategory.lift tQ (𝟙 Qover) ≫
              MonoidalCategory.whiskerLeft T.X mY) ≫ ModObj.smul (M := T.X) (X := Y) := by
            rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
        _ = CartesianMonoidalCategory.lift tQ (𝟙 Qover) ≫
              (MonoidalCategory.whiskerLeft T.X mY ≫ ModObj.smul (M := T.X) (X := Y)) := by
            rw [Category.assoc]
        _ = CartesianMonoidalCategory.lift tQ (𝟙 Qover) ≫ (snd T.X Qover ≫ mY) := by
            rw [hfix']
        _ = (CartesianMonoidalCategory.lift tQ (𝟙 Qover) ≫ snd T.X Qover) ≫ mY := by
            rw [Category.assoc]
        _ = mY := by rw [CartesianMonoidalCategory.lift_snd, Category.id_comp]
    have hact_eq : ((TargetPresheafAction.ofModObj T Y).act U g).hom =
        isoPB.inv ≫ actOver.left ≫ isoPB.hom := by
      unfold TargetPresheafAction.act
      rfl
    rw [hact_eq, Category.assoc, Category.assoc, Category.assoc, hiso_hom_fst]
    change (q ≫ actOver ≫ Limits.pullback.fst πY tU).left = mY.left
    exact congrArg Over.Hom.left hq_act
  · rw [Category.assoc, (TargetPresheafAction.ofModObj T Y).act_snd U g]

set_option backward.isDefEq.respectTransparency false in
/-- The infinity fixed divisor `gKir.infinityComponent` of the master blowup `W` lies in the
`T'`-fixed-point subfunctor of `W` under `masterTargetModObj gKir`. -/
theorem masterTarget_fixedPointFunctor_infinityComponent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (gKir : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    letI : ModObj T'.X W.over := masterTargetModObj gKir
    gKir.infinityComponent ∈ (fixedPointFunctor T'.X W.over).obj (op X.over) := by
  let S := Spec (CommRingCat.of ℂ)
  let T := TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
  let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
  let W := masterBlowup X.over I
  let : ModObj T.X W := gKir.action
  have : IsClosedImmersion
      (coprod.desc (coprod.desc gKir.infinityComponent gKir.special) gKir.centerComponent).left :=
    gKir.fixed_closed
  have : Mono (coprod.desc (coprod.desc gKir.infinityComponent gKir.special)
      gKir.centerComponent) :=
    ⟨fun _ _ h => Over.OverMorphism.ext ((cancel_mono _).mp (congrArg Over.Hom.left h))⟩
  have hfixT : gKir.infinityComponent ∈ (fixedPointFunctor T.X W).obj (op X.over) := by
    refine (gKir.fixed_universal X.over gKir.infinityComponent).mpr ?_
    refine ⟨coprod.inl ≫ coprod.inl, by simp, fun g hg => ?_⟩
    exact (cancel_mono _).mp (hg.trans (by simp))
  have hfixT' : MonoidalCategory.whiskerLeft T.X gKir.infinityComponent ≫
      ModObj.smul (M := T.X) (X := W) = snd T.X X.over ≫ gKir.infinityComponent := hfixT
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let transport : T' ⟶ T := character ≫ cocharacter
  change MonoidalCategory.whiskerLeft T'.X gKir.infinityComponent ≫
      ((transport.hom.hom ▷ W) ≫ ModObj.smul (M := T.X) (X := W)) =
    snd T'.X X.over ≫ gKir.infinityComponent
  calc MonoidalCategory.whiskerLeft T'.X gKir.infinityComponent ≫
        ((transport.hom.hom ▷ W) ≫ ModObj.smul (M := T.X) (X := W))
      = (MonoidalCategory.whiskerLeft T'.X gKir.infinityComponent ≫ (transport.hom.hom ▷ W)) ≫
          ModObj.smul (M := T.X) (X := W) := (Category.assoc _ _ _).symm
    _ = ((transport.hom.hom ▷ X.over) ≫ MonoidalCategory.whiskerLeft T.X gKir.infinityComponent) ≫
          ModObj.smul (M := T.X) (X := W) := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (transport.hom.hom ▷ X.over) ≫
          (MonoidalCategory.whiskerLeft T.X gKir.infinityComponent ≫
            ModObj.smul (M := T.X) (X := W)) := Category.assoc _ _ _
    _ = (transport.hom.hom ▷ X.over) ≫ (snd T.X X.over ≫ gKir.infinityComponent) := by
        rw [hfixT']
    _ = ((transport.hom.hom ▷ X.over) ≫ snd T.X X.over) ≫ gKir.infinityComponent :=
        (Category.assoc _ _ _).symm
    _ = snd T'.X X.over ≫ gKir.infinityComponent := by
        rw [CartesianMonoidalCategory.whiskerRight_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The special fixed divisor `gKir.special` of the master blowup `W` lies in the
`T'`-fixed-point subfunctor of `W` under `masterTargetModObj gKir`. -/
theorem masterTarget_fixedPointFunctor_special
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (gKir : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    letI : ModObj T'.X W.over := masterTargetModObj gKir
    gKir.special ∈ (fixedPointFunctor T'.X W.over).obj (op (Over.mk (I.blowUpπ ≫ X.over.hom))) := by
  let S := Spec (CommRingCat.of ℂ)
  let T := TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
  let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
  let W := masterBlowup X.over I
  let Bl := Over.mk (I.blowUpπ ≫ X.over.hom)
  let : ModObj T.X W := gKir.action
  have : IsClosedImmersion
      (coprod.desc (coprod.desc gKir.infinityComponent gKir.special) gKir.centerComponent).left :=
    gKir.fixed_closed
  have : Mono (coprod.desc (coprod.desc gKir.infinityComponent gKir.special)
      gKir.centerComponent) :=
    ⟨fun _ _ h => Over.OverMorphism.ext ((cancel_mono _).mp (congrArg Over.Hom.left h))⟩
  have hfixT : gKir.special ∈ (fixedPointFunctor T.X W).obj (op Bl) := by
    refine (gKir.fixed_universal Bl gKir.special).mpr ?_
    have hcomp : (coprod.inr ≫ coprod.inl : Bl ⟶ _) ≫
        coprod.desc (coprod.desc gKir.infinityComponent gKir.special) gKir.centerComponent =
        gKir.special := by
      rw [Category.assoc, coprod.inl_desc, coprod.inr_desc]
    exact ⟨coprod.inr ≫ coprod.inl, hcomp, fun g hg => (cancel_mono _).mp (hg.trans hcomp.symm)⟩
  have hfixT' : MonoidalCategory.whiskerLeft T.X gKir.special ≫
      ModObj.smul (M := T.X) (X := W) = snd T.X Bl ≫ gKir.special := hfixT
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let transport : T' ⟶ T := character ≫ cocharacter
  change MonoidalCategory.whiskerLeft T'.X gKir.special ≫
      ((transport.hom.hom ▷ W) ≫ ModObj.smul (M := T.X) (X := W)) =
    snd T'.X Bl ≫ gKir.special
  calc MonoidalCategory.whiskerLeft T'.X gKir.special ≫
        ((transport.hom.hom ▷ W) ≫ ModObj.smul (M := T.X) (X := W))
      = (MonoidalCategory.whiskerLeft T'.X gKir.special ≫ (transport.hom.hom ▷ W)) ≫
          ModObj.smul (M := T.X) (X := W) := (Category.assoc _ _ _).symm
    _ = ((transport.hom.hom ▷ Bl) ≫ MonoidalCategory.whiskerLeft T.X gKir.special) ≫
          ModObj.smul (M := T.X) (X := W) := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (transport.hom.hom ▷ Bl) ≫
          (MonoidalCategory.whiskerLeft T.X gKir.special ≫
            ModObj.smul (M := T.X) (X := W)) := Category.assoc _ _ _
    _ = (transport.hom.hom ▷ Bl) ≫ (snd T.X Bl ≫ gKir.special) := by
        rw [hfixT']
    _ = ((transport.hom.hom ▷ Bl) ≫ snd T.X Bl) ≫ gKir.special :=
        (Category.assoc _ _ _).symm
    _ = snd T'.X Bl ≫ gKir.special := by
        rw [CartesianMonoidalCategory.whiskerRight_snd]

namespace Stack

set_option backward.isDefEq.respectTransparency false in
/-- **Uniform finite-order cotangent stabilizer bound at infinite contact with a fixed subscheme.**
Let `T` act on a scheme `Y` over `S` fixing a closed subscheme `D ⊆ Y` pointwise. For any genus-zero
stable `n`-marked map `ξ` to `Y` over an algebraically closed field `K` whose `i`-th marking has
infinite contact with `D`, there exists a nonzero `M : ℕ` such that every `T(K)`-stabilizer pair
`(g, t)` of `ξ` acts on the `i`-th cotangent fiber of any `IsPrestableMarkedCotangentRepresentation`
by scalar multiplication by an element `u ∈ K` satisfying `u ^ M = 1`. -/
theorem stableMap_infiniteContact_fixed_stabilizer_cotangent_pow_eq_one
    {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (D : Y.left.IdealSheafData)
    (hDfix : Over.homMk D.subschemeι rfl ∈
      (fixedPointFunctor T.X Y).obj (op (Over.mk (D.subschemeι ≫ Y.hom))))
    {K : Type u} [Field K] [IsAlgClosed K]
    (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject Y.hom k n)
    (hstab : PrestableMap.IsStableMap ξ.of.obj) (i : Fin n)
    (hinf : ∀ j : ℕ,
      (D.comap (ξ.of.obj.map ≫ Limits.pullback.fst Y.hom k)).stalkIdeal
        (ξ.of.obj.curve.marking i (IsLocalRing.closedPoint K)) ≤
      (IsLocalRing.maximalIdeal _) ^ j)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack.{u} n, hG, hS⟩ : StackInGroupoids))
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (x : MarkedCurveSections.Family n (Spec (.of K)))
    (e : MarkedCurveFamily.ofPointed ξ.of.obj.curve ≅ MarkedCurveSections.familyOf x) :
    let objX : (markedCurveStack.{u} n).CoGrothendieck := ⟨Spec (.of K), x⟩
    ∃ M : ℕ, M ≠ 0 ∧
      ∀ (g : (yonedaGrp.obj T).obj (op (Over.mk k))) (t : objX ⟶ objX),
        t.base = 𝟙 (Spec (.of K)) →
        (let arrow := (MarkedCurveSections.familyHom t.fiber).left.hom ≫
            Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
              (AlgSpace.ofScheme.map t.base).hom;
          e.hom.1.left.hom ≫ arrow ≫ e.inv.1.left.hom ≫ yoneda.map ξ.of.obj.map =
            yoneda.map (ξ.of.obj.map ≫
              ((TargetPresheafAction.ofModObj T Y).act (Over.mk k) g).hom)) →
        ∃ u : K, u ^ M = 1 ∧
          ∀ a : L.carrier.val.obj (op objX),
            L.carrier.val.map t.op a = ((Scheme.ΓSpecIso (.of K)).inv.hom u) • a := by
  classical
  let C := ξ.of.obj.curve
  let p := C.marking i (IsLocalRing.closedPoint K)
  let m : C.total ⟶ Y.left := ξ.of.obj.map ≫ Limits.pullback.fst Y.hom k
  -- Step 1: Pick an irreducible component `E` of `C.total` containing `p`.
  have hp_mem : p ∈ ⋃₀ irreducibleComponents C.total := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨E, hE, hpE⟩ := Set.mem_sUnion.mp hp_mem
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  have : Stacks.AlgebraicGeometry.IsNormal f.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField hE.1.genericPoint
  have : AlgebraicGeometry.IsIntegral f.normalization :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
  have : AlgebraicGeometry.IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K C.toBase hE.1.genericPoint
  -- Step 2: Lift `p` to a point `xp` of `f.normalization`.
  have hν_η : ν (genericPoint f.normalization) = hE.1.genericPoint :=
    fromNormalization_genericPoint C.toBase E hE
  have hE_sub : E ⊆ Set.range ν := by
    have hcl : closure {hE.1.genericPoint} ⊆ Set.range ν :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨genericPoint f.normalization, hν_η⟩)
        ν.isClosedMap.isClosed_range
    have hEcl : closure {hE.1.genericPoint} = E :=
      hE.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
    intro z hz
    rw [← hEcl] at hz
    exact hcl hz
  obtain ⟨xp, hxp⟩ := hE_sub hpE
  -- Step 3: Infinite contact at `p` forces `ν ≫ m` to factor scheme-theoretically through `D`.
  have : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
  obtain ⟨W, hW, hpW, -⟩ := exists_isAffineOpen_mem_and_subset (X := C.total) (Opens.mem_top p)
  have hnoethW : IsNoetherianRing Γ(C.total, W) :=
    IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let := C.total.presheaf.algebra_section_stalk ⟨p, hpW⟩
  have := hW.isLocalization_stalk ⟨p, hpW⟩
  have : IsNoetherianRing (C.total.presheaf.stalk p) :=
    IsLocalization.isNoetherianRing (hW.primeIdealOf ⟨p, hpW⟩).asIdeal.primeCompl
      (C.total.presheaf.stalk p) hnoethW
  have hbot_p : (D.comap m).stalkIdeal p = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isLocalRing
      (IsLocalRing.maximalIdeal (C.total.presheaf.stalk p))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
    exact le_iInf hinf
  have hbot_νxp : (D.comap m).stalkIdeal (ν xp) = ⊥ := by
    rw [hxp]; exact hbot_p
  have hbot_xp : (D.comap (ν ≫ m)).stalkIdeal xp = ⊥ := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.stalkIdeal_comap, hbot_νxp,
      Ideal.map_bot]
  obtain ⟨U, hU, hxpU, -⟩ := exists_isAffineOpen_mem_and_subset (X := f.normalization)
    (Opens.mem_top xp)
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ xp hxpU] at hbot_xp
  have hU_bot : (D.comap (ν ≫ m)).ideal ⟨U, hU⟩ = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have h0 : f.normalization.presheaf.germ U xp hxpU a = 0 := by
      have hmem' : f.normalization.presheaf.germ U xp hxpU a ∈
          ((D.comap (ν ≫ m)).ideal ⟨U, hU⟩).map
            (f.normalization.presheaf.germ U xp hxpU).hom :=
        Ideal.mem_map_of_mem _ ha
      rw [hbot_xp] at hmem'
      exact hmem'
    exact germ_injective_of_isIntegral f.normalization xp hxpU (h0.trans (map_zero _).symm)
  have hηU : genericPoint f.normalization ∈ U := by
    by_contra hnot
    exact (U.isOpen.isClosed_compl.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hnot)
      (by rw [genericPoint_spec]; trivial)) hxpU
  have hη_supp : genericPoint f.normalization ∈ (D.comap (ν ≫ m)).support := by
    rw [Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top,
      Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ _ hηU, hU_bot, Ideal.map_bot]
    exact bot_ne_top
  have hall : ∀ y : f.normalization, (ν ≫ m) y ∈ D.support := fun y => by
    have hy : y ∈ (D.comap (ν ≫ m)).support :=
      (genericPoint_specializes y).mem_closed (D.comap (ν ≫ m)).support.isClosed hη_supp
    rwa [Scheme.IdealSheafData.support_comap] at hy
  obtain ⟨gD, hgD⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
      D (ν ≫ m)).mpr (by rintro _ ⟨y, rfl⟩; exact hall y)
  -- Step 4: Since `D` is `T`-fixed, `ν ≫ ξ.map` is fixed by every `g : T(K)`.
  have hfix_map : ∀ g : (yonedaGrp.obj T).obj (op (Over.mk k)),
      (ν ≫ ξ.of.obj.map) ≫ ((TargetPresheafAction.ofModObj T Y).act (Over.mk k) g).hom =
        ν ≫ ξ.of.obj.map := by
    intro g
    refine targetPresheafAction_ofModObj_eq_self_of_fixed T Y (Over.mk k) g
      (ν ≫ ξ.of.obj.map) ?_
    let Qover : Over S :=
      Over.mk ((ν ≫ ξ.of.obj.map) ≫ Limits.pullback.snd Y.hom k ≫ k)
    let mY : Qover ⟶ Y :=
      Over.homMk ((ν ≫ ξ.of.obj.map) ≫ Limits.pullback.fst Y.hom k)
        (by rw [Category.assoc, Limits.pullback.condition]; rfl)
    let gDover : Qover ⟶ Over.mk (D.subschemeι ≫ Y.hom) :=
      Over.homMk gD (by
        change gD ≫ D.subschemeι ≫ Y.hom = (ν ≫ ξ.of.obj.map) ≫ Limits.pullback.snd Y.hom k ≫ k
        rw [← Category.assoc, hgD]
        change (ν ≫ ξ.of.obj.map ≫ Limits.pullback.fst Y.hom k) ≫ Y.hom = _
        rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc])
    have hmY_eq : gDover ≫ (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ Y.hom) ⟶ Y) =
        mY := by
      apply Over.OverMorphism.ext
      change gD ≫ D.subschemeι = (ν ≫ ξ.of.obj.map) ≫ Limits.pullback.fst Y.hom k
      rw [hgD, Category.assoc]
    have hmem : gDover ≫ (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ Y.hom) ⟶ Y) ∈
        (fixedPointFunctor T.X Y).obj (op Qover) :=
      (fixedPointFunctor T.X Y).map gDover.op hDfix
    rw [hmY_eq] at hmem
    exact hmem
  -- Step 5: Apply `stableMap_markedComponent_cotangent_pow_eq_one` on component `E`.
  obtain ⟨M, hM, hcot⟩ :=
    stableMap_markedComponent_cotangent_pow_eq_one Y.hom k n ξ hstab i hE hpE hG hS L hL x e
  refine ⟨M, hM, ?_⟩
  intro g t ht hstab_eq
  refine hcot t ht ?_
  calc yoneda.map ν ≫ e.hom.1.left.hom ≫
        ((MarkedCurveSections.familyHom t.fiber).left.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
            (AlgSpace.ofScheme.map t.base).hom) ≫
        e.inv.1.left.hom ≫ yoneda.map ξ.of.obj.map
      = yoneda.map ν ≫ (e.hom.1.left.hom ≫
        ((MarkedCurveSections.familyHom t.fiber).left.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
            (AlgSpace.ofScheme.map t.base).hom) ≫
        e.inv.1.left.hom ≫ yoneda.map ξ.of.obj.map) := by simp only [Category.assoc]
    _ = yoneda.map ν ≫ yoneda.map (ξ.of.obj.map ≫
          ((TargetPresheafAction.ofModObj T Y).act (Over.mk k) g).hom) := by
        rw [hstab_eq]
    _ = yoneda.map ((ν ≫ ξ.of.obj.map) ≫
          ((TargetPresheafAction.ofModObj T Y).act (Over.mk k) g).hom) := by
        rw [← CategoryTheory.Functor.map_comp, Category.assoc]
    _ = yoneda.map (ν ≫ ξ.of.obj.map) := by rw [hfix_map g]
    _ = yoneda.map ν ≫ yoneda.map ξ.of.obj.map := CategoryTheory.Functor.map_comp _ _ _

end Stack

end

end HodgeAtoms
