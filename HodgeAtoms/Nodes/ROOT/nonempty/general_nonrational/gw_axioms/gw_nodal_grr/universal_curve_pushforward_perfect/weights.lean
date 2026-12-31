module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

set_option warn.classDefReducibility false in
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- Given a morphism `φ : X ⟶ Z` of stacks over `S` and a group object `G` over `S`,
construct the product morphism `id_G × φ : G ×_S X ⟶ G ×_S Z`. -/
def productActionMap {S : Scheme.{0}} (G : Over S) [GrpObj G]
    (X Z : StackOver S) (φ : StackInGroupoids.Hom X.X Z.X)
    (hOver : φ.vcomp Z.toBase = X.toBase) :
    StackInGroupoids.Hom (groupSchemeActionProduct G X).X (groupSchemeActionProduct G Z).X :=
  let pX := groupSchemeActionProjectionPseudofunctor G X
  schemeStackPullbackPair (f := groupToBase (G := G)) (g := Z.toBase)
    (actFst (G := G) X.toBase) (pX.vcomp φ) (by
      apply strongTrans_eq_of_pt (P := yoneda.obj S)
      intro V x
      have hx := congrArg (fun z : StackInGroupoids.Hom X.X (schemeStack S) =>
        ((z.app ⟨op V⟩).toFunctor.obj x.snd).down.as) hOver
      exact (Discrete.eq_of_hom x.iso.hom).trans hx.symm)

/-- The second projection of `id_G × φ` equals `p_X ≫ φ`. -/
theorem productActionMap_snd {S : Scheme.{0}} (G : Over S) [GrpObj G]
    (X Z : StackOver S) (φ : StackInGroupoids.Hom X.X Z.X)
    (hOver : φ.vcomp Z.toBase = X.toBase) :
    (productActionMap G X Z φ hOver).vcomp (groupSchemeActionProjectionPseudofunctor G Z) =
      (groupSchemeActionProjectionPseudofunctor G X).vcomp φ :=
  schemeStackPullbackPair_snd (f := groupToBase (G := G)) (g := Z.toBase)
    (actFst (G := G) X.toBase) ((groupSchemeActionProjectionPseudofunctor G X).vcomp φ) _

/-- The first projection of `id_G × φ` equals `actFst`. -/
theorem productActionMap_fst {S : Scheme.{0}} (G : Over S) [GrpObj G]
    (X Z : StackOver S) (φ : StackInGroupoids.Hom X.X Z.X)
    (hOver : φ.vcomp Z.toBase = X.toBase) :
    (productActionMap G X Z φ hOver).vcomp (actFst (G := G) Z.toBase) =
      actFst (G := G) X.toBase :=
  schemeStackPullbackPair_fst (f := groupToBase (G := G)) (g := Z.toBase)
    (actFst (G := G) X.toBase) ((groupSchemeActionProjectionPseudofunctor G X).vcomp φ) _

/-- Given a linearization `linV` on `pY^* V`, asserts that the degree-zero pullback comparison on
`TU` and the derived base-change comparison on `TM` are isomorphisms, and that `φ : Rπ_* f^* V ≅ K'`
intertwines the induced equivariant push-pull descent automorphism on `Rπ_* f^* V` with `θ` on `K'`. -/
def EquivariantPushPullDescentMatch
    {Y U M TY TU TM : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom U Y) (π : StackInGroupoids.Hom U M)
    (pY : StackInGroupoids.Hom TY Y) (pU : StackInGroupoids.Hom TU U)
    (pM : StackInGroupoids.Hom TM M)
    (idTf : StackInGroupoids.Hom TU TY) (idTπ : StackInGroupoids.Hom TU TM)
    (hfSq : idTf.vcomp pY = pU.vcomp f) (hπSq : idTπ.vcomp pM = pU.vcomp π)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hTY : IsDeligneMumford TY) (hTU : IsDeligneMumford TU) (hTM : IsDeligneMumford TM)
    (V : ModEt[Y])
    (linV : (Sheaf.modulePullback (RingEt[Y]) (RingEt[TY])
        (inducedEtaleRingedToposMorphism pY hY hTY)).obj V ⟶
      (Sheaf.modulePullback (RingEt[Y]) (RingEt[TY])
        (inducedEtaleRingedToposMorphism pY hY hTY)).obj V)
    (K' : DerEt[M])
    (φ : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj
        ((single₀[U]).obj
          ((Sheaf.modulePullback (RingEt[Y]) (RingEt[U])
            (inducedEtaleRingedToposMorphism f hY hU)).obj V)) ≅ K')
    (θ : (dmStackDerivedPullback pM hM hTM).obj K' ⟶
      (dmStackDerivedPullback pM hM hTM).obj K') : Prop :=
  let pullV := (Sheaf.modulePullback (RingEt[Y]) (RingEt[U])
    (inducedEtaleRingedToposMorphism f hY hU)).obj V
  let fSqIso :=
    ((etaleModuleCompIso f pU hY hU hTU).app V).symm ≪≫
      (etaleModuleTwoIso
        (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := TU.toSchPseudofunctor) (G := Y.toSchPseudofunctor))
          (pU.vcomp f) (idTf.vcomp pY) hfSq.symm) hY hTU).app V ≪≫
      (etaleModuleCompIso pY idTf hY hTY hTU).app V
  let linFU :=
    fSqIso.hom ≫
      (Sheaf.modulePullback (RingEt[TY]) (RingEt[TU])
        (inducedEtaleRingedToposMorphism idTf hTY hTU)).map linV ≫
      fSqIso.inv
  let singleComp :=
    ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism pU hU hTU) 0 pullV
  let RπT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism idTπ hTM hTU)
  let bc :=
    (dmDerivedBaseChangeComparisonOfCell π pM pU idTπ
      (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := TU.toSchPseudofunctor) (G := M.toSchPseudofunctor))
        (pU.vcomp π) (idTπ.vcomp pM) hπSq.symm)
      hU hM hTU hTM
      (dmDerivedPullbackCompIso pM idTπ hM hTM hTU)
      (dmDerivedPullbackCompIso π pU hM hU hTU)).app ((single₀[U]).obj pullV)
  IsIso singleComp ∧ IsIso bc ∧
    ∃ lU : (dmStackDerivedPullback pU hU hTU).obj ((single₀[U]).obj pullV) ⟶
           (dmStackDerivedPullback pU hU hTU).obj ((single₀[U]).obj pullV),
      lU ≫ singleComp = singleComp ≫ (single₀[TU]).map linFU ∧
      ((dmStackDerivedPullback pM hM hTM).map φ.hom ≫ θ ≫
        (dmStackDerivedPullback pM hM hTM).map φ.inv) ≫ bc = bc ≫ RπT.map lU

/-- For a split torus `T` of rank `s` acting trivially on `Y`, `U`, and `M`, and a bundle
`V = ⨁_α V_α` on `Y` where `T` acts on `V_α` by the character `α`, the equivariant push-pull
descent of `V` along `f : U ⟶ Y` and `π : U ⟶ M` descends to an object `E` in
`EquivariantQcohDerivedCategory T QM hQM` on any algebraic quotient `QM = [M/T]` whose pullback
identifies with `Rπ_* f^* V` and whose quotient pullback descent matches the induced equivariant
push-pull descent. Under the derived weight-summand decomposition `splitTorusWeightSummands` of `E`,
the `α`-summand is identified with `Rπ_* f^* V_α` compatibly with `Rπ_* f^*` applied to the
inclusion `V_α ⟶ V`, and the `χ`-summand is zero for `χ ∉ W`. -/
@[blueprint "universal_curve_pushforward_weights"]
def UniversalCurvePushforwardWeights (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β) : Prop :=
  let S : Scheme.{0} := Spec (.of ℂ)
  let M := stableMapDMRealization Y n β
  let hMall := stableMapDMRealization_dm Y n β
  let hM := hMall.1
  let hY := schemeStack_isDeligneMumford Y.scheme
  let hU := U.isDeligneMumford
  let YOver : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
  let UOver : StackOver S := ⟨U.curve, U.proj.vcomp M.toBase⟩
  let fMap : StackInGroupoids.Hom UOver.X YOver.X := U.f
  let πEt := inducedEtaleRingedToposMorphism U.proj hM hU
  let pull : ModEt[YOver.X] ⥤ ModEt[UOver.X] :=
    Sheaf.modulePullback (RingEt[YOver.X]) (RingEt[UOver.X])
      (inducedEtaleRingedToposMorphism fMap hY hU)
  let Rπ := unboundedTotalDirectImage πEt
  let KF : ModEt[YOver.X] ⥤ DerEt[M.X] := pull ⋙ single₀[UOver.X] ⋙ Rπ
  ∃ hOver : fMap.vcomp YOver.toBase = UOver.toBase,
    ∀ (s : ℕ) (W : Finset (TauCeti.SplitTorus.characterGroup (Fin s)))
      (V₀ : W → FiniteLocallyFreeSheaf Y.scheme),
      letI := degreeStableMapProperty_isClosed Y n β
      letI : HasFiniteBiproducts Y.scheme.Modules := Abelian.hasFiniteBiproducts
      let Mslice : StackInGroupoidsOn.{1, 0, 0, 1} (Scheme.fppfTopology.over S) :=
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
      let T := splitTorusOver S (ULift.{0} (Fin s))
      let AM := trivialCoherentAction (yonedaGrp.obj T) Mslice.val
      let trivM := CoherentActionTrivialization.refl (yonedaGrp.obj T) Mslice.val
      ∀ (QM : CoherentStackActionQuotient AM)
        (hQM : IsAlgebraicStack
          (StackOver.ofSlice QM.stack.val QM.stack.property.1 QM.stack.property.2).X),
      let TY := groupSchemeActionProduct T.X YOver
      let TU := groupSchemeActionProduct T.X UOver
      let TM := groupSchemeActionProduct T.X M
      let pY := groupSchemeActionProjectionPseudofunctor T.X YOver
      let pU := groupSchemeActionProjectionPseudofunctor T.X UOver
      let pM := groupSchemeActionProjectionPseudofunctor T.X M
      let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
      let hTU := groupSchemeActionProduct_isDeligneMumford T UOver hU
      let hTM := groupSchemeActionProduct_isDeligneMumford T M hM
      let idTπ : StackInGroupoids.Hom TU.X TM.X :=
        productActionMap T.X UOver M U.proj rfl
      have hπSq : idTπ.vcomp pM = pU.vcomp U.proj :=
        productActionMap_snd T.X UOver M U.proj rfl
      let idTf : StackInGroupoids.Hom TU.X TY.X :=
        productActionMap T.X UOver YOver fMap hOver
      have hfSq : idTf.vcomp pY = pU.vcomp fMap :=
        productActionMap_snd T.X UOver YOver fMap hOver
      let sum : Y.scheme.Modules := ⨁ fun α : W => (V₀ α).obj
      let V : ModEt[YOver.X] := (normalChartEtaleModule Y.scheme).obj sum
      let Ksum := KF.obj V
      let pYpull : ModEt[YOver.X] ⥤ ModEt[TY.X] :=
        Sheaf.modulePullback (RingEt[YOver.X]) (RingEt[TY.X]) (inducedEtaleRingedToposMorphism pY hY hTY)
      let charY (α : W) :
          pYpull.obj ((normalChartEtaleModule Y.scheme).obj (V₀ α).obj) ⟶
            pYpull.obj ((normalChartEtaleModule Y.scheme).obj (V₀ α).obj) :=
        (MonoidalCategory.leftUnitor _).inv ≫
          (splitTorusMonomialMultiplication YOver α.1 ▷ _) ≫
          (MonoidalCategory.leftUnitor _).hom
      let linV : pYpull.obj V ⟶ pYpull.obj V :=
        ∑ α : W,
          pYpull.map ((normalChartEtaleModule Y.scheme).map
            (biproduct.π (fun α : W => (V₀ α).obj) α)) ≫
          charY α ≫
          pYpull.map ((normalChartEtaleModule Y.scheme).map
            (biproduct.ι (fun α : W => (V₀ α).obj) α))
      let pullData := splitTorusQuotientDescent s Mslice hM trivM QM hQM
      let sw := splitTorusWeightSummands s Mslice hM trivM QM hQM
      ∃ (E : EquivariantQcohDerivedCategory T QM hQM)
        (φ : Ksum ≅ pullData.pullback.obj E),
        @EquivariantPushPullDescentMatch YOver.X UOver.X M.X TY.X TU.X TM.X
          fMap U.proj pY pU pM idTf idTπ hfSq hπSq hY hU hM hTY hTU hTM V linV
          (pullData.pullback.obj E) φ
          (trivialActionDescentAut s Mslice hM (pullData.pullback.obj E)
            (pullData.descent E)).hom ∧
        let w := sw.atObj E
        (∀ α : W, ∃ e : KF.obj ((normalChartEtaleModule Y.scheme).obj (V₀ α).obj) ≅ w.summand α.1,
          e.hom ≫ (w.split α.1).i =
            KF.map ((normalChartEtaleModule Y.scheme).map
              (biproduct.ι (fun α : W => (V₀ α).obj) α)) ≫ φ.hom) ∧
        ∀ χ, χ ∉ W → IsZero (w.summand χ)


/-- The defining property of `UniversalCurvePushforwardWeights`, unfolded. -/
theorem UniversalCurvePushforwardWeights_iff (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β) :
    UniversalCurvePushforwardWeights Y n β U ↔  let S : Scheme.{0} := Spec (.of ℂ)
  let M := stableMapDMRealization Y n β
  let hMall := stableMapDMRealization_dm Y n β
  let hM := hMall.1
  let hY := schemeStack_isDeligneMumford Y.scheme
  let hU := U.isDeligneMumford
  let YOver : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
  let UOver : StackOver S := ⟨U.curve, U.proj.vcomp M.toBase⟩
  let fMap : StackInGroupoids.Hom UOver.X YOver.X := U.f
  let πEt := inducedEtaleRingedToposMorphism U.proj hM hU
  let pull : ModEt[YOver.X] ⥤ ModEt[UOver.X] :=
    Sheaf.modulePullback (RingEt[YOver.X]) (RingEt[UOver.X])
      (inducedEtaleRingedToposMorphism fMap hY hU)
  let Rπ := unboundedTotalDirectImage πEt
  let KF : ModEt[YOver.X] ⥤ DerEt[M.X] := pull ⋙ single₀[UOver.X] ⋙ Rπ
  ∃ hOver : fMap.vcomp YOver.toBase = UOver.toBase,
    ∀ (s : ℕ) (W : Finset (TauCeti.SplitTorus.characterGroup (Fin s)))
      (V₀ : W → FiniteLocallyFreeSheaf Y.scheme),
      letI := degreeStableMapProperty_isClosed Y n β
      letI : HasFiniteBiproducts Y.scheme.Modules := Abelian.hasFiniteBiproducts
      let Mslice : StackInGroupoidsOn.{1, 0, 0, 1} (Scheme.fppfTopology.over S) :=
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
      let T := splitTorusOver S (ULift.{0} (Fin s))
      let AM := trivialCoherentAction (yonedaGrp.obj T) Mslice.val
      let trivM := CoherentActionTrivialization.refl (yonedaGrp.obj T) Mslice.val
      ∀ (QM : CoherentStackActionQuotient AM)
        (hQM : IsAlgebraicStack
          (StackOver.ofSlice QM.stack.val QM.stack.property.1 QM.stack.property.2).X),
      let TY := groupSchemeActionProduct T.X YOver
      let TU := groupSchemeActionProduct T.X UOver
      let TM := groupSchemeActionProduct T.X M
      let pY := groupSchemeActionProjectionPseudofunctor T.X YOver
      let pU := groupSchemeActionProjectionPseudofunctor T.X UOver
      let pM := groupSchemeActionProjectionPseudofunctor T.X M
      let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
      let hTU := groupSchemeActionProduct_isDeligneMumford T UOver hU
      let hTM := groupSchemeActionProduct_isDeligneMumford T M hM
      let idTπ : StackInGroupoids.Hom TU.X TM.X :=
        productActionMap T.X UOver M U.proj rfl
      have hπSq : idTπ.vcomp pM = pU.vcomp U.proj :=
        productActionMap_snd T.X UOver M U.proj rfl
      let idTf : StackInGroupoids.Hom TU.X TY.X :=
        productActionMap T.X UOver YOver fMap hOver
      have hfSq : idTf.vcomp pY = pU.vcomp fMap :=
        productActionMap_snd T.X UOver YOver fMap hOver
      let sum : Y.scheme.Modules := ⨁ fun α : W => (V₀ α).obj
      let V : ModEt[YOver.X] := (normalChartEtaleModule Y.scheme).obj sum
      let Ksum := KF.obj V
      let pYpull : ModEt[YOver.X] ⥤ ModEt[TY.X] :=
        Sheaf.modulePullback (RingEt[YOver.X]) (RingEt[TY.X]) (inducedEtaleRingedToposMorphism pY hY hTY)
      let charY (α : W) :
          pYpull.obj ((normalChartEtaleModule Y.scheme).obj (V₀ α).obj) ⟶
            pYpull.obj ((normalChartEtaleModule Y.scheme).obj (V₀ α).obj) :=
        (MonoidalCategory.leftUnitor _).inv ≫
          (splitTorusMonomialMultiplication YOver α.1 ▷ _) ≫
          (MonoidalCategory.leftUnitor _).hom
      let linV : pYpull.obj V ⟶ pYpull.obj V :=
        ∑ α : W,
          pYpull.map ((normalChartEtaleModule Y.scheme).map
            (biproduct.π (fun α : W => (V₀ α).obj) α)) ≫
          charY α ≫
          pYpull.map ((normalChartEtaleModule Y.scheme).map
            (biproduct.ι (fun α : W => (V₀ α).obj) α))
      let pullData := splitTorusQuotientDescent s Mslice hM trivM QM hQM
      let sw := splitTorusWeightSummands s Mslice hM trivM QM hQM
      ∃ (E : EquivariantQcohDerivedCategory T QM hQM)
        (φ : Ksum ≅ pullData.pullback.obj E),
        @EquivariantPushPullDescentMatch YOver.X UOver.X M.X TY.X TU.X TM.X
          fMap U.proj pY pU pM idTf idTπ hfSq hπSq hY hU hM hTY hTU hTM V linV
          (pullData.pullback.obj E) φ
          (trivialActionDescentAut s Mslice hM (pullData.pullback.obj E)
            (pullData.descent E)).hom ∧
        let w := sw.atObj E
        (∀ α : W, ∃ e : KF.obj ((normalChartEtaleModule Y.scheme).obj (V₀ α).obj) ≅ w.summand α.1,
          e.hom ≫ (w.split α.1).i =
            KF.map ((normalChartEtaleModule Y.scheme).map
              (biproduct.ι (fun α : W => (V₀ α).obj) α)) ≫ φ.hom) ∧
        ∀ χ, χ ∉ W → IsZero (w.summand χ)
 := Iff.rfl

end HodgeAtoms.Stack
