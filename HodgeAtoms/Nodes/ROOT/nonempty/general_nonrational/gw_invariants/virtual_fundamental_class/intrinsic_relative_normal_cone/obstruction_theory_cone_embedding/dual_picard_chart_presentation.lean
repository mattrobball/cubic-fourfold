module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Over a locally Noetherian base scheme, with the Deligne–Mumford stack locally
of finite type over it and `v` the canonical ringed-topos morphism, over an étale
surjective chart of the stack on which the perfect complex of amplitude `[-1,0]`
has a two-term finite locally free presentation, the projection from a stack
modelled on the derived dual Picard stack, with its action compared to the Picard
scalar action, admits a cone-stack presentation with an equivariant atlas for the
pulled-back action. -/
theorem dualPicardChartPresentation
    {Base : Scheme.{0}}
    [IsLocallyNoetherian Base]
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (StackOver.ofSlice F hF hStk))
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    {Ecal : StackInGroupoids.{0}}
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hX v E).CoGrothendieck)
    (hScalar :
      let Fl := SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))
      let K := (DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E)
      let Krep : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage K
      let trunc := (goodTruncationArrow Fl).obj Krep
      ComparesDerivedPicardScalarAction F hF hStk site trunc
        (V := Ecal) (π := π) action (dmStackDualPicard F hF hStk site hX v E)
        (dmStackDualPicardZero F hF hStk site hX v E) model) :
    ∃ (U : Scheme.{0})
      (u : (schemeStack U).toSchPseudofunctor ⟶
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Etale) u ∧
        IsRepresentableWith (HoldsViaSome @Surjective) u ∧
        ∃ (pres : ConeStackPresentation π U u)
          (sU : U ⟶ Base)
          (hsU : u ≫ (StackOver.ofSlice F hF hStk).toBase ≅
            HodgeAtoms.schemeStackMap sU)
          (cone : HodgeAtoms.Cones.Cone U pres.B)
          (h : (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left ⟶ pres.C₁)
          (hh : IsIso h)
          (hh_over : h ≫ pres.q =
            (((gradedRelativeSpec U).obj (op pres.B.B)).fst).hom)
          (hh_charts : ∀ W : U.affineOpens,
            let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B
            let A : CommMon U.Modules := Q.obj
            letI : A.X.IsQuasicoherent := Q.property
            A.relativeSpecCover.f W ≫ h =
              eqToHom (A.relativeSpecCover_X W) ≫
                Spec.map (CommRingCat.ofHom
                  (GradedQuasicoherentAlgebra.gradedSectionsEquiv
                    pres.B.B W.1 W.2).toRingHom) ≫
                (gradedConeChartIso pres.B W).inv ≫ Limits.pullback.fst pres.q W.1.ι)
          (atlas : HodgeAtoms.Cones.EquivariantMorphism
            (cone.representedStackAction sU)
            (action.pullback u (HodgeAtoms.schemeStackMap sU) hsU)),
          atlas.φ = HodgeAtoms.schemeStackMap h ≫ pres.π_pullback := by
  obtain ⟨I, V, w, u, sU, hu, hs, hsm, ⟨hsU⟩, hN, hi, hw, hp⟩ :=
    exists_noetherian_coproduct_presentation_chart (StackOver.ofSlice F hF hStk) hX finiteX hE
  obtain ⟨F₀, F₁, d, Φ, hΦ, ha, has, ⟨hq⟩, e, he⟩ :=
    exists_dualPicardLinearChart F hF hStk site hX finiteX v hv E π action model hScalar
      V w u hu hi hw hp sU hsU
  let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
  let D := (FiniteLocallyFreeSheaf.toQuasicoherent (∐ V)).obj F₁.dual
  let B := dualPicardChartSymmetricConeAlgebra D hD
  let a := dualPicardChartAtlas d hD ≫ Φ
  let R := fun (C : Cones.GradedConeAlgebra (∐ V))
      (b : (schemeStack (gradedConeScheme C)).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π u) =>
    ∃ (cone : Cones.Cone (∐ V) C) (atlas : Cones.EquivariantMorphism
        (cone.representedStackAction sU) (action.pullback u (schemeStackMap sU) hsU)),
      atlas.φ = schemeStackMap (𝟙 (gradedConeScheme C)) ≫ b
  have hff : ∀ T : Scheme.{0},
      (Φ.app (.mk (op T))).toFunctor.Full ∧ (Φ.app (.mk (op T))).toFunctor.Faithful := by
    intro T
    let := hΦ T
    exact ⟨inferInstance, inferInstance⟩
  let := dualPicardChartTranslationConeAddModObj d hD
  obtain ⟨pres, cone, atlas, hatlas⟩ :=
    ConeStackPresentation.exists_of_chartAtlas π u hsm F₀ B a ha has hq
      ⟨dualPicardChartTranslationConeAddModObj d hD,
        isAddActionGroupoidPresentation_of_fullyFaithful Φ hff _
          (translationConeGroupoid d hD)⟩ R ⟨dualPicardChartSymmetricCone D hD, e, he⟩
  refine ⟨∐ V, u, hu, hs, pres, sU, hsU, cone, 𝟙 pres.C₁, inferInstance, ?_, ?_, atlas, hatlas⟩
  · exact Category.id_comp pres.q
  · intro W
    exact (Category.comp_id
      ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover.f W)).trans
      (relativeSpecCover_f_eq_chart pres.B W)

end HodgeAtoms
