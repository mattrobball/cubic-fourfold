module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory WithZero Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The generic chart map and the geometric generic-fibre morphism agree after extension to
a common refinement: there is a morphism `e : Spec Frac(O_{U,u}) ⟶ V` computing the chart
pullback on germs (as in `chartRationalPullback_genericMap`) whose extension along `πU`
equals the extension of `θ` along `πF`, by comparing both maps to `V` through the coarse
space. -/
@[blueprint "canonical_order.field_eq_he"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_fieldEq_he
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField)
    (θ : Spec F.functionField ⟶
      (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1)
    (hθ : letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
      ∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
      ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm
        ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
          ⊤ r)) =
        (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r))
    (hθgeom :
      (ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
    ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
      [IsDomain (U.presheaf.stalk u)]
      [IsDiscreteValuationRing (U.presheaf.stalk u)]
      (x : {x : F // Order.coheight x = 1})
      (_ : dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)),
      ∀ (W : Scheme.{u}) (πF : W ⟶ F) (πU : W ⟶ U) (w : W)
        (r : StackInGroupoids.Hom (schemeStack W) νM₁.source.X)
        (hπF : Etale πF) (hπU : Flat πU) (hwU : πU w = u) (hwF : πF w = x.1)
        (hrF : Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πF)).vcomp
              (((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
                (R.bicategoricalEquivalence.hom.vcomp
                  (TauCeti.Stack.twoFiberProduct.fst _ _))) :
                (schemeStack F).toSchPseudofunctor.StrongTrans
                  νM₁.source.X.toSchPseudofunctor))))
        (hrU : Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)).vcomp p)))
        (F_U : FractionRing (U.presheaf.stalk (πU w)) →+* FractionRing (W.presheaf.stalk w))
        (hF_U : ∀ z : (U.presheaf.stalk (πU w)),
          F_U (algebraMap (U.presheaf.stalk (πU w)) (FractionRing (U.presheaf.stalk (πU w))) z) =
            algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w))
              ((πU.stalkMap w).hom z))
        (F_F : F.functionField →+* FractionRing (W.presheaf.stalk w))
        (hF_F : ∀ z : (F.presheaf.stalk (πF w)),
          F_F (algebraMap (F.presheaf.stalk (πF w)) F.functionField z) =
            algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w))
              ((πF.stalkMap w).hom z))
        ,
      ∃ (ρ : (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.functionField →+*
          FractionRing (U.presheaf.stalk (πU w)))
        (e : Spec (.of (FractionRing (U.presheaf.stalk (πU w)))) ⟶
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1),
        chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w) = ρ ∧
          (∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
            ρ ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
              ⊤ r) =
              (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk (πU w))))).hom (e.appTop r)) ∧
          Spec.map (CommRingCat.ofHom F_U) ≫ e = Spec.map (CommRingCat.ofHom F_F) ≫ θ := by
  classical
  intro U p hEt hSurj u _ _ x _hxpts W πF πU w r hπF hπU _hwU _hwF hrF hrU F_U hF_U F_F hF_F
  let AS := selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole
  let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
  let : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.1
  let : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).1
  obtain ⟨ρ, pW, eU, hDom, hLift, hCoarse, hρgerm⟩ :=
    chartRationalPullback_genericMap (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w)
  have hEqρ : chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w) = ρ :=
    (chartRationalPullback_existsUnique (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj
      (πU w)).unique
      (chartRationalPullback_existsUnique (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj
        (πU w)).choose_spec.1
      (chartRationalPullback_representedValue (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj
        (πU w) ρ pW eU hDom hLift hCoarse hρgerm)
  let M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} := AS.1.left
  let π_S : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace M) := AS.2.1.left
  let V_S : Scheme.{u} := AS.2.2.1
  let j_S : yoneda.obj V_S ⟶ M.obj := AS.2.2.2.1
  have hj_S : (@IsOpenImmersion).presheaf j_S := AS.2.2.2.2.2.2.2.2.2.1
  have : Mono j_S := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj_S
    intro _ _ g _
    exact inferInstance
  let algU : U.presheaf.stalk (πU w) ⟶
      CommRingCat.of (FractionRing (U.presheaf.stalk (πU w))) :=
    CommRingCat.ofHom (algebraMap (U.presheaf.stalk (πU w)) (FractionRing (U.presheaf.stalk (πU w))))
  let algW : W.presheaf.stalk w ⟶ CommRingCat.of (FractionRing (W.presheaf.stalk w)) :=
    CommRingCat.ofHom (algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w)))
  let algF : F.presheaf.stalk (πF w) ⟶ F.functionField :=
    CommRingCat.ofHom (algebraMap (F.presheaf.stalk (πF w)) F.functionField)
  let T_W : Scheme.{u} := Spec (.of (FractionRing (W.presheaf.stalk w)))
  let ηU : Spec (.of (FractionRing (U.presheaf.stalk (πU w)))) ⟶ U :=
    Spec.map algU ≫ U.fromSpecStalk (πU w)
  let ηW : T_W ⟶ W := Spec.map algW ≫ W.fromSpecStalk w
  have hηU : Spec.map (CommRingCat.ofHom F_U) ≫ ηU = ηW ≫ πU := by
    have hcomm : algU ≫ CommRingCat.ofHom F_U = πU.stalkMap w ≫ algW :=
      CommRingCat.hom_ext (RingHom.ext hF_U)
    calc Spec.map (CommRingCat.ofHom F_U) ≫ ηU
        = (Spec.map (CommRingCat.ofHom F_U) ≫ Spec.map algU) ≫ U.fromSpecStalk (πU w) := by
            simp [ηU, Category.assoc]
      _ = Spec.map (algU ≫ CommRingCat.ofHom F_U) ≫ U.fromSpecStalk (πU w) := by
            rw [Spec.map_comp algU (CommRingCat.ofHom F_U)]
      _ = Spec.map (πU.stalkMap w ≫ algW) ≫ U.fromSpecStalk (πU w) := by
            rw [hcomm]
      _ = Spec.map algW ≫ (Spec.map (πU.stalkMap w) ≫ U.fromSpecStalk (πU w)) := by
            rw [Spec.map_comp (πU.stalkMap w) algW, Category.assoc]
      _ = ηW ≫ πU := by
            rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
            simp [ηW, Category.assoc]
  have hkey : Spec.map algF ≫ F.fromSpecStalk (πF w) =
      F.fromSpecStalk (genericPoint F) := by
    obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, -⟩ :=
      F.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (πF w)) isOpen_univ
    haveI : Nonempty U₀ := ⟨⟨πF w, hxU₀⟩⟩
    have hξU₀ : genericPoint F ∈ U₀ :=
      ((genericPoint_spec F).mem_open_set_iff U₀.isOpen).mpr ⟨πF w, Set.mem_univ _, hxU₀⟩
    have hgerm : F.presheaf.germ U₀ (πF w) hxU₀ ≫ algF =
        F.presheaf.germ U₀ (genericPoint F) hξU₀ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      exact F.algebraMap_germ_eq_germToFunctionField (U := U₀) hxU₀ s
    have hx1 : hU₀.fromSpecStalk hxU₀ =
        Spec.map (F.presheaf.germ U₀ (πF w) hxU₀) ≫ hU₀.fromSpec := rfl
    have hx2 : hU₀.fromSpecStalk hξU₀ =
        Spec.map (F.presheaf.germ U₀ (genericPoint F) hξU₀) ≫ hU₀.fromSpec := rfl
    rw [← hU₀.fromSpecStalk_eq_fromSpecStalk hxU₀,
      ← hU₀.fromSpecStalk_eq_fromSpecStalk hξU₀, hx1, hx2, ← Category.assoc,
      ← Spec.map_comp, hgerm]
  have hFF : TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F =
      F.fromSpecStalk (genericPoint F) := by
    have hptL : ∀ pt : Spec F.functionField,
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F pt = genericPoint F := by
      intro pt
      apply Inseparable.eq
      apply Specializes.antisymm
      · rw [specializes_iff_forall_open]
        intro s hs hξs
        haveI : Nonempty (⟨s, hs⟩ : F.Opens) := ⟨⟨genericPoint F, hξs⟩⟩
        have hpre := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage
          (X := F) ⟨s, hs⟩
        have hmem : pt ∈ (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F) ⁻¹ᵁ
            ⟨s, hs⟩ := by
          rw [hpre]
          exact TopologicalSpace.Opens.mem_top pt
        exact hmem
      · exact genericPoint_specializes _
    haveI hsub : Subsingleton (Spec F.functionField) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
    have hptR : ∀ pt : Spec F.functionField,
        F.fromSpecStalk (genericPoint F) pt = genericPoint F := by
      intro pt
      have hpt : pt = genericPoint (Spec (F.presheaf.stalk (genericPoint F))) :=
        Subsingleton.elim pt _
      rw [hpt]
      exact Stacks.AlgebraicGeometry.fromSpecStalk_genericPoint (genericPoint F)
    have hbase : (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F).base =
        (F.fromSpecStalk (genericPoint F)).base := by
      ext pt
      show TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F pt =
        F.fromSpecStalk (genericPoint F) pt
      rw [hptL pt, hptR pt]
    apply Scheme.Hom.ext hbase
    intro U
    by_cases hU : U = ⊥
    · subst hU
      have hpre : (F.fromSpecStalk (genericPoint F)) ⁻¹ᵁ (⊥ : F.Opens) = ⊥ := by
        ext pt
        simp
      haveI : Subsingleton Γ(Spec F.functionField,
          (F.fromSpecStalk (genericPoint F)) ⁻¹ᵁ (⊥ : F.Opens)) := by
        rw [hpre]
        infer_instance
      apply ConcreteCategory.hom_ext
      intro s
      exact Subsingleton.elim _ _
    · have hex : ∃ y, y ∈ U := by
        by_contra hcon
        push Not at hcon
        apply hU
        ext y
        simp [hcon y]
      haveI : Nonempty U := ⟨⟨hex.choose, hex.choose_spec⟩⟩
      have hξU : genericPoint F ∈ U :=
        ((genericPoint_spec F).mem_open_set_iff U.isOpen).mpr
          ⟨hex.choose, Set.mem_univ _, hex.choose_spec⟩
      have hpre : (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F) ⁻¹ᵁ U =
          (F.fromSpecStalk (genericPoint F)) ⁻¹ᵁ U := by
        rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage]
        ext pt
        constructor
        · intro _
          show F.fromSpecStalk (genericPoint F) pt ∈ U
          rw [hptR pt]
          exact hξU
        · intro _
          exact TopologicalSpace.Opens.mem_top pt
      rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app,
        Scheme.fromSpecStalk_app hξU]
      simp only [Category.assoc, ← Functor.map_comp, ← op_comp]
      have hhom : ∀ {V W : (Spec F.functionField).Opens} (h : V = W) (k : W ⟶ ⊤),
          eqToHom h ≫ k = homOfLE le_top := fun h k => Subsingleton.elim _ _
      rw [hhom]
  have hηF : Spec.map (CommRingCat.ofHom F_F) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F = ηW ≫ πF := by
    have hcomm : algF ≫ CommRingCat.ofHom F_F = πF.stalkMap w ≫ algW :=
      CommRingCat.hom_ext (RingHom.ext hF_F)
    calc Spec.map (CommRingCat.ofHom F_F) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F
        = Spec.map (CommRingCat.ofHom F_F) ≫ F.fromSpecStalk (genericPoint F) := by
            rw [hFF]
      _ = Spec.map (CommRingCat.ofHom F_F) ≫ (Spec.map algF ≫ F.fromSpecStalk (πF w)) := by
            rw [hkey]
      _ = Spec.map (algF ≫ CommRingCat.ofHom F_F) ≫ F.fromSpecStalk (πF w) := by
            exact (Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ F.fromSpecStalk (πF w))
                (Spec.map_comp algF (CommRingCat.ofHom F_F)).symm)
      _ = Spec.map (πF.stalkMap w ≫ algW) ≫ F.fromSpecStalk (πF w) := by
            rw [hcomm]
      _ = Spec.map algW ≫ (Spec.map (πF.stalkMap w) ≫ F.fromSpecStalk (πF w)) := by
            rw [Spec.map_comp (πF.stalkMap w) algW, Category.assoc]
      _ = ηW ≫ πF := by
            rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
            simp [ηW, Category.assoc]
  let liftW : StackInGroupoids.Hom νM₁.source.X νM₁.sourceWhole.W.toStack :=
    νM₁.sourceWhole.W.lift (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
      (fun _ _ => by rw [νM₁.source_is_whole]; trivial)
  let Φ : (schemeStack F).toSchPseudofunctor.StrongTrans νM₁.source.X.toSchPseudofunctor :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
      (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _))
  have he_eq : Spec.map (CommRingCat.ofHom F_U) ≫ eU =
      Spec.map (CommRingCat.ofHom F_F) ≫ θ := by
    apply yoneda.map_injective
    apply (cancel_mono j_S).mp
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    obtain ⟨μC⟩ := hCoarse
    obtain ⟨μL⟩ := hLift
    obtain ⟨μrU⟩ := hrU
    obtain ⟨μrF⟩ := hrF
    let wU : (schemeStack (Spec (.of (FractionRing (U.presheaf.stalk (πU w)))))).toSchPseudofunctor.obj
        ⟨op T_W⟩ := ⟨⟨Spec.map (CommRingCat.ofHom F_U)⟩⟩
    have hC1 : pt M.obj ((π_S.app ⟨op T_W⟩).toFunctor.obj
          ((pW.app ⟨op T_W⟩).toFunctor.obj ⟨⟨Spec.map (CommRingCat.ofHom F_U) ≫ ηU⟩⟩)) =
        j_S.app (op T_W) (Spec.map (CommRingCat.ofHom F_U) ≫ eU) :=
      hom_eq M.obj ((μC.app ⟨op T_W⟩).toNatTrans.app wU)
    have hC2 : pt M.obj ((π_S.app ⟨op T_W⟩).toFunctor.obj
          ((liftW.app ⟨op T_W⟩).toFunctor.obj ((Φ.app ⟨op T_W⟩).toFunctor.obj
            ⟨⟨Spec.map (CommRingCat.ofHom F_F) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F⟩⟩))) =
        j_S.app (op T_W) (Spec.map (CommRingCat.ofHom F_F) ≫ θ) :=
      (congrArg (fun q => pt M.obj ((q.app ⟨op T_W⟩).toFunctor.obj
        ⟨⟨Spec.map (CommRingCat.ofHom F_F)⟩⟩)) hθgeom).symm
    rw [← hC1, ← hC2, hηU, hηF]
    let obj₁ := (pW.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πU⟩⟩
    let obj₂ := (liftW.app ⟨op T_W⟩).toFunctor.obj
      ((Φ.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πF⟩⟩)
    let ιS := (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
    let fL1 : (ιS.app ⟨op T_W⟩).toFunctor.obj obj₁ ⟶
        (p.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πU⟩⟩ :=
      (μL.app ⟨op T_W⟩).toNatTrans.app ⟨⟨ηW ≫ πU⟩⟩
    let frU : (r.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW⟩⟩ ⟶
        (p.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πU⟩⟩ :=
      (μrU.app ⟨op T_W⟩).toNatTrans.app ⟨⟨ηW⟩⟩
    let frF : (r.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW⟩⟩ ⟶
        (Φ.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πF⟩⟩ :=
      (μrF.app ⟨op T_W⟩).toNatTrans.app ⟨⟨ηW⟩⟩
    have hIso_frU : IsIso frU := (νM₁.source.X.isGroupoid T_W).all_isIso frU
    have hιobj₂ : (ιS.app ⟨op T_W⟩).toFunctor.obj obj₂ =
        (Φ.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πF⟩⟩ := by
      have hcomp : liftW.vcomp ιS =
          Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor :=
        νM₁.sourceWhole.W.lift_comp_inclusion _ _
      exact congrArg (fun q : νM₁.source.X.toSchPseudofunctor.StrongTrans
          νM₁.source.X.toSchPseudofunctor =>
        (q.app ⟨op T_W⟩).toFunctor.obj ((Φ.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πF⟩⟩)) hcomp
    let fL2 : (ιS.app ⟨op T_W⟩).toFunctor.obj obj₂ ⟶
        (Φ.app ⟨op T_W⟩).toFunctor.obj ⟨⟨ηW ≫ πF⟩⟩ := eqToHom hιobj₂
    have hIso_fL2 : IsIso fL2 := (νM₁.source.X.isGroupoid T_W).all_isIso fL2
    let fS : (ιS.app ⟨op T_W⟩).toFunctor.obj obj₁ ⟶ (ιS.app ⟨op T_W⟩).toFunctor.obj obj₂ :=
      fL1 ≫ @inv _ _ _ _ frU hIso_frU ≫ frF ≫ @inv _ _ _ _ fL2 hIso_fL2
    let fW : obj₁ ⟶ obj₂ := ObjectProperty.homMk fS
    exact hom_eq M.obj ((π_S.app ⟨op T_W⟩).toFunctor.map fW)
  exact ⟨ρ, eU, hEqρ, hρgerm, he_eq⟩

/-- The two pullbacks of rational functions to the common refinement agree: extending the
chart pullback `ρ_{p,u}` and `ψS` along the two stalk maps to the refinement stalk gives the
same map on the function field of the selected coarse open, by comparing both generic maps
`Spec Frac(O_{W,w}) ⟶ V` through the coarse space using the chart compatibility and the
geometric hypothesis `hθgeom`. -/
@[blueprint "canonical_order.field_eq"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_fieldEq
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField)
    (θ : Spec F.functionField ⟶
      (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1)
    (hθ : letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
      ∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
      ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm
        ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
          ⊤ r)) =
        (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r))
    (hθgeom :
      (ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
    ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
      [IsDomain (U.presheaf.stalk u)]
      [IsDiscreteValuationRing (U.presheaf.stalk u)]
      (x : {x : F // Order.coheight x = 1})
      (_ : dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)),
      ∀ (W : Scheme.{u}) (πF : W ⟶ F) (πU : W ⟶ U) (w : W)
        (r : StackInGroupoids.Hom (schemeStack W) νM₁.source.X)
        (hπF : Etale πF) (hπU : Flat πU) (hwU : πU w = u) (hwF : πF w = x.1)
        (hrF : Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πF)).vcomp
              (((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
                (R.bicategoricalEquivalence.hom.vcomp
                  (TauCeti.Stack.twoFiberProduct.fst _ _))) :
                (schemeStack F).toSchPseudofunctor.StrongTrans
                  νM₁.source.X.toSchPseudofunctor))))
        (hrU : Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)).vcomp p)))
        (F_U : FractionRing (U.presheaf.stalk (πU w)) →+* FractionRing (W.presheaf.stalk w))
        (hF_U : ∀ z : (U.presheaf.stalk (πU w)),
          F_U (algebraMap (U.presheaf.stalk (πU w)) (FractionRing (U.presheaf.stalk (πU w))) z) =
            algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w))
              ((πU.stalkMap w).hom z))
        (F_F : F.functionField →+* FractionRing (W.presheaf.stalk w))
        (hF_F : ∀ z : (F.presheaf.stalk (πF w)),
          F_F (algebraMap (F.presheaf.stalk (πF w)) F.functionField z) =
            algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w))
              ((πF.stalkMap w).hom z))
        (t : (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.functionField),
        F_U (chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w) t) =
          F_F (ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm t)) := by
  classical
  intro U p hEt hSurj u _ _ x hxpts W πF πU w r hπF hπU hwU hwF hrF hrU F_U hF_U F_F hF_F t
  obtain ⟨ρ, eU, hEqρ, hρgerm, he_eq⟩ :=
    genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_fieldEq_he
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁
      g gStack hg_eq hg_proper hg_dense R F e hF_proper ψS θ hθ hθgeom
      U p hEt hSurj u x hxpts W πF πU w r hπF hπU hwU hwF hrF hrU F_U hF_U F_F hF_F
  let AS := selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole
  let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
  let : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.1
  let : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).1
  let V_S : Scheme.{u} := AS.2.2.1
  have hHom : F_U.comp ρ = F_F.comp (ψS.toRingHom.comp
      ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm.toRingHom)) := by
    have hFrac : IsFractionRing Γ(V_S, ⊤) V_S.functionField :=
      functionField_isFractionRing_of_isAffineOpen V_S ⊤ (isAffineOpen_top V_S)
    refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(V_S, ⊤)) (RingHom.ext fun r => ?_)
    change F_U (ρ (V_S.germToFunctionField ⊤ r)) = F_F (ψS
      (((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm)
        (V_S.germToFunctionField ⊤ r)))
    have hΓ : ∀ {R' S' : Type u} [CommRing R'] [CommRing S'] (g' : R' →+* S')
        (e' : Spec (.of R') ⟶ V_S),
        g' ((Scheme.ΓSpecIso (.of R')).hom (e'.appTop r)) =
          (Scheme.ΓSpecIso (.of S')).hom ((Spec.map (CommRingCat.ofHom g') ≫ e').appTop r) := by
      intro R' S' _ _ g' e'
      have hnat := congrArg (fun m => m (e'.appTop r))
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g')))
      rw [Scheme.Hom.comp_appTop]
      exact hnat.symm
    have hΓθ : F_F ((Scheme.ΓSpecIso F.functionField).hom (θ.appTop r)) =
        (Scheme.ΓSpecIso (.of (FractionRing (W.presheaf.stalk w)))).hom
          ((Spec.map (CommRingCat.ofHom F_F) ≫ θ).appTop r) := by
      have hnat := congrArg (fun m => m (θ.appTop r))
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom F_F)))
      rw [Scheme.Hom.comp_appTop]
      exact hnat.symm
    rw [hρgerm r, hθ r, hΓ F_U eU, hΓθ, he_eq]
  rw [hEqρ]
  exact RingHom.congr_fun hHom t

end HodgeAtoms.Stack
