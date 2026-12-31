module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.proper_dm_stack_chow_smooth_projective_generators
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.scheme_curve_chow_fibre_scalar

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Fibre integration of a line of constant degree on a prestable curve over a smooth projective base. -/
@[blueprint "curve_chow_fibre_scalar"]
theorem curveChowFibreScalar
    (T : Over (Spec (.of ℂ))) (d n : ℕ)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom] (P : PointedPrestableFamily T.left n)
    (hP : GenusZero P.toBase) (N : InvertibleSheaf P.total) (m : ℤ)
    (hdeg : ∀ (t : Spec (.of ℂ) ⟶ T.left), t ≫ T.hom = 𝟙 _ →
      letI : (pullback P.toBase t).Over (Spec (.of ℂ)) := ⟨pullback.snd P.toBase t⟩
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (pullback.fst P.toBase t)).obj N) = m) :
    let C : Over (Spec (.of ℂ)) := Over.mk (P.toBase ≫ T.hom)
    let X : StackOver (Spec (.of ℂ)) := ⟨schemeStack C.left, schemeStackMap C.hom⟩
    let Z : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    ∀ (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
      (π : StackOver.Hom X Z) (_ : π.left = schemeStackMap P.toBase)
      (flat : IsFlatMorphismDMStacks π.left) (pure : IsPureRelativeDimensionDMStacks π.left 1)
      (proper : IsProperMorphismDMStacks hX hZ π)
      (B : StackFiniteLocallyFreeModule (schemeStack C.left))
      (_ : ∀ (x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (B.pullback x).rank t = 1)
      (hB : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (schemeStack C.left).toSchPseudofunctor) (stackFiniteLocallyFree_toEtale B))
      (_ : Nonempty ((B.pullback ⟨C.left, ⟨⟨𝟙 C.left⟩⟩⟩).obj ≅ N.obj))
      (t : rationalChowGroup Z.X (d : ℤ)),
      LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap t =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) →
      chowProperPushforward ℂ (d : ℤ) hX hZ π proper
        (rationalChowReindex (show (d : ℤ) + 1 - 1 = d by omega)
          (@firstChernChowOperation ℂ _ X hX (stackFiniteLocallyFree_toEtale B) hB
            ((d : ℤ) + 1) (rationalChowFlatPullback hX hZ π flat 1 pure d t))) = (m : ℚ) • t := by
  classical
  let _ := hP
  intro C X Z hX hZ π hπ flat pure proper B hBrank hB hBN t ht
  let : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  have : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType T.hom)
  have : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsProper P.toBase := inferInstance
  let : P.total.Over (Spec (.of ℂ)) := ⟨P.toBase ≫ T.hom⟩
  have : LocallyOfFiniteType (P.total ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (P.toBase ≫ T.hom))
  have : IsProper (P.total ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (P.toBase ≫ T.hom))
  have : IsLocallyNoetherian P.total := LocallyOfFiniteType.isLocallyNoetherian P.toBase
  have : P.toBase.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : SyntomicOfRelativeDimension 1 P.toBase := PrestableFamily.syntomic P.toBase
  have : AlgebraicGeometry.Flat P.toBase := inferInstance
  have : PureRelativeDimension 1 P.toBase := inferInstance
  have : CompactSpace T.left := (quasiCompact_iff_compactSpace T.hom).mp inferInstance
  have : CompactSpace P.total := (quasiCompact_iff_compactSpace (P.total ↘ Spec (.of ℂ))).mp inferInstance
  obtain ⟨eBN⟩ := hBN
  have hScheme := schemeCurveChowFibreScalar T d P.toBase N m hdeg
  have hFlat :
      ∀ {sU : StackInGroupoids.Hom (schemeStack P.total) (schemeStack (Spec (.of ℂ)))}
        {sV : StackInGroupoids.Hom (schemeStack T.left) (schemeStack (Spec (.of ℂ)))}
        (_ : sU = ofPresheafHom (yoneda.map (P.total ↘ Spec (.of ℂ))))
        (_ : sV = ofPresheafHom (yoneda.map (T.left ↘ Spec (.of ℂ))))
        (hXs : IsSeparatedDMFiniteType ⟨schemeStack P.total, sU⟩)
        (hZs : IsSeparatedDMFiniteType ⟨schemeStack T.left, sV⟩)
        (g : StackOver.Hom ⟨schemeStack P.total, sU⟩ ⟨schemeStack T.left, sV⟩)
        (_ : g.left = ofPresheafHom (yoneda.map P.toBase))
        (hg : IsFlatMorphismDMStacks g.left)
        (hr : IsPureRelativeDimensionDMStacks g.left 1)
        (x : rationalChowGroup (schemeStack T.left) (d : ℤ)),
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ P.total ((d : ℤ) + (1 : ℕ))).toIntLinearMap
          (rationalChowFlatPullback hXs hZs g hg 1 hr (d : ℤ) x) =
          LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ P.toBase 1 (n := (d : ℤ))).toIntLinearMap
            (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap x) := by
    intro sU sV hsU hsV hXs hZs g hgl hg hr x
    subst hsU
    subst hsV
    exact chowGroupSchemeStackHom_flatPullback ℂ P.toBase 1 (d : ℤ) hXs hZs g hgl hg hr x
  have : IsLocallyNoetherian C.left := inferInstanceAs (IsLocallyNoetherian P.total)
  have : LocallyOfFiniteType C.hom := inferInstanceAs (LocallyOfFiniteType (P.toBase ≫ T.hom))
  have hChern :
      ∀ {s : StackInGroupoids.Hom (schemeStack C.left) (schemeStack (Spec (.of ℂ)))}
        (_ : s = ofPresheafHom (yoneda.map C.hom))
        (hXs : IsSeparatedDMFiniteType ⟨schemeStack C.left, s⟩)
        (β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension P.total ((d : ℤ) + 1))
        (x : rationalChowGroup (schemeStack P.total) ((d : ℤ) + 1)),
        LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ P.total ((d : ℤ) + 1)).choose.toAddMonoidHom.toIntLinearMap x =
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β →
        LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ P.total (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap
            (rationalChowReindex (show (d : ℤ) + 1 - 1 = d by omega)
              (@firstChernChowOperation ℂ _ ⟨schemeStack C.left, s⟩ hXs
                (stackFiniteLocallyFree_toEtale B) hB ((d : ℤ) + 1) x)) =
          (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap ℂ N.obj β := by
    intro s hs hXs β x hx
    subst hs
    exact @firstChernChowOperation_schemeStack ℂ _ C _ _ hXs B hBrank hB N.obj N.property eBN (d : ℤ) β x hx
  have hInj : Function.Injective
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left (d : ℤ)).toIntLinearMap) := by
    rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ T.left (d : ℤ)]
    have hlin : (exists_addEquiv_chowGroup_schemeStack ℂ T.left (d : ℤ)).choose.toIntLinearEquiv.toLinearMap =
        (exists_addEquiv_chowGroup_schemeStack ℂ T.left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap := by
      ext y
      rfl
    rw [← hlin]
    exact ((exists_addEquiv_chowGroup_schemeStack ℂ T.left (d : ℤ)).choose.toIntLinearEquiv.lTensor ℚ).injective
  apply hInj
  let pOver : C ⟶ T := Over.homMk P.toBase rfl
  have : IsProper pOver.left := inferInstanceAs (IsProper P.toBase)
  let xPull : rationalChowGroup X.X ((d : ℤ) + 1) :=
    rationalChowFlatPullback hX hZ π flat 1 pure (d : ℤ) t
  have hxPull : LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ P.total ((d : ℤ) + 1)).toIntLinearMap xPull =
      (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.flatPullback ℂ P.toBase 1
        (TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))) := by
    have h1 := hFlat (schemeStackMap_def C.hom) (schemeStackMap_def T.hom) hX hZ π
      (hπ.trans (schemeStackMap_def P.toBase)) flat pure t
    change LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ P.total ((d : ℤ) + (1 : ℕ))).toIntLinearMap xPull = _
    rw [h1, ht, LinearMap.lTensor_tmul]
    rfl
  obtain ⟨β, hβ⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective
    (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ P.toBase 1
      (TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))))
  have hxPull' : LinearMap.lTensor ℚ
      (exists_addEquiv_chowGroup_schemeStack ℂ P.total ((d : ℤ) + 1)).choose.toAddMonoidHom.toIntLinearMap xPull =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β := by
    rw [← chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ P.total ((d : ℤ) + 1), hxPull, hβ]
  have hyCap : LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ P.total (d : ℤ)).toIntLinearMap
      (rationalChowReindex (show (d : ℤ) + 1 - 1 = d by omega)
        (@firstChernChowOperation ℂ _ X hX (stackFiniteLocallyFree_toEtale B) hB ((d : ℤ) + 1) xPull)) =
      (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.chernCap ℂ N.obj (n := (d : ℤ))
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ P.toBase 1
          (TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) := by
    rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ P.total (d : ℤ),
      hChern (schemeStackMap_def C.hom) hX β xPull hxPull',
      ← hβ, HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  have hPush := chowGroupSchemeStackHom_properPushforward ℂ C T pOver (d : ℤ) hX hZ π hπ proper
    (rationalChowReindex (show (d : ℤ) + 1 - 1 = d by omega)
      (@firstChernChowOperation ℂ _ X hX (stackFiniteLocallyFree_toEtale B) hB ((d : ℤ) + 1) xPull))
  rw [hPush]
  erw [hyCap]
  rw [LinearMap.lTensor_tmul]
  change (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.ChowGroup.map ℂ P.toBase
      (HodgeAtoms.Chow.ChowGroup.chernCap ℂ N.obj (n := (d : ℤ))
        (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ P.toBase 1
          (TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))))) = _
  rw [hScheme, Int.cast_smul_eq_zsmul, map_zsmul, ht, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

end HodgeAtoms.Stack
