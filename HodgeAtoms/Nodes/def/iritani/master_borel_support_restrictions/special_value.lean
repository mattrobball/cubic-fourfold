module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.def.analytic_line_linearization
public import HodgeAtoms.Nodes.def.topological_line_bundle_on_points
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_sigma
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_divisor
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_chern
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_geometry
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_normal_function
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.transverse_weight_one
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_one_total
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.dual_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- **Value at one for the special component.** For the degeneration data of the support charts,
the Borel pullback along the inclusion of `X̃` of the finite Borel complex Gysin pushforward of
`1` along that inclusion is `λ - [D]`: the equivariant Euler class of the normal line
`O(-D)` of `X̃`, on which the torus acts with weight `1`. -/
theorem finiteBorelComplexGysin_special_pullback_one_eq_lambda_sub
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let smooth := H.choose_spec.choose_spec.choose_spec.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hXt := smooth.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    let hW := smooth.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    let D : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ :=
      DirectSum.of _ 2 (masterExceptionalDivisorClass X I g)
    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special)
        (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
          (iF := g.special) (by simp))
        (finiteBorelComplexGysin (d + r) (d + r + 1) (by omega)
          (Point.continuousMap g.special)
          (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
            (iF := g.special) (by simp)) hXt hW 1) =
      borelLambda (ComplexPoint Bl[X,I]) ℂ -
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl) D := by
  dsimp only
  let W := W[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hXt := hCharts.2.1
  have hW := hCharts.2.2.2
  have hsmX : SmoothOfRelativeDimension (d + r) X.hom := smooth.choose
  have hsmXt : SmoothOfRelativeDimension (d + r) (I.blowUpπ ≫ X.hom) := smooth.choose_spec.choose
  have hsmW : SmoothOfRelativeDimension (d + r + 1) W[X,I].hom :=
    smooth.choose_spec.choose_spec.choose_spec.choose
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  let actWbl : ModObj (Grp.X T) Wbl[X,I] :=
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) α
  letI := actWbl
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Wbl[X,I]
  have hwbl : SmoothOfRelativeDimension (d + r + 1) Wbl[X,I].hom := by
    have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r + 1)) :=
      hloc.toRespects
    have h1 : α.inv.left ≫ W[X,I].hom = Wbl[X,I].hom := Over.w α.inv
    rw [← h1]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (d + r + 1)) α.inv.left W[X,I].hom).2 hsmW
  letI := hwbl
  have : Smooth (I.blowUpπ ≫ X.hom) :=
    SmoothOfRelativeDimension.smooth (d + r) (I.blowUpπ ≫ X.hom)
  -- the inclusion of `X̃` in the blowup model, and its equivariance
  let j : Bl[X,I] ⟶ Wbl[X,I] := g.special ≫ α.hom
  have hiota : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • y) = t • Point.continuousMap g.special y :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)
  have hα : ∀ (t : ℂˣ) (y : ComplexPoint W[X,I]),
      Point.continuousMap α.hom (t • y) = t • Point.continuousMap α.hom y := by
    intro t y
    show (t • y) ≫ α.hom = lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ α.hom) ≫
      ((𝟙 (Grp.X T) ⊗ₘ α.inv) ≫ g.action.smul ≫ α.hom)
    have h' : (t • y) = lift (ClosedPointAction.pointsEquiv.symm t) y ≫ g.action.smul := rfl
    rw [h', lift_map_assoc, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hcomp : ∀ y : ComplexPoint Bl[X,I], Point.continuousMap j y =
      Point.continuousMap α.hom (Point.continuousMap g.special y) := by
    intro y
    show Point.map j y = Point.map α.hom (Point.map g.special y)
    rw [show j = g.special ≫ α.hom from rfl, Point.map_comp_apply]
  have hj : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]),
      Point.continuousMap j (t • y) = t • Point.continuousMap j y := by
    intro t y
    rw [hcomp, hcomp, hiota, hα]
  letI actXt : ModObj (Grp.X T) Bl[X,I] := ModObj.trivialAction (Grp.X T) Bl[X,I]
  obtain ⟨-, -, ⟨hcl, hmodsp, -⟩⟩ := seidelMasterFixedNormalData X I r hr hcodim g
  have hjmod : IsModHom (Grp.X T) j := by
    constructor
    show (ModObj.smul (M := Grp.X T) (X := Bl[X,I])) ≫ j =
      ((Grp.X T) ◁ j) ≫ (ModObj.smul (M := Grp.X T) (X := Wbl[X,I]))
    have hspeq := hmodsp.smul_hom
    calc (ModObj.smul (M := Grp.X T) (X := Bl[X,I])) ≫ j
        = ((ModObj.smul (M := Grp.X T) (X := Bl[X,I])) ≫ g.special) ≫ α.hom := by
          rw [Category.assoc]
      _ = ((Grp.X T) ◁ g.special) ≫ g.action.smul ≫ α.hom := by
          rw [hspeq, Category.assoc]
          rfl
      _ = ((Grp.X T) ◁ j) ≫ (ModObj.smul (M := Grp.X T) (X := Wbl[X,I])) := by
          simp only [j, actWbl, ModObj.ofIso_smul, Iso.refl_hom, whiskerLeft_id,
            Category.id_comp]
          simp [MonoidalLeftActionStruct.actionHom, whiskerLeft_comp, Iso.hom_inv_id]
  have : IsClosedImmersion j.left := by
    have := hcl
    show IsClosedImmersion (g.special ≫ α.hom).left
    rw [Over.comp_left]
    infer_instance
  have : Flat (Grp.X T).hom := AlgebraicGeometry.flat_of_field _
  letI : ModObj (Grp.X T) (Over.mk Wbl[X,I].hom) := actWbl
  have hinv : j.left.ker.comap (ModObj.smul (M := Grp.X T) (X := Over.mk Wbl[X,I].hom)).left =
      j.left.ker.comap (snd (Grp.X T) (Over.mk Wbl[X,I].hom)).left := by
    have := hjmod
    exact ker_comap_smul_eq_comap_snd (G := Grp.X T) j
  -- the image of `X̃` is an invariant Cartier divisor
  obtain ⟨e, he_fac, hsub⟩ := exists_iso_ker_subscheme_of_isClosedImmersion j (d + r)
  obtain ⟨hI, hclass⟩ := masterSpecial_lineBundleClass_pullback X I g (d + r)
  have : Smooth Wbl[X,I].hom := SmoothOfRelativeDimension.smooth (d + r + 1) Wbl[X,I].hom
  have : IsLocallyNoetherian Wbl[X,I].left :=
    LocallyOfFiniteType.isLocallyNoetherian Wbl[X,I].hom
  letI : SmoothOfRelativeDimension (d + r + 1) (Over.mk Wbl[X,I].hom).hom := hwbl
  letI : SmoothOfRelativeDimension (d + r)
      (j.left.ker.subschemeι ≫ (Over.mk Wbl[X,I].hom).hom) := hsub
  have hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.continuousMap g.special) := by
    have := hcl
    exact closedImmersion_complexPoint_isSmoothEmbedding g.special (d + r + 1) (d + r)
  obtain ⟨linD', A, σ, hinvσ, hzeroσ, hcoordσ⟩ :=
    exists_invariant_section_of_invariant_cartier Wbl[X,I].hom (d + r) actWbl j.left.ker hI hinv
  have hbridge := infinity_bridge_of_sigma actWbl g.special hiota α hα j hj rfl
    j.left.ker e he_fac hXt hW hfemb hI hinv linD' A σ hinvσ hzeroσ hcoordσ
  refine hbridge.trans ?_
  -- restrict the line bundle to `X̃`
  let core := topologicalLineBundleOnPoints (Over.mk Wbl[X,I].hom) hI.toInvertibleSheaf.dual.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible hI.toInvertibleSheaf.dual.obj)
  letI (x : ComplexPoint Bl[X,I]) :
      AddCommGroup (((⇑(Point.continuousMap j)) *ᵖ core.Fiber) x) :=
    inferInstanceAs (AddCommGroup (core.Fiber (Point.continuousMap j x)))
  obtain ⟨ρP, hHEq, hP1, hPm, hPc⟩ := equivariantPullbackAction (Point.continuousMap j) hj
    core.Fiber A.lift A.lift_one A.lift_mul A.lift_continuous
  have hrestr := borelAssociatedPullbackEuler (Point.continuousMap j) hj
    core.Fiber A.lift A.lift_one A.lift_mul A.lift_continuous ρP hHEq hP1 hPm hPc
  refine (congrArg (DirectSum.of
    (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2)
      hrestr).trans ?_
  -- the torus acts on the normal line with weight one
  obtain ⟨hpc, V, hV, hVsupp⟩ := blowUp_complexPoint_pathConnected_and_dense X I
    (support_ne_top_of_codim I r hr hcodim)
  obtain ⟨w, U, hU, hjU, hw, hw0, hwd, hwt, hm⟩ :=
    exists_masterSpecial_normal_function X I g (d + r + 1)
  have hjemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.map j : ComplexPoint Bl[X,I] → ComplexPoint Wbl[X,I]) :=
    closedImmersion_complexPoint_isSmoothEmbedding j (d + r + 1) (d + r)
  have hweight := equivariant_fibre_weight_one_of_transverse_zero (n := d + r)
    (X := ComplexPoint Bl[X,I]) (Y := ComplexPoint Wbl[X,I]) (Point.map j)
    (fun _ => (complexPoint_map_contMDiff Bl[X,I] Wbl[X,I] j (d + r)
      (d + r + 1)).mdifferentiableAt (by simp))
    (fun x => hjemb.isImmersion.mfderiv_injective (by simp) x)
    (Point.continuousMap j).continuous
    (fun t x => (hj t x).symm)
    V hV core.Fiber A.lift A.lift_continuous σ hcoordσ
    (fun x => (hzeroσ _).2 ((infinity_zero_set_iff j.left.ker j e he_fac _).2 ⟨x, rfl⟩))
    hinvσ w U hU hjU hw hw0 (fun x hx => hwd x (hVsupp x hx)) hm hwt
  have hρP : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I])
      (v : ((⇑(Point.continuousMap j)) *ᵖ core.Fiber) x), HEq (ρP t x v) ((t : ℂ) • v) :=
    fun t x v => (hHEq t x v).trans (TotalSpace.mk.inj (hweight t x v)).2
  have := hpc
  refine (of_equivariantFirstChernClass_weight_one (Y := ComplexPoint Bl[X,I])
    (fun _ _ => rfl) _ ρP hρP hP1 hPm hPc).trans ?_
  -- identify the ordinary Chern class with the exceptional divisor
  have he : Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj
      hI.toInvertibleSheaf.dual ≅ g.ordinaryCartier.toInvertibleSheaf) := by
    have h : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j.left).obj
          hI.toInvertibleSheaf.dual) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv, hclass, inv_inv]
    obtain ⟨i⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.1 h
    exact ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).isoMk i⟩
  obtain ⟨he⟩ := he
  have hE := eulerClass_pullback_lineBundle_eq_algebraicFirstChern j hI.toInvertibleSheaf.dual
    g.ordinaryCartier.toInvertibleSheaf he
  refine (congrArg (fun z => DirectSum.of
    (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) 2) 2).hom (-z)) +
    borelLambda (ComplexPoint Bl[X,I]) ℂ) hE).trans ?_
  have hD : masterExceptionalDivisorClass X I g =
      algebraicLineBundleComplexFirstChern Bl[X,I] g.ordinaryCartier.toInvertibleSheaf := by
    have : SmoothOfRelativeDimension (d + r) Bl[X,I].hom := hsmXt
    letI : IsProjective Bl[X,I].hom := (blowup_projectivity (X := X) I).2
    have : T2Space (ComplexPoint Bl[X,I]) := IsProjective.complexPoint_t2Space (X := Bl[X,I])
    have : CompactSpace (ComplexPoint Bl[X,I]) :=
      IsProjective.complexPoint_compactSpace (X := Bl[X,I])
    have : SecondCountableTopology (ComplexPoint Bl[X,I]) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin (d + r) → ℂ) _
    rw [masterExceptionalDivisorClass_eq,
      algebraicLineBundleComplexFirstChern_dual_of_iso Bl[X,I] (d + r)
        g.ordinaryCartier.toInvertibleSheaf g.ordinaryCartier.toInvertibleSheaf (Iso.refl _),
      neg_neg]
  rw [hD]
  refine Eq.trans ?_ (congrArg (fun z => borelLambda (ComplexPoint Bl[X,I]) ℂ - z)
    (ordinaryToBorelCohomology_apply_of (ComplexPoint Bl[X,I]) (fun _ _ => rfl) 2
      (algebraicLineBundleComplexFirstChern Bl[X,I]
        g.ordinaryCartier.toInvertibleSheaf)).symm)
  refine Eq.trans ?_ (sub_eq_neg_add _ _).symm
  refine congrArg (· + borelLambda (ComplexPoint Bl[X,I]) ℂ) ?_
  refine (congrArg (DirectSum.of
    (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2)
      (map_neg _ _)).trans ?_
  exact map_neg (DirectSum.of
    (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2) _

end HodgeAtoms
