module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_public.sectionOrderChartData_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order_mul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_pullback_compat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism

/-- Setup bundle for the vertical case: the normalization point maps and the translated
sections on both normalization sources, with their identifications. -/
theorem exists_vertical_setup_sections
    {K : Type u} [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (N : normalizationDatum X Z)
    (g : StackOver.Hom X Y)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (fZ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfZ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fZ)
    (hpointsZ : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      fZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdenseZ : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fZ ⁻¹' A))
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget
        (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback
      (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      fZ hfZ hpointsZ hdenseZ s) 
    (sν : rationalSection ν.source.X (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsν : sν ≠ zeroRationalSection ν.source.X _)
    (sN : rationalSection N.source.X
      (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (rationalSectionPullbackTarget φZ.left (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)))
    (hsN : sN ≠ zeroRationalSection N.source.X _) :
    ∃ (qStack : StackOver.Hom N.source ν.source)
      (hqdef : qStack.left =
        gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
      (qPts : dmFiniteTypeProperStacks.points N.source.X →
        dmFiniteTypeProperStacks.points ν.source.X)
      (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) qPts)
      (hqPtsEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
        qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
            (Pseudofunctor.StrongTrans.vcomp t qStack.left) x)
      (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points ν.source.X),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (qPts ⁻¹' A))
      (fV : dmFiniteTypeProperStacks.points ν.source.X →
        dmFiniteTypeProperStacks.points W.W.toStack)
      (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fV)
      (hfVEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) ν.source.X) (x : T),
        fV (dmFiniteTypeProperStacks.pointOfScheme ν.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t ν.nu.left) x)
      (hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) (fV ⁻¹' A))
      (fW : dmFiniteTypeProperStacks.points N.source.X →
        dmFiniteTypeProperStacks.points Z.W.toStack)
      (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
        (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) fW)
      (hfWEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
        fW (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t N.nu.left) x)
      (hPullW : ∀ A : Set (dmFiniteTypeProperStacks.points Z.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (fW ⁻¹' A))
      (eQ : @Iso (N.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (N.nu.left.vcomp φZ.left)
        (qStack.left.vcomp ν.nu.left)),
    (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        fV hfV hfVEq hPullV s ≠ zeroRationalSection ν.source.X _) ∧
    (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget φZ.left (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
        fW hfW hfWEq hPullW sZ ≠ zeroRationalSection N.source.X _) ∧
    fV ∘ qPts = fZ ∘ fW := by
  classical
  let hWDM := (wholeIntegralClosedSubstack Y W).isDeligneMumford
  let hZDM := (wholeIntegralClosedSubstack X Z).isDeligneMumford
  let PZ := rationalSectionPullbackTarget
    (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) hZDM hWDM F
  let hPZ := isInvertible_rationalSectionPullbackTarget
    (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) hZDM hWDM F hF
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM PZ) :=
    isInvertible_rationalSectionPullbackTarget N.nu.left
      N.sourceWhole.isDeligneMumford hZDM PZ hPZ
  let qStack : StackOver.Hom N.source ν.source :=
    StackOver.Hom.mk' (gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
      (by
        intro T x
        change ν.source.str (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
            (.mk (op T))).toFunctor.obj ((gNorm.left.app (.mk (op T))).toFunctor.obj x)) =
          N.source.str x
        exact (StackOver.Hom.str_app _ T _).trans (StackOver.Hom.str_app _ T _))
  let q : StackInGroupoids.Hom N.source.X ν.source.X := qStack.left
  have hqdef : q = gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :=
    rfl
  obtain ⟨eSquare⟩ := nonempty_iso_nu_comp_comp W Z ν N g φZ gNorm hgNorm hcomm
  have eQ : @Iso (N.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (N.nu.left.vcomp φZ.left)
      (q.vcomp ν.nu.left) := by
    rw [hqdef]
    exact eSquare
  have hpts := coeffQPointsData Z W φZ hZDM hWDM φZ.left rfl fZ hfZ hpointsZ hdenseZ N ν qStack ⟨eQ⟩
  obtain ⟨fV, hfV, hfVEq, hPullV, fW, hfW, hfWEq, hPullW, qPts, hqPts, hqPtsEq, hPullQ,
    hsquare⟩ := hpts
  set sν' := rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
    fV hfV hfVEq hPullV s with hsν'def
  have hsν' : sν' ≠ zeroRationalSection ν.source.X _ :=
    normalization_rationalSectionPullback_ne_zero Y W ν hWDM F fV hfV hfVEq hPullV s hs
  set sN' := rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM PZ
    fW hfW hfWEq hPullW sZ with hsN'def
  have hsN' : sN' ≠ zeroRationalSection N.source.X _ :=
    normalization_rationalSectionPullback_ne_zero X Z N hZDM PZ fW hfW hfWEq hPullW sZ hsZ
  exact ⟨qStack, hqdef, qPts, hqPts, hqPtsEq, hPullQ, fV, hfV, hfVEq, hPullV, fW, hfW, hfWEq, hPullW, eQ, hsν', hsN', hsquare⟩

/-- The chart data needed from `vertical_bridge_charts`: the two charts, the chart
morphism, the nonzero ramification index, and the divisorial order scaling. -/
theorem exists_vertical_charts_data
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) :
    ∃ (cU : sectionOrderChartEtale X Z N E)
      (cV : sectionOrderChartEtale Y W ν D)
      (θ₀ : cU.U ⟶ cV.U) (e : ℕ),
      e ≠ 0 ∧ θ₀ cU.u = cV.u ∧
      Nonempty ((cU.p ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :
          (schemeStack cU.U).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor) ≅
        HodgeAtoms.schemeStackMap θ₀ ≫ cV.p) ∧
      (∀ u : (substackFunctionField Y W)ˣ,
        divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
            (Additive.ofMul (Units.map
              (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
          (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) := by
  obtain ⟨cU, cV, θ₀, e, he, -, -, -, hθ₀u₀, hη, hdiv_order, -, -⟩ :=
    vertical_bridge_charts K hX hY f hf n hn k hk W hW ν Z hZ N hd g hg ψ hψ
      E hE D hD hcont hmin
  exact ⟨cU, cV, θ₀, e, he, hθ₀u₀, hη, hdiv_order⟩

/-- Pulling back a rational section depends on the point map only through its values:
equal point maps give equal pullbacks, whatever the proof arguments. -/
theorem rationalSectionPullback_eq_of_fPts_eq
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {f₁ f₂ : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y}
    (hf : f₁ = f₂)
    (h₁ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) f₁)
    (h₂ : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      f₁ (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (h₃ : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (f₁ ⁻¹' A))
    (s : rationalSection Y F)
    (h₁' : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) f₂)
    (h₂' : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      f₂ (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (h₃' : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (f₂ ⁻¹' A)) :
    rationalSectionPullback φ hX hY F f₁ h₁ h₂ h₃ s =
      rationalSectionPullback φ hX hY F f₂ h₁' h₂' h₃' s := by
  subst hf
  rfl

/-- Calculation step of the vertical case: from the composition identification and the
order scaling along `q`, the section order at `E` is `e` times the order at `D`. -/
theorem sectionOrder_eq_mul_of_step1_calc
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk0 : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent g W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole gNorm ψ)
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (fZhom : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZiso : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          fZhom.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (hφffPull : SubstackFunctionFieldPullback Y X W Z fZhom φff)
    (hφffEq : φff = ((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (fZ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfZ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fZ)
    (hpointsZ : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      fZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdenseZ : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fZ ⁻¹' A))
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget
        (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback
      (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      fZ hfZ hpointsZ hdenseZ s)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (cU : sectionOrderChartEtale X Z N E) (cV : sectionOrderChartEtale Y W ν D)
    (θ₀ : cU.U ⟶ cV.U) (e : ℕ) (he : e ≠ 0) (hθ₀u₀ : θ₀ cU.u = cV.u)
    (hη : Nonempty ((cU.p ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :
        (schemeStack cU.U).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor) ≅
      HodgeAtoms.schemeStackMap θ₀ ≫ cV.p))
    (hdiv_order : ∀ u : (substackFunctionField Y W)ˣ,
      divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map
            (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
        (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) 
    (hWDM : IsDeligneMumford W.W.toStack) (hZDM : IsDeligneMumford Z.W.toStack)
    (sν : rationalSection ν.source.X (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F))
    (hsν : sν ≠ zeroRationalSection ν.source.X _)
    (sN : rationalSection N.source.X
      (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM (rationalSectionPullbackTarget φZ.left hZDM hWDM F)))
    (hsN : sN ≠ zeroRationalSection N.source.X _)
    (qStack : StackOver.Hom N.source ν.source)
    (hqdef : qStack.left =
      gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
    (qPts : dmFiniteTypeProperStacks.points N.source.X →
      dmFiniteTypeProperStacks.points ν.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
          (Pseudofunctor.StrongTrans.vcomp t qStack.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points ν.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (qPts ⁻¹' A))
    (fV : dmFiniteTypeProperStacks.points ν.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fV)
    (hfVEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) ν.source.X) (x : T),
      fV (dmFiniteTypeProperStacks.pointOfScheme ν.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t ν.nu.left) x)
    (hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) (fV ⁻¹' A))
    (hsν' : rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
        fV hfV hfVEq hPullV s ≠ zeroRationalSection ν.source.X _)
    (hsνeq : sν = rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
        fV hfV hfVEq hPullV s)
    (fW : dmFiniteTypeProperStacks.points N.source.X →
      dmFiniteTypeProperStacks.points Z.W.toStack)
    (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) fW)
    (hfWEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
      fW (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t N.nu.left) x)
    (hPullW : ∀ A : Set (dmFiniteTypeProperStacks.points Z.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (fW ⁻¹' A))
    (hsquare : fV ∘ qPts = fZ ∘ fW)
    (hsN' : rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM (rationalSectionPullbackTarget φZ.left hZDM hWDM F)
        fW hfW hfWEq hPullW sZ ≠ zeroRationalSection N.source.X _)
    (hsNeq : sN = rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM (rationalSectionPullbackTarget φZ.left hZDM hWDM F)
        fW hfW hfWEq hPullW sZ)
    (eQ : @Iso (N.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (N.nu.left.vcomp φZ.left)
      (qStack.left.vcomp ν.nu.left)) :
    @sectionOrder _ _ _ _ X Z N _
        (isInvertible_rationalSectionPullbackTarget N.nu.left
          N.sourceWhole.isDeligneMumford hZDM (rationalSectionPullbackTarget φZ.left hZDM hWDM F)
          (isInvertible_rationalSectionPullbackTarget φZ.left hZDM hWDM F hF)) sN hsN E =
      (e : ℤ) * @sectionOrder _ _ _ _ Y W ν _
        (isInvertible_rationalSectionPullbackTarget ν.nu.left
          ν.sourceWhole.isDeligneMumford hWDM F hF) sν hsν D := by
  classical
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf ν.source.X.toSchPseudofunctor) (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) := (isInvertible_rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F hF)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F)) :=
    isInvertible_rationalSectionPullbackTarget N.nu.left
      N.sourceWhole.isDeligneMumford hZDM
          (rationalSectionPullbackTarget φZ.left hZDM hWDM F)
          (isInvertible_rationalSectionPullbackTarget φZ.left hZDM hWDM F hF)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget qStack.left N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F)) :=
    isInvertible_rationalSectionPullbackTarget qStack.left N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) (isInvertible_rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F hF)
  have hsq' : rationalSectionPullback qStack.left N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) qPts hqPts hqPtsEq hPullQ (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F fV hfV hfVEq hPullV s) ≠
      zeroRationalSection N.source.X _ :=
    pullback_ne_zero_of_dense_ambient N.sourceWhole ν.sourceWhole
      N.source_is_whole ν.source_is_whole N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford qStack.left (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F)
      qPts hqPts hqPtsEq hPullQ (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F fV hfV hfVEq hPullV s) hsν'
  have hstep1 : sectionOrder X Z N
        (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F))
        (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F) fW hfW hfWEq hPullW sZ) hsN' E =
      sectionOrder X Z N
        (rationalSectionPullbackTarget qStack.left N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F))
        (rationalSectionPullback qStack.left N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) qPts hqPts hqPtsEq hPullQ (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F fV hfV hfVEq hPullV s)) hsq' E :=
    sectionOrder_comp_pullback_eq W Z hWDM hZDM ν N φZ qStack.left eQ F hF s
      fZ hfZ hpointsZ hdenseZ fV hfV hfVEq hPullV fW hfW hfWEq hPullW
      qPts hqPts hqPtsEq hPullQ hsquare sZ hsZpull hsN' hsq' E
  calc sectionOrder X Z N
        (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F))
        sN hsN E
      = sectionOrder X Z N
        (rationalSectionPullbackTarget N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F))
        (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM
        (rationalSectionPullbackTarget φZ.left hZDM hWDM F) fW hfW hfWEq hPullW sZ) hsN' E := by
        simp only [hsNeq]
    _ = (e : ℤ) * sectionOrder Y W ν (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F fV hfV hfVEq hPullV s) hsν' D := hstep1.trans
        (sectionOrder_pullback_eq_mul k hk0 n W Z hW hd ν N g gNorm hgNorm
          fZhom hfZiso ψ φff hφffPull hφffEq qStack hqdef
          qPts hqPts hqPtsEq hPullQ (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) (isInvertible_rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F hF) (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F fV hfV hfVEq hPullV s) hsν' hsq'
          E hE D hD cU cV θ₀ e he hθ₀u₀ hη hdiv_order)
    _ = (e : ℤ) * sectionOrder Y W ν (rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F) sν hsν D := by
        simp only [hsνeq]
/-- Setup data for the final scaling step: point maps and section identifications. -/
theorem exists_vertical_step1_data
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk0 : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent g W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole gNorm ψ)
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (fZhom : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZiso : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          fZhom.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (hφffPull : SubstackFunctionFieldPullback Y X W Z fZhom φff)
    (hφffEq : φff = ((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (fZ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfZ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fZ)
    (hpointsZ : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      fZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdenseZ : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fZ ⁻¹' A))
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget
        (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback
      (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      fZ hfZ hpointsZ hdenseZ s)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (cU : sectionOrderChartEtale X Z N E) (cV : sectionOrderChartEtale Y W ν D)
    (θ₀ : cU.U ⟶ cV.U) (e : ℕ) (he : e ≠ 0) (hθ₀u₀ : θ₀ cU.u = cV.u)
    (hη : Nonempty ((cU.p ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :
        (schemeStack cU.U).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor) ≅
      HodgeAtoms.schemeStackMap θ₀ ≫ cV.p))
    (hdiv_order : ∀ u : (substackFunctionField Y W)ˣ,
      divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map
            (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
        (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) :
    ∃ (qStack : StackOver.Hom N.source ν.source)
      (hqdef : qStack.left =
        gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
      (qPts : dmFiniteTypeProperStacks.points N.source.X →
        dmFiniteTypeProperStacks.points ν.source.X)
      (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) qPts)
      (hqPtsEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
        qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
            (Pseudofunctor.StrongTrans.vcomp t qStack.left) x)
      (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points ν.source.X),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (qPts ⁻¹' A))
      (fV : dmFiniteTypeProperStacks.points ν.source.X →
        dmFiniteTypeProperStacks.points W.W.toStack)
      (hfV : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fV)
      (hfVEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) ν.source.X) (x : T),
        fV (dmFiniteTypeProperStacks.pointOfScheme ν.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t ν.nu.left) x)
      (hPullV : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) (fV ⁻¹' A))
      (fW : dmFiniteTypeProperStacks.points N.source.X →
        dmFiniteTypeProperStacks.points Z.W.toStack)
      (hfW : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
        (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) fW)
      (hfWEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
        fW (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t N.nu.left) x)
      (hPullW : ∀ A : Set (dmFiniteTypeProperStacks.points Z.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (fW ⁻¹' A))
      (eQ : @Iso (N.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (N.nu.left.vcomp φZ.left)
        (qStack.left.vcomp ν.nu.left)),
    (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        fV hfV hfVEq hPullV s ≠ zeroRationalSection ν.source.X _) ∧
    (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
        fW hfW hfWEq hPullW sZ ≠ zeroRationalSection N.source.X _) ∧
    fV ∘ qPts = fZ ∘ fW ∧
    (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      (points_map_continuous_existsUnique ν.nu.left).choose (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s) = rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        fV hfV hfVEq hPullV s ∧
    (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
      (points_map_continuous_existsUnique N.nu.left).choose (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ) = rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
        fW hfW hfWEq hPullW sZ := by
  classical
  let hWDM := (wholeIntegralClosedSubstack Y W).isDeligneMumford
  let hZDM := (wholeIntegralClosedSubstack X Z).isDeligneMumford
  let PZ := rationalSectionPullbackTarget
    (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) hZDM hWDM F
  let Fν := rationalSectionPullbackTarget ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
  let sν := rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
    (points_map_continuous_existsUnique ν.nu.left).choose
    (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
    (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
    (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
      (points_map_continuous_existsUnique ν.nu.left).choose
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s
  have hsν : sν ≠ zeroRationalSection ν.source.X Fν :=
    normalization_rationalSectionPullback_ne_zero Y W ν hWDM F
      (points_map_continuous_existsUnique ν.nu.left).choose
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s hs
  let sN := rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM PZ
    (points_map_continuous_existsUnique N.nu.left).choose
    (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
    (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
    (fun A hOpen hDense => normalization_points_dense_preimage X Z N
      (points_map_continuous_existsUnique N.nu.left).choose
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ
  have hsN : sN ≠ zeroRationalSection N.source.X _ :=
    normalization_rationalSectionPullback_ne_zero X Z N hZDM PZ
      (points_map_continuous_existsUnique N.nu.left).choose
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ hsZ
  obtain ⟨qStack, hqdef, qPts, hqPts, hqPtsEq, hPullQ, fV, hfV, hfVEq, hPullV, fW, hfW,
    hfWEq, hPullW, eQ, hsν', hsN', hsquare⟩ :=
    exists_vertical_setup_sections W F hF s hs ν Z N g gNorm hgNorm φZ hcomm fZ hfZ
      hpointsZ hdenseZ sZ hsZ hsZpull sν hsν sN hsN
  have hfVeq : (points_map_continuous_existsUnique ν.nu.left).choose = fV :=
    points_map_unique ν.nu.left
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 hfVEq
  have hfWeq : (points_map_continuous_existsUnique N.nu.left).choose = fW :=
    points_map_unique N.nu.left
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 hfWEq
  have hsνeq : sν = rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
      fV hfV hfVEq hPullV s :=
    rationalSectionPullback_eq_of_fPts_eq ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F hfVeq
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense)
      s hfV hfVEq hPullV
  have hsNeq : sN = rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford hZDM PZ
      fW hfW hfWEq hPullW sZ :=
    rationalSectionPullback_eq_of_fPts_eq N.nu.left N.sourceWhole.isDeligneMumford hZDM PZ hfWeq
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense)
      sZ hfW hfWEq hPullW
  exact ⟨qStack, hqdef, qPts, hqPts, hqPtsEq, hPullQ, fV, hfV, hfVEq, hPullV, fW, hfW,
    hfWEq, hPullW, eQ, hsν', hsN', hsquare, hsνeq, hsNeq⟩

/-- Final scaling step for the vertical case: from the composition identification
and the order scaling along `q`, the normalized coefficient at `E` is `e` times that at `D`. -/
theorem sectionOrder_eq_mul_of_step1
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk0 : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent g W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole gNorm ψ)
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (fZhom : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZiso : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          fZhom.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (hφffPull : SubstackFunctionFieldPullback Y X W Z fZhom φff)
    (hφffEq : φff = ((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (fZ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfZ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fZ)
    (hpointsZ : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      fZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdenseZ : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fZ ⁻¹' A))
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget
        (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback
      (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      fZ hfZ hpointsZ hdenseZ s)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (cU : sectionOrderChartEtale X Z N E) (cV : sectionOrderChartEtale Y W ν D)
    (θ₀ : cU.U ⟶ cV.U) (e : ℕ) (he : e ≠ 0) (hθ₀u₀ : θ₀ cU.u = cV.u)
    (hη : Nonempty ((cU.p ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :
        (schemeStack cU.U).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor) ≅
      HodgeAtoms.schemeStackMap θ₀ ≫ cV.p))
    (hdiv_order : ∀ u : (substackFunctionField Y W)ˣ,
      divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map
            (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
        (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) :
    @sectionOrder _ _ _ _ X Z N _
        (isInvertible_rationalSectionPullbackTarget N.nu.left
          N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
          (isInvertible_rationalSectionPullbackTarget
            (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF))
        (rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
      (points_map_continuous_existsUnique N.nu.left).choose
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ)
        (normalization_rationalSectionPullback_ne_zero X Z N (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
      (points_map_continuous_existsUnique N.nu.left).choose
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ hsZ) E =
      (e : ℤ) * @sectionOrder _ _ _ _ Y W ν _
        (isInvertible_rationalSectionPullbackTarget ν.nu.left
          ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
        (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      (points_map_continuous_existsUnique ν.nu.left).choose
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s)
        (normalization_rationalSectionPullback_ne_zero Y W ν (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      (points_map_continuous_existsUnique ν.nu.left).choose
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s hs) D := by
  classical
  have hb := exists_vertical_step1_data K hX hY g hg n hn k hk0 W hW F hF s hs ν Z hZ N hd
    gNorm hgNorm ψ hψ φff fZhom hfZiso hφffPull hφffEq φZ hcomm fZ hfZ hpointsZ hdenseZ
    sZ hsZ hsZpull E hE D hD hcont hmin cU cV θ₀ e he hθ₀u₀ hη hdiv_order
  let qStack := hb.choose
  let hqdef := hb.choose_spec.choose
  let qPts := hb.choose_spec.choose_spec.choose
  let hqPts := hb.choose_spec.choose_spec.choose_spec.choose
  let hqPtsEq := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hPullQ := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let fV := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hfV := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hfVEq := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hPullV := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let fW := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hfW := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hfWEq := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hPullW := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let eQ := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hsν' := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  let hsN' := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let hsquare := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  let hsνeq := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  let hsNeq := hb.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  let sν := rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      (points_map_continuous_existsUnique ν.nu.left).choose (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s
  have hsν : sν ≠ zeroRationalSection ν.source.X _ := normalization_rationalSectionPullback_ne_zero Y W ν (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      (points_map_continuous_existsUnique ν.nu.left).choose (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
        (points_map_continuous_existsUnique ν.nu.left).choose (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s hs
  let sN := rationalSectionPullback N.nu.left N.sourceWhole.isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
      (points_map_continuous_existsUnique N.nu.left).choose (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ
  have hsN : sN ≠ zeroRationalSection N.source.X _ := normalization_rationalSectionPullback_ne_zero X Z N (wholeIntegralClosedSubstack X Z).isDeligneMumford (rationalSectionPullbackTarget (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) (wholeIntegralClosedSubstack X Z).isDeligneMumford (wholeIntegralClosedSubstack Y W).isDeligneMumford F)
      (points_map_continuous_existsUnique N.nu.left).choose (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X Z N
        (points_map_continuous_existsUnique N.nu.left).choose (points_map_continuous_existsUnique N.nu.left).choose_spec.1.1 (points_map_continuous_existsUnique N.nu.left).choose_spec.1.2 A hOpen hDense) sZ hsZ
  exact sectionOrder_eq_mul_of_step1_calc K hX hY g hg n hn k hk0 W hW F hF s hs ν Z hZ N hd
    gNorm hgNorm ψ hψ φff fZhom hfZiso hφffPull hφffEq φZ hcomm fZ hfZ hpointsZ hdenseZ
    sZ hsZ hsZpull E hE D hD hcont hmin cU cV θ₀ e he hθ₀u₀ hη hdiv_order
    (wholeIntegralClosedSubstack Y W).isDeligneMumford (wholeIntegralClosedSubstack X Z).isDeligneMumford sν hsν sN hsN qStack hqdef qPts hqPts hqPtsEq hPullQ fV hfV hfVEq hPullV
    hsν' hsνeq fW hfW hfWEq hPullW hsquare hsN' hsNeq eQ


/-- In the vertical case of `0 ≤ k` (`E` dominates `D` via `gNorm`), there is a nonzero
ramification index `e : ℕ` scaling both the divisorial order and the normalized
section-divisor coefficient: `div_E(s_Z) = e * div_D(s)`. -/
theorem oz_eq_mul_ow_of_vertical
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk0 : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent g W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole gNorm ψ)
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (fZhom : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZiso : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          fZhom.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (hφffPull : SubstackFunctionFieldPullback Y X W Z fZhom φff)
    (hφffEq : φff = ((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (fZ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfZ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fZ)
    (hpointsZ : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      fZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdenseZ : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fZ ⁻¹' A))
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget
        (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback
      (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      fZ hfZ hpointsZ hdenseZ s)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) :
    ∃ e : ℕ, e ≠ 0 ∧
      (∀ u : (substackFunctionField Y W)ˣ,
        divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map
            (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
        (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) ∧
      firstChernNormalizedDivisor X Z
          (wholeIntegralClosedSubstack X Z).isDeligneMumford
          (let PZ := rationalSectionPullbackTarget
            (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
            (wholeIntegralClosedSubstack X Z).isDeligneMumford
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F; PZ)
          (isInvertible_rationalSectionPullbackTarget
            (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left)
            (wholeIntegralClosedSubstack X Z).isDeligneMumford
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
          sZ hsZ N (k + (n : ℤ)) ⟨E, by simpa [show 0 ≤ k + (n : ℤ) by omega] using hE, by omega⟩ =
        (e : ℤ) * firstChernNormalizedDivisor Y W
          (wholeIntegralClosedSubstack Y W).isDeligneMumford
          F hF s hs ν k ⟨D, by simpa [hk0] using hD, hk0⟩ := by
  classical
  obtain ⟨cU, cV, θ₀, e, he, hθ₀u₀, hη, hdiv_order⟩ :=
    exists_vertical_charts_data K hX hY g hg n hn k hk0 W hW ν Z hZ N hd gNorm hgNorm ψ hψ
      E hE D hD hcont hmin
  refine ⟨e, he, hdiv_order, ?_⟩
  have : IsIntegral cU.U := cU.hIntegral
  have : IsLocallyNoetherian cU.U := cU.hLocallyNoetherian
  have : IsIntegral cV.U := cV.hIntegral
  have : IsLocallyNoetherian cV.U := cV.hLocallyNoetherian
  let hWDM := (wholeIntegralClosedSubstack Y W).isDeligneMumford
  let hZDM := (wholeIntegralClosedSubstack X Z).isDeligneMumford
  let PZ := rationalSectionPullbackTarget
    (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) hZDM hWDM F
  let hPZ := isInvertible_rationalSectionPullbackTarget
    (show StackInGroupoids.Hom Z.W.toStack W.W.toStack from φZ.left) hZDM hWDM F hF
  refine (coeff_firstChernNormalizedDivisor X Z hZDM PZ hPZ sZ hsZ N (k + (n : ℤ))
    ⟨E, by simpa [show 0 ≤ k + (n : ℤ) by omega] using hE, by omega⟩).trans ?_
  refine Eq.trans ?_ (congrArg (fun q : ℚ => (e : ℤ) * q)
    (coeff_firstChernNormalizedDivisor Y W hWDM F hF s hs ν k
      ⟨D, by simpa [hk0] using hD, hk0⟩)).symm
  exact (congrArg (Int.cast : ℤ → ℚ) (sectionOrder_eq_mul_of_step1 K hX hY g hg n hn k hk0 W hW F hF s hs ν Z hZ N hd
    gNorm hgNorm ψ hψ φff fZhom hfZiso hφffPull hφffEq φZ hcomm fZ hfZ hpointsZ hdenseZ
    sZ hsZ hsZpull E hE D hD hcont hmin cU cV θ₀ e he hθ₀u₀ hη hdiv_order)).trans (Int.cast_mul _ _)

end

end HodgeAtoms.Stack
