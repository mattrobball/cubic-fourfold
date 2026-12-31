module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_product
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.scheme_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import TauCeti.CategoryTheory.IrreducibleMorphism

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square

public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

-- Allow the two presentations of a represented scheme to compare at
-- instance transparency inside the final diagram.
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme



/-- Simultaneously changing the source and the algebraic stack base by étale
maps preserves the cotangent complex, without a cartesian hypothesis. -/
theorem verticalEtaleDescent
    {Y T : StackInGroupoids.{u}} {B U : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hB : IsAlgebraicStack B) (hU : IsAlgebraicStack U)
    (p : Y.toSchPseudofunctor ⟶ St B) (p' : T.toSchPseudofunctor ⟶ St U)
    (t : T.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (i : St U ⟶ St B)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hi : IsRepresentableWith (HoldsViaSome @Etale) i)
    (e : t ≫ p ≅ p' ≫ i)
    (P : RelativeDmCotangentPresentation p) (Q : RelativeDmCotangentPresentation (t ≫ p))
    (P' : RelativeDmCotangentPresentation p') :
    IsIso (RelativeDmCotangentDescent hY hT hB hU p p' t i e P P').val := by
  let a := (λ_ p) ≪≫ (ρ_ p).symm
  let b := (ρ_ (t ≫ p)).symm
  let c := (λ_ (t ≫ p)) ≪≫ e
  have ha := relativeDmCotangentIdentityDescent_isIso hY hB p P P
  have hb := relativeDmCotangent_etale_isIso hY hT hB p t ht P Q
  have hc := relativeDmCotangent_etaleBase_isIso hT hB hU (t ≫ p) p' i c hi Q P'
  have eq := relativeDmCotangentDescent_comp_eq_comp hY hY hT hT hB hB hB hU
    (e₁ := a) (e₁' := e) (e₂ := b) (e₂' := c)
    (ρ_ t ≪≫ (λ_ t).symm) (Iso.refl _) (by
      apply Iso.ext
      dsimp only [a, b, c]
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
      bicategory) P P Q P'
  have aux {C : Type (u + 2)} [Category.{u + 1} C] {J K L M N O Q : C}
      {a : J ⟶ K} {c : K ⟶ L} {d : L ⟶ M} {i : J ⟶ N} {j : N ⟶ O}
      {w : O ⟶ Q} {z : Q ⟶ M} (h : a ≫ c ≫ d = i ≫ j ≫ w ≫ z)
      [IsIso a] [IsIso c] [IsIso i] [IsIso j] [IsIso w] [IsIso z] : IsIso d := by
    have : IsIso (a ≫ c ≫ d) := by rw [h]; infer_instance
    have : IsIso (c ≫ d) := IsIso.of_isIso_comp_left a _
    exact IsIso.of_isIso_comp_left c d
  exact @aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq
    (Iso.isIso_hom ((dmDerivedPullbackCompIso (𝟙 Y.toSchPseudofunctor) t hY hY hT).app _))
    (@Functor.map_isIso _ _ _ _ _ _ _ _ ha)
    (Iso.isIso_hom ((dmEtaleDerivedTwoMorphism hY hT (ρ_ t ≪≫ (λ_ t).symm)).app _))
    (Iso.isIso_hom ((dmDerivedPullbackCompIso t (𝟙 T.toSchPseudofunctor) hY hT hT).app _))
    (@Functor.map_isIso _ _ _ _ _ _ _ _ hb) hc

attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false in
/-- Relative stable-map obstruction theories are compatible when the parameter stacks and prestable bases change by representable étale maps, the universal curve square is cartesian and the evaluation maps agree. -/
theorem StableMapRelativePOTData.isBaseChangeCompatible_of_etale
    {S : Scheme.{0}} (Y : Over S) [hSmooth : Smooth Y.hom] (dim₁ dim₂ : ℤ)
    (moduli₁ moduli₂ : StackOver S)
    (sM : StackInGroupoids.Hom moduli₂.X (schemeStack (Spec (CommRingCat.of ℂ))))
    {B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom moduli₁.X B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ moduli₁.X) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom moduli₂.X B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ moduli₂.X) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    {isTarget₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U₁ (schemeStack Y.left) → Prop}
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S) →
      StackInGroupoids.Hom U₂ (schemeStack Y.left) → Prop}
    (D₁ : StableMapRelativePOTData (U := U₁) Y.hom dim₁ moduli₁ p₁ q₁ π₁ ρ₁ e₁ isTarget₁)
    (D₂ : StableMapRelativePOTData (U := U₂) Y.hom dim₂ moduli₂ p₂ q₂ π₂ ρ₂ e₂ isTarget₂)
    (τ : StackInGroupoids.Hom moduli₂.X moduli₁.X) (hτ : IsRepresentableWith (HoldsViaSome @Etale) τ)
    (θ : StackInGroupoids.Hom U₂ U₁) (hθ : IsRepresentableWith (HoldsViaSome @Etale) θ)
    (i : StackInGroupoids.Hom B₂ B₁) (hi : IsRepresentableWith (HoldsViaSome @Etale) i)
    (iC : StackInGroupoids.Hom C₂ C₁) (hiC : IsRepresentableWith (HoldsViaSome @Etale) iC)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(moduli₂.X, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hh : Nonempty (Cell(C₂, schemeStack S; iC ≫ D₁.h, D₂.h)))
    (eTarget : Cell(U₂, schemeStack Y.left; θ ≫ D₁.F, D₂.F))
    (hU₂compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₂))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology moduli₂.X))
    (hU₂diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₂)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal moduli₂.X)
    (hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) moduli₂.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres₂ : HasPrestableGeometricFibres π₂) :
    D₁.pot.IsBaseChangeCompatible D₂.pot τ i c := by
  let hM₁ := D₁.hM
  let hM₂ := D₂.hM
  let hB₁ := D₁.hB
  let hB₂ := D₂.hB
  let hC₁ := D₁.hC
  let hC₂ := D₂.hC
  let hU₁ := D₁.hU
  let hU₂ := D₂.hU
  let hY : IsDeligneMumford (schemeStack Y.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y.left)
  let hB₀ : IsDeligneMumford (schemeStack S) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
  obtain ⟨hh⟩ := hh
  refine StableMapRelativePOTData.isBaseChangeCompatible_of_differential Y Y dim₁ dim₂
    moduli₁ moduli₂ sM p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ D₁ D₂ τ θ i iC sq c eC eρ hpt
    hU₂compact hMcompact hU₂diagonal hMdiagonal hscheme₂ hfibres₂ ?_ ?_ ?_
  · exact verticalEtaleDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i hτ hi c _
      (RelativeDmCotangentPresentation.ofSmoothAtlas hM₂ hB₁ D₁.a) _
  · exact verticalEtaleDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC hθ hiC eρ _
      (RelativeDmCotangentPresentation.ofSmoothAtlas hU₂ hC₁ D₁.a') _
  · exact smoothTargetRelativeDifferential_square_iso Y.hom hY hB₀ D₁.aS D₂.aS
      hU₁ hU₂ hC₁ hC₂ ρ₁ D₁.hρ ρ₂ D₂.hρ D₁.a' D₂.a' D₁.h D₂.h D₁.F D₂.F D₁.eF D₂.eF
      θ iC eρ hh eTarget

end HodgeAtoms.Stack
