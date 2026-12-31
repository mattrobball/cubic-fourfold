module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bt_units
import HodgeAtoms.Nodes.«def».chow.torus_character_line.dual_scalar_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

/-! # The dual of a character line -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section Point

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

local notation "BG" => quotientSlice G.X (Over.mk (𝟙 S))
local notation "BT" => quotientStackOver G.X (Over.mk (𝟙 S))

/-- A map from the base to the classifying stack that gives the trivial torsor at every point is a
section of the structure map of the classifying stack. -/
theorem trivialTorsorMap_vcomp_toBase (t : StackInGroupoids.Hom (schemeStack S) (BT).X)
    (ht : ∀ (U : Scheme.{u}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison BG).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj BG).map e.hom = eqToHom h) :
    t.vcomp (BT).toBase = Pseudofunctor.StrongTrans.id _ := by
  apply schemeStackHom_eq_of_obj_eq
  intro U x
  let z := (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩
  obtain ⟨e, h, hh⟩ := ht U x
  have hb : ((trivialTorsorFunctor G).obj (Over.mk x)).base = Over.mk x :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) _
  let f : z.val.base ⟶ Over.mk x := e.hom.base ≫ eqToHom hb
  have hf : f.left = eqToHom z.property := by
    change (Over.forget S).map (e.hom.base ≫ eqToHom hb) = _
    rw [Functor.map_comp, eqToHom_map]
    change (totalProj BG).map e.hom ≫ _ = _
    rw [hh, eqToHom_trans]
  have hw := Over.w f
  rw [hf] at hw
  have hz {V : Scheme.{u}} (w : (totalProj BG).Fiber V) :
      eqToHom w.property ≫ SliceExtension.g w = w.val.base.hom := by
    obtain ⟨w, rfl⟩ := w
    exact Category.id_comp _
  change SliceExtension.g z = x
  apply (cancel_epi (eqToHom z.property)).mp
  exact (hz z).trans hw.symm

end Point

variable (k : Type u) [Field k]

/-- The dual of the character line of a character of a torus of rank one is the character line of
the opposite character. Here `t` is any map from the base to the classifying stack that gives the
trivial torsor at every point. -/
theorem torusCharacterLine_dual_carrierIso
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k)))
      (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X)
    (ht : ∀ (U : Scheme.{u}) (x : U ⟶ (Spec (CommRingCat.of k))),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice
          (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅
        (trivialTorsorFunctor (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).map e.hom = eqToHom h)
    (χ : (ULift.{u} (Fin 1)) →₀ ℤ) :
    Nonempty ((stackFiniteLocallyFree_dual
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm χ)).carrier ≅
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm (-χ)).carrier) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, χ = Finsupp.single (⟨0⟩ : (ULift.{u} (Fin 1))) n :=
    ⟨χ ⟨0⟩, Finsupp.ext fun i => by
      obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
      exact Finsupp.single_eq_same.symm⟩
  let L := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm
    (Finsupp.single (⟨0⟩ : (ULift.{u} (Fin 1))) n)
  let N := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm
    (-Finsupp.single (⟨0⟩ : (ULift.{u} (Fin 1))) n)
  have hL := stackFiniteLocallyFree_pullback_rank t (stackFiniteLocallyFree_dual L) 1
    (stackFiniteLocallyFree_dual_rank L 1 (torusCharacterLine_rank _))
  have hN := stackFiniteLocallyFree_pullback_rank t N 1 (torusCharacterLine_rank _)
  let z : (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor.CoGrothendieck :=
    ⟨(Spec (CommRingCat.of k)), show ULift.{u + 1} (Discrete ((Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of k)))) from ⟨⟨𝟙 _⟩⟩⟩
  obtain ⟨e₁⟩ := nonempty_trivial_iso_of_rank_one_spec_field
    ((stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual L)).pullback z) (hL z)
  obtain ⟨e₂⟩ := nonempty_trivial_iso_of_rank_one_spec_field
    ((stackFiniteLocallyFree_pullback t N).pullback z) (hN z)
  obtain ⟨φ⟩ := schemeStack_carrierIso_of_identity
    (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual L))
    (stackFiniteLocallyFree_pullback t N)
    (e₁.symm ≪≫ e₂)
  have : Smooth (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X.hom := splitTorus_smooth 1
  obtain ⟨hs, hu⟩ := trivialTorsorMap_isRepresentableWith
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) t ht
  have hc := bigJFixed_cover_dense (A := quotientStackOver
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X (Over.mk (𝟙 (Spec (CommRingCat.of k))))) t
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))) hs hu
  refine bigJFixed_section_descent (quotientStackOver
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBase t
    (eqToIso (trivialTorsorMap_vcomp_toBase
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) t ht)) hc _ _ φ fun x a ha _ => ?_
  obtain ⟨e, he⟩ := ht x.base x.fiber.down.as
  obtain ⟨u, -, hv⟩ := (bigJFixed_BT_units k ((Pseudofunctor.CoGrothendieck.map t).obj x)
    x.fiber.down.as e he).1 a ha
  refine ⟨((u ^ n)⁻¹).val, bigJFixed_dual_scalar L a ha (u ^ n) (hv n), ?_⟩
  have key : ∀ ψ : ULift.{u} (Fin 1) →₀ ℤ, ψ = Finsupp.single ⟨0⟩ (-n) →
      bigJFixed_scalar_action
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm ψ) a ha
        ((u ^ n)⁻¹).val := by
    rintro _ rfl
    rw [← zpow_neg]
    exact hv (-n)
  exact key _ (Finsupp.single_neg _ _).symm

end HodgeAtoms.Stack
