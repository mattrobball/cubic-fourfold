module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.rotated_obstruction
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

open Pretriangulated Limits


open TauCeti.AlgebraicGeometry.Spaces

/-- If the image of a morphism admits a section, so does the image after
tensoring its source and target by a common object. -/
theorem isSplitEpi_map_whiskerRight {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal]
    {A B : C} (f : A ⟶ B) (H : C) (hf : IsSplitEpi (L.map f)) :
    IsSplitEpi (L.map (f ▷ H)) := by
  have : IsSplitEpi (L.map f ▷ L.obj H) :=
    inferInstanceAs (IsSplitEpi ((tensorRight (L.obj H)).map (L.map f)))
  rw [Functor.Monoidal.map_whiskerRight]
  infer_instance

/-- A section after derived restriction also gives a section for the
coefficient morphism tensored by the dualizing complex. -/
theorem isSplitEpi_dmStackDerivedPullback_whiskerRight
    {U P : StackInGroupoids.{0}} (p : StackInGroupoids.Hom P U)
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    {A B : D[U]} (f : A ⟶ B) (H : D[U])
    (hf : IsSplitEpi ((dmStackDerivedPullback p hU hP).map f)) :
    IsSplitEpi ((dmStackDerivedPullback p hU hP).map (f ▷ H)) := by
  let φ := inducedEtaleRingedToposMorphism p hU hP
  let G := ringedToposTotalLeftPullback (Ret[U]) (Ret[P]) φ
  let : G.Braided := pullback_symmetric_monoidal (Ret[U]) (Ret[P]) φ
  exact isSplitEpi_map_whiskerRight G f H hf

/-- Integrate a coefficient triangle on the universal curve. Splitting
the coefficient map over an étale cover of the moduli stack forces the
connecting map on degree minus one homology to vanish. -/
theorem relativeObstructionTriangle_of_chart_split
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A B H J : D[U]) (K : D[M])
    (f : A ⟶ B) (g : B ⟶ J) (h : J ⟶ A⟦(1 : ℤ)⟧)
    (ht : Triangle.mk f g h ∈ distTriang (D[U]))
    (c : (dmStackDerivedPullback π hM hU).obj (K⟦(1 : ℤ)⟧) ⟶ J) [IsIso c]
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M]) [IsIso trace]
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (K⟦(1 : ℤ)⟧))]
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hp : IsProperStack π)
    (hf : IsRepresentableWith (HoldsViaSome @Flat) π)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π)
    (hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    (ha : ∃ n : ℤ, (A ⊗ H).IsLE n)
    (hqa : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj (A ⊗ H)).IsQuasicoherent)
    (hb : ∃ n : ℤ, (B ⊗ H).IsLE n)
    (hqb : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj (B ⊗ H)).IsQuasicoherent)
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) M)
    (htC : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology M.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, htC i⟩))
    (ct : ∀ i, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T i))))
    (dt : ∀ i, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T i)))
    (hsplit : ∀ i (hP : IsDeligneMumford (twoFibreProductStack π (t i))),
      let p := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π (t i)
      IsSplitEpi ((dmStackDerivedPullback p hU hP).map f)) :
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∃ (a : K ⟶ R.obj (A ⊗ H)) (w : R.obj (B ⊗ H) ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (C := D[M]) a (R.map (f ▷ H)) w ∈ distTriang (D[M]) ∧
        (DerivedCategory.homologyFunctor _ (-1)).map w = 0 ∧
        (∀ k, (dmStackDerivedPullback (t k) hM
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))).map w = 0) := by
  intro R
  obtain ⟨a, tr⟩ := relativeObstructionTriangle_of_rotated π hU hM A B H J K f g h ht c trace
  refine ⟨a, _, tr, ?_⟩
  let L := DerivedCategory.homologyFunctor (DifferentialStackModules M) (-1)
  have hs : ∀ i (hP : IsDeligneMumford (twoFibreProductStack π (t i))),
      let p := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π (t i)
      IsSplitEpi ((dmStackDerivedPullback p hU hP).map (f ▷ H)) :=
    fun i hP => @isSplitEpi_dmStackDerivedPullback_whiskerRight U
      (twoFibreProductStack π (t i)) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π (t i))
      hU hP A B f H (hsplit i hP)
  have he := epi_homology_directImage_of_chart_split π hU hM cx cs dx ds hp hf hfp hsch
    (f ▷ H) ha hqa hb hqb T t htC hcov ct dt hs (-1)
  have vanish {C D : Type 2} [Category.{1} C] [Category.{1} D] [Limits.HasZeroMorphisms C]
      [Limits.HasZeroMorphisms D] (G : C ⥤ D) [G.PreservesZeroMorphisms]
      {A B E : C} {v : A ⟶ B} {w : B ⟶ E} (he : Epi (G.map v)) (hz : v ≫ w = 0) :
      G.map w = 0 := by
    apply (cancel_epi (G.map v)).mp
    rw [← G.map_comp, hz, G.map_zero, comp_zero]
  have aM : ∀ n : ℤ, (shiftFunctor (D[M]) n).Additive := fun n => by infer_instance
  refine ⟨vanish L he (comp_distTriang_mor_zero₂₃ _ tr), fun k => ?_⟩
  have hsp := isSplitEpi_directImage_of_chart_split π hU hM cx cs dx ds hp hf hfp hsch
    (f ▷ H) ha hqa hb hqb (t k) (htC k) (ct k) (dt k) (hs k)
  have aT : ∀ n : ℤ, (shiftFunctor (D[schemeStack (T k)]) n).Additive := fun n => by infer_instance
  have hz : (dmStackDerivedPullback (t k) hM
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))).PreservesZeroMorphisms := by
    obtain ⟨⟨_, _⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE (t k) hM
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))
    infer_instance
  exact vanish _ (@IsSplitEpi.epi _ _ _ _ _ hsp) (comp_distTriang_mor_zero₂₃ _ tr)

end HodgeAtoms.Stack
