module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- A representable étale map of stacks is flat. -/
theorem isRepresentableWith_flat_of_etaleMap {F G : SchPseudofunctor.{0}} {f : F.StrongTrans G}
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) f := by
  obtain ⟨h1, h2, h3⟩ := (isRepresentableWith_iff f).mp hf
  refine (isRepresentableWith_iff f).mpr ⟨h1, h2, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := h3 T t
  obtain ⟨π, h⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨π, ?_⟩⟩
  have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := h
  exact inferInstanceAs (AlgebraicGeometry.Flat (yoneda.preimage (π.a ≫ R.toBase)))

/-- Along a representable flat map, a morphism of complexes that becomes surjective on pulled back
cohomology sheaves is surjective on the cohomology sheaves of the pulled back complexes. -/
theorem epi_homology_derivedPullback {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (p : StackInGroupoids.Hom Y X)
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    {M N : DerivedCategory (DifferentialStackModules X)} (f : M ⟶ N) (i : ℤ)
    (h : Epi ((dmModulePullback p hX hY).map (Hcoh(X,i).map f))) :
    Epi (Hcoh(Y,i).map ((dmStackDerivedPullback p hX hY).map f)) := by
  obtain ⟨e, -⟩ := HodgeAtoms.actionFlatHomologyIso hX hY p hp i
  have n := e.hom.naturality f
  have h1 : Epi ((Hcoh(X,i) ⋙ dmModulePullback p hX hY).map f ≫ e.hom.app N) := epi_comp' h inferInstance
  rw [n] at h1
  exact @epi_of_epi _ _ _ _ _ (e.hom.app M) _ h1

/-- Let `a` be an arrow from the complex of an obstruction theory `E` to the cotangent complex, and `j` a
representable étale map. If the pullback of `a` is invertible on `H⁰` and surjective on `H⁻¹`, it is the arrow
of an obstruction theory for the restricted map, with the same ranks. -/
theorem exists_pulledTheory {Z U C : StackOver S} {d : ℤ} {r₁ r₀ : ℕ}
    (hZ : IsSeparatedDMFiniteType Z) (hU : IsSeparatedDMFiniteType U)
    (hC : SmoothAlgebraicStackOfDimension C d)
    (P : StackOver.Hom Z C) (E : RelativePerfectObstructionTheory (X := Z.X) (Y := C.X) P.left hZ.1 hC.1)
    (ranks : E.HasRanks r₁ r₀) (j : StackOver.Hom U Z)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j.left)
    (a : (DerivedCategory.Q.obj E.resolution :
      DerivedCategory (DifferentialStackModules Z.X)) ⟶ E.presentation.cotangentObject hZ.1 hC.1)
    (h0 : IsIso (Hcoh(U.X,0).map ((dmStackDerivedPullback j.left hZ.1 hU.1).map a)))
    (h1 : Epi (Hcoh(U.X,-1).map ((dmStackDerivedPullback j.left hZ.1 hU.1).map a))) :
    let q : StackOver.Hom U C := @CategoryStruct.comp _ _ U.toOver Z.toOver C.toOver j P
    let e : (j.left ≫ P.left : U.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
        q.left ≫ (𝟙 C.X : StackInGroupoids.Hom C.X C.X) :=
      (Bicategory.rightUnitor (a := U.X.toSchPseudofunctor)
        (b := C.X.toSchPseudofunctor) (j.left.vcomp P.left)).symm
    ∃ (G : RelativePerfectObstructionTheory (X := U.X) (Y := C.X) q.left hU.1 hC.1)
      (κ : (dmStackDerivedPullback j.left hZ.1 hU.1).obj (DerivedCategory.Q.obj E.resolution) ≅
        DerivedCategory.Q.obj G.resolution),
      G.HasRanks r₁ r₀ ∧
      κ.hom ≫ G.morphism = (dmStackDerivedPullback j.left hZ.1 hU.1).map a ≫
        (RelativeDmCotangentDescent hZ.1 hU.1 hC.1 hC.1 P.left q.left j.left
          (𝟙 C.X : StackInGroupoids.Hom C.X C.X) e E.presentation G.presentation).val := by
  intro q e
  obtain ⟨R', hGE, hLE, hfl₁, hfl₀, -, comparison, -, hranks⟩ :=
    RelativePerfectObstructionTheory.exists_pulledBackResolution_termwise (hX' := hU.1) E j.left
  let presU : RelativeDmCotangentPresentation q.left :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU.1 hC.1 E.presentation.base
  have hD : IsIso (RelativeDmCotangentDescent hZ.1 hU.1 hC.1 hC.1 P.left q.left j.left
      (𝟙 C.X : StackInGroupoids.Hom C.X C.X) e E.presentation presU).val :=
    relativeDmCotangent_etale_isIso hZ.1 hU.1 hC.1 P.left j.left hj E.presentation presU
  refine ⟨{ presentation := presU
            resolution := R'
            boundedBelow := hGE
            boundedAbove := hLE
            finiteLocallyFreeMinusOne := hfl₁
            finiteLocallyFreeZero := hfl₀
            morphism := comparison.inv ≫
              ((dmStackDerivedPullback j.left hZ.1 hU.1).map a ≫
                (RelativeDmCotangentDescent hZ.1 hU.1 hC.1 hC.1 P.left q.left j.left
                  (𝟙 C.X : StackInGroupoids.Hom C.X C.X) e E.presentation presU).val)
            isoH0 := ?_
            epiHMinus1 := ?_ }, comparison, hranks r₁ r₀ ranks, ?_⟩
  · haveI := h0
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · haveI := h1
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · rw [Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
