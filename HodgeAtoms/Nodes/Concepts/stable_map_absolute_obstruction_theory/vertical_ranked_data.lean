module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_data
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mixed_ranks
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_relative_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- Obstruction data of a family over the base `S`, whose complex is the quotient of ordinary obstruction
data by the pulled back cotangent sheaf of `S`, can be chosen with a resolution of constant ranks. The
virtual class of the new data is that of the ordinary data. -/
theorem verticalRankedData
    {S : Scheme.{0}} (b₀ : S ⟶ S₀) [Smooth b₀]
    {X C D : StackOver S₀} {b c d : ℤ}
    (hX : IsSeparatedDMFiniteType X)
    (hS : SmoothAlgebraicStackOfDimension ⟨schemeStack S, schemeStackMap b₀⟩ b)
    (hC : SmoothAlgebraicStackOfDimension C c) (hD : SmoothAlgebraicStackOfDimension D d)
    (hdim : c = d + b)
    (v : StackInGroupoids.Hom X.X (schemeStack S))
    (g : StackOver.Hom X C) (q : StackOver.Hom X D) (π : StackOver.Hom C D)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (e : (𝟙 St[X.X] ≫ q.left : St[X.X] ⟶ St[D.X]) ≅ g.left ≫ π.left)
    {Y : Scheme.{0}} (p : Y ⟶ S) [Smooth p]
    {U C₂ : StackInGroupoids.{0}} {r : St[U] ⟶ St[X.X]} {n₂ : ℤ}
    {q₂ : St[C₂] ⟶ St[C.X]} {ρ₂ : St[U] ⟶ St[C₂]}
    {ec₂ : r ≫ g.left ≅ ρ₂ ≫ q₂}
    {is₂ : StackInGroupoids.Hom C₂ (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := D.X) q.left hX.1 hD.1)
    {t₁ t₀ : ℕ} (W : BehrendFantechiConeWitness hX hD q E t₁ t₀)
    (D₂ : StableMapRelativePOTData (U := U) p n₂ ⟨X.X, v⟩ g.left q₂ r ρ₂ ec₂ is₂)
    (V : DifferentialStackModules X.X)
    (hV : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) V)
    (iK : (DerivedCategory.singleFunctor (DifferentialStackModules X.X) 0).obj V ≅
      (dmStackDerivedPullback v (SDM S) hX.1).obj
        (dmEtaleCotangentComplex (schemeStackMap b₀) (SDM S) (SDM S₀)))
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules X.X) 0).obj V ⟶
      DerivedCategory.Q.obj E.resolution)
    (u : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj D₂.pot.resolution)
    (w : DerivedCategory.Q.obj D₂.pot.resolution ⟶
      ((DerivedCategory.singleFunctor (DifferentialStackModules X.X) 0).obj V)⟦(1 : ℤ)⟧)
    (ht : Triangle.mk k u w ∈ distTriang _)
    (hu : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map u))
    (sq : u ≫ D₂.pot.morphism = E.morphism ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hD.1 hC.1 q.left g.left (𝟙 _) π.left e
        E.presentation D₂.pot.presentation).val) :
    ∃ (D₃ : StableMapRelativePOTData (U := U) p n₂ ⟨X.X, v⟩ g.left q₂ r ρ₂ ec₂ is₂)
      (s₁ s₀ : ℕ) (J : BehrendFantechiConeWitness (E := D₃.pot) hX hC g s₁ s₀)
      (hd : c + (s₀ : ℤ) - s₁ = d + (t₀ : ℤ) - t₁),
      D₃.b = D₂.b ∧ D₃.F = D₂.F ∧ D₃.pot.HasRanks s₁ s₀ ∧
      rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hC g D₃.pot J) =
        behrendFantechiVirtualClass hX hD q E W := by
  obtain ⟨F, s₁, s₀, z, mark, hr, hs, hz⟩ := verticalMixedRanks b₀ hS v hX (SDM S) (SDM S₀)
    E D₂.pot W.presentation.obstructionRanks _ iK k u w ht
  let D₃ : StableMapRelativePOTData (U := U) p n₂ ⟨X.X, v⟩ g.left q₂ r ρ₂ ec₂ is₂ :=
    { D₂ with
      pot := F
      valid := by
        obtain ⟨h1, h2, h3, h4, h5, hc, hn, hp, hbc, hproj, hPres, eE, hE⟩ := D₂.valid
        refine ⟨h1, h2, h3, h4, h5, hc, hn, hp, hbc, hproj, mark.trans hPres, z ≪≫ eE, ?_⟩
        rw [Iso.trans_hom, Category.assoc, hE, ← Category.assoc, ← hz, Category.assoc,
          eqToHom_trans] }
  obtain ⟨J⟩ := relativeBehrendFantechiConePresentation hX hC g F
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX hC g F hr)
  have hd : c + (s₀ : ℤ) - s₁ = d + (t₀ : ℤ) - t₁ := by omega
  have key : ∀ (P Q : RelativeDmCotangentPresentation g.left) (h : P = Q),
      eqToHom (congrArg (fun P : RelativeDmCotangentPresentation g.left =>
        P.cotangentObject hX.1 hC.1) h) =
        (dmCotangentIdentitySquareIso hX.1 hC.1 g.left P Q).hom := by
    intro P Q h
    cases h
    rw [dmCotangentIdentitySquareIso_self]
    simp
  refine ⟨D₃, s₁, s₀, J, hd, rfl, rfl, hr, ?_⟩
  exact verticalRelativeClass hX hC hD g q π hπ e E W D₂.pot F J z
    (by rw [← hz, key _ _ mark]) V hV k u w _ rfl ht hu sq hd

end HodgeAtoms.Stack
