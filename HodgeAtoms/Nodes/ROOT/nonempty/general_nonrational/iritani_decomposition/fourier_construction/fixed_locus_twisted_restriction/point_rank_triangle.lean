module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_sum
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks.stalk_ring_field
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import StacksFrontier.Homology.DerivedCategory.LocallySmall

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open Pretriangulated
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Pt(" x ")" => schemeStack (Spec (CommRingCat.of (GeometricPoint.K x)))
local notation "Pres(" Y "," E "," a "," b ")" =>
  (CochainComplex.IsStrictlyGE E (-1) ∧ CochainComplex.IsStrictlyLE E 0 ∧
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y)))
      (HomologicalComplex.X E (-1)) ∧
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y)))
      (HomologicalComplex.X E 0) ∧
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Y).inv).obj (HomologicalComplex.X E (-1))) a ∧
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Y).inv).obj (HomologicalComplex.X E 0)) b)

/-- In a distinguished triangle of three complexes of two vector bundles on a
Deligne–Mumford stack with a geometric point, the rank difference of the middle term is the
sum of the rank differences of the outer terms. -/
theorem bigJFixed_ranked_triangle {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    {k : Type} [Field k] [IsAlgClosed k]
    (hk : IsDeligneMumford (schemeStack (Spec (CommRingCat.of k))))
    (x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) W)
    (T : Triangle D[W]) (hT : T ∈ distTriang _)
    (E F G : CochainComplex (DifferentialStackModules W) ℤ) (a₁ a₀ b₁ b₀ c₁ c₀ : ℕ)
    (hE : Pres(W,E,a₁,a₀)) (hF : Pres(W,F,b₁,b₀)) (hG : Pres(W,G,c₁,c₀))
    (e₁ : Nonempty (T.obj₁ ≅ DerivedCategory.Q.obj E))
    (e₂ : Nonempty (T.obj₂ ≅ DerivedCategory.Q.obj F))
    (e₃ : Nonempty (T.obj₃ ≅ DerivedCategory.Q.obj G)) :
    (b₀ : ℤ) - b₁ = ((a₀ : ℤ) - a₁) + ((c₀ : ℤ) - c₁) := by
  obtain ⟨q, hq⟩ := exists_point_geometricPointEtaleFiber hk
    (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
  let S := structureSheafCommRing (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor
  have hnt : Nontrivial ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj) :=
    (isField_stalkRing_specField q hq).nontrivial
  let _ : HasDerivedCategory.{1} (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
    S.obj)) := Stacks.ModuleCat.hasDerivedCategory
  let φ := inducedEtaleRingedToposMorphism x hW hk
  obtain ⟨E', a1, a0, az, ⟨eE⟩⟩ := exists_stalk_pullback_of_ranks S φ q E hE.1 hE.2.1
    hE.2.2.1 hE.2.2.2.1 a₁ a₀ hE.2.2.2.2.1 hE.2.2.2.2.2
  obtain ⟨F', b1, b0, bz, ⟨eF⟩⟩ := exists_stalk_pullback_of_ranks S φ q F hF.1 hF.2.1
    hF.2.2.1 hF.2.2.2.1 b₁ b₀ hF.2.2.2.2.1 hF.2.2.2.2.2
  obtain ⟨G', ⟨c1⟩, ⟨c0⟩, cz, ⟨eG⟩⟩ := exists_stalk_pullback_of_ranks S φ q G hG.1 hG.2.1
    hG.2.2.1 hG.2.2.2.1 c₁ c₀ hG.2.2.2.2.1 hG.2.2.2.2.2
  let L := Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing W.toSchPseudofunctor) S φ
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing W.toSchPseudofunctor) S φ
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  let Φ := L ⋙ Stacks.derivedModuleFiber q S
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  obtain ⟨e₃⟩ := e₃
  let H := (shiftFunctor (CochainComplex (ModuleCat.{1}
    ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj)) ℤ) (-1 : ℤ)).obj G'
  have s₁ : DerivedCategory.Q.obj G' ≅ DerivedCategory.Q.obj (H⟦(1 : ℤ)⟧) :=
    DerivedCategory.Q.mapIso ((shiftFunctorCompIsoId (CochainComplex (ModuleCat.{1}
      ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj)) ℤ) (-1 : ℤ) 1
        (by norm_num)).app G').symm
  have s₂ : DerivedCategory.Q.obj (H⟦(1 : ℤ)⟧) ≅ (DerivedCategory.Q.obj H)⟦(1 : ℤ)⟧ := by
    exact (DerivedCategory.Q.commShiftIso (1 : ℤ)).app H
  have key := rank_sub_eq_of_distTriang _ (Φ.map_distinguished _ hT) E' F' H a₁ a₀ b₁ b₀ c₁ c₀
    a1 a0 az b1 b0 bz
    ⟨HomologicalComplex.XIsoOfEq G' (show (0 : ℤ) + -1 = -1 by norm_num) ≪≫ c1⟩
    ⟨HomologicalComplex.XIsoOfEq G' (show (1 : ℤ) + -1 = 0 by norm_num) ≪≫ c0⟩
    (fun i h h' => cz (i + -1) (by omega) (by omega))
    ⟨Φ.mapIso e₁ ≪≫ eE⟩ ⟨Φ.mapIso e₂ ≪≫ eF⟩ ⟨Φ.mapIso e₃ ≪≫ eG ≪≫ s₁ ≪≫ s₂⟩
  omega

/-- The rank at a geometric point is additive in distinguished triangles of complexes
perfect of amplitude in `[-1, 0]`. -/
theorem bigJFixed_point_rank_triangle {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (x : GeometricPoint Q) {A B C : D[Q]} {i : A ⟶ B} {j : B ⟶ C} {k : C ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk i j k ∈ distTriang _)
    (hA : PerfectAmplitudeComplex Q hQ A) (hB : PerfectAmplitudeComplex Q hQ B)
    (hC : PerfectAmplitudeComplex Q hQ C) :
    bigJFixed_point_rank hQ x B = bigJFixed_point_rank hQ x A + bigJFixed_point_rank hQ x C := by
  have hZ := schemeStack_isDeligneMumford (Spec (CommRingCat.of x.K))
  let H := dmStackDerivedPullback x.point hQ (schemeStack_isDeligneMumford _)
  obtain ⟨hs, hd⟩ := (dmStackDerivedPullback_isTriangulated_isLE x.point hQ
    (schemeStack_isDeligneMumford _)).1
  let : H.CommShift ℤ := hs
  have : H.IsTriangulated := hd
  obtain ⟨E, a₁, a₀, hE, ⟨e⟩⟩ := bigJFixed_point_presentation hQ A hA x
  obtain ⟨F, b₁, b₀, hF, ⟨f⟩⟩ := bigJFixed_point_presentation hQ B hB x
  obtain ⟨G, c₁, c₀, hG, ⟨g⟩⟩ := bigJFixed_point_presentation hQ C hC x
  rw [bigJFixed_point_rank_eq hQ x A E a₁ a₀ hE ⟨e⟩, bigJFixed_point_rank_eq hQ x B F b₁ b₀ hF ⟨f⟩,
    bigJFixed_point_rank_eq hQ x C G c₁ c₀ hG ⟨g⟩]
  have iA := x.instIsAlgClosed
  exact bigJFixed_ranked_triangle (k := x.K) hZ hZ (𝟙 (Pt(x)).toSchPseudofunctor) _
    (H.map_distinguished _ h) E F G a₁ a₀ b₁ b₀ c₁ c₀ hE hF hG ⟨e.symm⟩ ⟨f.symm⟩ ⟨g.symm⟩

end HodgeAtoms.Stack
