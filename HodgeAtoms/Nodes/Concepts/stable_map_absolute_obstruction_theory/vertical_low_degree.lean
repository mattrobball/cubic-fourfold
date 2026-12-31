module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_split_epi
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The four lemma for a surjection, with the exactness that is used at each place. -/
theorem epi_of_exact_rows {C : Type*} [Category* C] [Abelian C] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₄} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃} {h' : Y₃ ⟶ Y₄}
    {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂} {v₃ : X₃ ⟶ Y₃} {v₄ : X₄ ⟶ Y₄}
    {wX : g ≫ h = 0} (eX : (ShortComplex.mk g h wX).Exact)
    {wY : f' ≫ g' = 0} (eY : (ShortComplex.mk f' g' wY).Exact) (zY : g' ≫ h' = 0)
    (s₁ : f ≫ v₂ = v₁ ≫ f') (s₂ : g ≫ v₃ = v₂ ≫ g') (s₃ : h ≫ v₄ = v₃ ≫ h')
    (e₁ : Epi v₁) (e₃ : Epi v₃) (m₄ : Mono v₄) : Epi v₂ := by
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A₁, π₁, _, x₃, h₁⟩ := surjective_up_to_refinements_of_epi v₃ (y ≫ g')
  have h0 : x₃ ≫ h = 0 := by
    rw [← cancel_mono v₄, Category.assoc, s₃, ← Category.assoc, ← h₁, Category.assoc,
      Category.assoc, zY, comp_zero, comp_zero, zero_comp]
  obtain ⟨A₂, π₂, _, x₂, h₂⟩ := eX.exact_up_to_refinements x₃ h0
  dsimp only at h₂
  obtain ⟨A₃, π₃, _, y₁, h₃⟩ := eY.exact_up_to_refinements (π₂ ≫ π₁ ≫ y - x₂ ≫ v₂) (by
    dsimp only
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, h₁, ← s₂,
      ← Category.assoc, ← Category.assoc, h₂, sub_self])
  dsimp only at h₃
  obtain ⟨A₄, π₄, _, x₁, h₄⟩ := surjective_up_to_refinements_of_epi v₁ y₁
  refine ⟨A₄, π₄ ≫ π₃ ≫ π₂ ≫ π₁, inferInstance, π₄ ≫ π₃ ≫ x₂ + x₁ ≫ f, ?_⟩
  rw [Preadditive.comp_sub, sub_eq_iff_eq_add] at h₃
  simp only [Category.assoc, h₃, Preadditive.comp_add, Preadditive.add_comp, s₁]
  rw [← Category.assoc π₄ y₁, h₄, Category.assoc, add_comm]

/-- Two triangles in a derived category and a map between them. If the second map is invertible on `H⁰`
and surjective on `H⁻¹`, and the first is surjective on `H⁰` between complexes in degrees at most zero,
then the third map is invertible on `H⁰` and surjective on `H⁻¹`. -/
theorem lowDegree_of_triangle_map {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K E R Z L₁ L₂ : DerivedCategory C} {k : K ⟶ E} {u : E ⟶ R} {w : R ⟶ K⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk k u w ∈ distTriang _)
    {z : Z ⟶ L₁} {m : L₁ ⟶ L₂} {δ : L₂ ⟶ Z⟦(1 : ℤ)⟧} (h₂ : Triangle.mk z m δ ∈ distTriang _)
    (ψ : K ⟶ Z) (φ₁ : E ⟶ L₁) (φ₂ : R ⟶ L₂)
    (c₁ : k ≫ φ₁ = ψ ≫ z) (c₂ : u ≫ φ₂ = φ₁ ≫ m) (c₃ : w ≫ ψ⟦(1 : ℤ)⟧' = φ₂ ≫ δ)
    (hK : K.IsLE 0) (hZ : Z.IsLE 0)
    (i₁ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ₁))
    (e₁ : Epi ((DerivedCategory.homologyFunctor C (-1)).map φ₁))
    (eψ : Epi ((DerivedCategory.homologyFunctor C 0).map ψ)) :
    IsIso ((DerivedCategory.homologyFunctor C 0).map φ₂) ∧
      Epi ((DerivedCategory.homologyFunctor C (-1)).map φ₂) := by
  let H := DerivedCategory.homologyFunctor C
  let T₁ := Triangle.mk k u w
  let T₂ := Triangle.mk z m δ
  let f : T₁ ⟶ T₂ := Triangle.homMk T₁ T₂ ψ φ₁ φ₂ c₁ c₂ c₃
  have eu : Epi ((H 0).map u) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T₁ h₁ 0 1 (by omega)).mpr
      (((DerivedCategory.isLE_iff K 0).mp hK 1 (by omega)).eq_zero_of_tgt _)
  have em : Epi ((H 0).map m) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T₂ h₂ 0 1 (by omega)).mpr
      (((DerivedCategory.isLE_iff Z 0).mp hZ 1 (by omega)).eq_zero_of_tgt _)
  have s₁ : (H 0).map k ≫ (H 0).map φ₁ = (H 0).map ψ ≫ (H 0).map z := by
    rw [← Functor.map_comp, c₁, Functor.map_comp]
  have s₂ (n : ℤ) : (H n).map u ≫ (H n).map φ₂ = (H n).map φ₁ ≫ (H n).map m := by
    rw [← Functor.map_comp, c₂, Functor.map_comp]
  have s₃ : DerivedCategory.HomologySequence.δ T₁ (-1) 0 (by omega) ≫ (H 0).map ψ =
      (H (-1)).map φ₂ ≫ DerivedCategory.HomologySequence.δ T₂ (-1) 0 (by omega) :=
    ((H 0).homologySequenceδ_naturality f (-1) 0 (by omega)).symm
  have h0 : Epi ((H 0).map φ₂) := by
    have : Epi ((H 0).map u ≫ (H 0).map φ₂) := by
      rw [s₂]
      exact epi_comp' inferInstance em
    exact epi_of_epi ((H 0).map u) _
  have m0 : Mono ((H 0).map φ₂) := by
    let φ : ShortComplex.mk ((H 0).map k) ((H 0).map u) (by
        rw [← Functor.map_comp]
        exact (congrArg (H 0).map (comp_distTriang_mor_zero₁₂ _ h₁)).trans ((H 0).map_zero _ _)) ⟶
      ShortComplex.mk ((H 0).map z) ((H 0).map m) (by
        rw [← Functor.map_comp]
        exact (congrArg (H 0).map (comp_distTriang_mor_zero₁₂ _ h₂)).trans ((H 0).map_zero _ _)) :=
      { τ₁ := (H 0).map ψ, τ₂ := (H 0).map φ₁, τ₃ := (H 0).map φ₂
        comm₁₂ := s₁.symm, comm₂₃ := (s₂ 0).symm }
    exact ShortComplex.mono_of_epi_of_epi_of_mono φ
      (DerivedCategory.HomologySequence.exact₂ T₂ h₂ 0) eu eψ (IsIso.mono_of_iso _)
  refine ⟨isIso_of_mono_of_epi _, ?_⟩
  exact epi_of_exact_rows
    (DerivedCategory.HomologySequence.exact₁ T₁ h₁ (-1) 0 (by omega))
    (DerivedCategory.HomologySequence.exact₃ T₂ h₂ (-1) 0 (by omega))
    (DerivedCategory.HomologySequence.δ_comp T₂ h₂ (-1) 0 (by omega))
    (s₂ (-1)) s₃ s₁ e₁ eψ (IsIso.mono_of_iso _)

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
set_option backward.isDefEq.respectTransparency false

local notation "Oet(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- Let `φ₁ : E ⟶ L₁` be invertible on `H⁰` and surjective on `H⁻¹`, and let `φ₂` be compatible with it
along a triangle with fibre a vector bundle `V` that splits on the charts of an étale cover, and a
triangle of cotangent complexes with fibre `Z`. If `Z` and `V` become isomorphic after a smooth
surjective pullback, then `φ₂` is invertible on `H⁰` and surjective on `H⁻¹`. -/
theorem lowDegree_of_chart_split_triangle {X N : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hN : IsDeligneMumford N) (n : StackInGroupoids.Hom N X)
    (hns : IsRepresentableWith (HoldsViaSome @Smooth) n)
    (hnj : IsRepresentableWith (HoldsViaSome @Surjective) n)
    (V : DifferentialStackModules X)
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Oet(X)) V)
    {E R Z L₁ L₂ : DerivedCategory (DifferentialStackModules X)}
    {k : (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj V ⟶ E} {u : E ⟶ R}
    {w : R ⟶ ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj V)⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk k u w ∈ distTriang _)
    {z : Z ⟶ L₁} {m : L₁ ⟶ L₂} {δ : L₂ ⟶ Z⟦(1 : ℤ)⟧} (h₂ : Triangle.mk z m δ ∈ distTriang _)
    (φ₁ : E ⟶ L₁) (φ₂ : R ⟶ L₂) (c : u ≫ φ₂ = φ₁ ≫ m)
    (hE : E.IsLE 0) (hL₁ : L₁.IsLE 0) (hL₂ : L₂.IsLE 0)
    (i₁ : IsIso (Hcoh(X,0).map φ₁)) (e₁ : Epi (Hcoh(X,-1).map φ₁))
    (e : Nonempty ((dmStackDerivedPullback n hX hN).obj Z ≅ (dmStackDerivedPullback n hX hN).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj V)))
    {I : Type*} (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (hw : ∀ i, (dmStackDerivedPullback (t i) hX dm(T i)).map w = 0) :
    IsIso (Hcoh(X,0).map φ₂) ∧ Epi (Hcoh(X,-1).map φ₂) := by
  let K := (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj V
  have hK : K.IsLE 0 := inferInstance
  obtain ⟨ψ, c₁, c₃⟩ := complete_distinguished_triangle_morphism₁ _ _ h₁ h₂ φ₁ φ₂ c
  have hnr : IsRepresentableWith (fun _ _ _ => True) n := ⟨hns.1, hns.2.1, fun T t =>
    (hns.2.2 T t).imp fun _ _ => trivial⟩
  have hnS : SmoothSurjectiveDMStackHom hN hX n :=
    (smoothSurjectiveDMStackHom_representable_agreement hN hX n hnr).mpr ⟨hnr, hns, hnj⟩
  have hZ1 : Z.IsLE (1 : ℕ) := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    exact (DerivedCategory.HomologySequence.exact₁ _ h₂ (j - 1) j (by omega)).isZero_of_both_isZero
      ((DerivedCategory.isLE_iff L₂ 0).mp hL₂ _ (by omega))
      ((DerivedCategory.isLE_iff L₁ 0).mp hL₁ _ (by omega))
  obtain ⟨e⟩ := e
  have hZ : Z.IsLE 0 := isLE_zero_of_smoothSurjective_pullback n hX hN hnS Z 1 hZ1 (by
    have hn := (dmStackDerivedPullback_isTriangulated_isLE n hX hN).2 0 K hK
    rw [DerivedCategory.isLE_iff] at hn ⊢
    exact fun j hj => (hn j hj).of_iso ((DerivedCategory.homologyFunctor _ j).mapIso e))
  have eψ : Epi (Hcoh(X,0).map ψ) := by
    refine epi_homology_zero_of_chart_retraction hX hN n hns hnj ψ V hV
      ⟨(DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app V⟩ ⟨e.symm⟩ T t ht hcov fun i => ?_
    let F := dmStackDerivedPullback (t i) hX dm(T i)
    obtain ⟨⟨cs, tri⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE (t i) hX dm(T i)
    let _ : F.CommShift ℤ := cs
    have : F.IsTriangulated := tri
    have hd := F.map_distinguished _ h₁
    have hz : (F.mapTriangle.obj (Triangle.mk k u w)).mor₃ = 0 := by
      change F.map w ≫ _ = 0
      rw [hw i, zero_comp]
    obtain ⟨b, hb, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hd hz
    let r : F.obj E ⟶ F.obj K := b.hom ≫ biprod.fst
    have hr : F.map k ≫ r = 𝟙 _ := by
      change F.map k ≫ b.hom = _ at hb
      rw [← Category.assoc, hb]
      exact biprod.inl_fst
    have hi := (dmStackDerivedPullback_homology_iso_epi (t i) hX dm(T i) φ₁ hE hL₁ i₁ e₁).1
    let H := Hcoh(schemeStack (T i),0)
    have hi' : IsIso (H.map (F.map φ₁)) := hi
    refine ⟨H.map (F.map z) ≫ inv (H.map (F.map φ₁)) ≫ H.map r, ?_⟩
    have hh : H.map (F.map ψ) ≫ H.map (F.map z) = H.map (F.map k) ≫ H.map (F.map φ₁) := by
      rw [← H.map_comp, ← F.map_comp, ← H.map_comp, ← F.map_comp]
      exact congrArg (fun x => H.map (F.map x)) c₁.symm
    change H.map (F.map ψ) ≫ _ = _
    rw [← Category.assoc, hh, Category.assoc, IsIso.hom_inv_id_assoc, ← H.map_comp, hr, H.map_id]
    rfl
  exact lowDegree_of_triangle_map h₁ h₂ ψ φ₁ φ₂ c₁ c c₃ hK hZ i₁ e₁ eψ

end HodgeAtoms.Stack
