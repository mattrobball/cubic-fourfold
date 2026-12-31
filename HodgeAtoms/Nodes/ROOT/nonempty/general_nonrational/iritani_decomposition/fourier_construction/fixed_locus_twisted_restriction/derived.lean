module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_short_exact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- Transport both prescribed image maps of a distinguished triangle. -/
theorem bigJFixed_transport_triangle {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) {X Y Z X' Y' Z' : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (δ : F.obj Z ⟶ (F.obj X)⟦(1 : ℤ)⟧)
    (h : Triangle.mk (F.map f) (F.map g) δ ∈ distTriang D)
    (i : X ≅ X') (j : Y ≅ Y') (k : Z ≅ Z') :
    ∃ d : F.obj Z' ⟶ (F.obj X')⟦(1 : ℤ)⟧,
      Triangle.mk (F.map (i.inv ≫ f ≫ j.hom)) (F.map (j.inv ≫ g ≫ k.hom)) d ∈ distTriang D := by
  refine ⟨(F.mapIso k).inv ≫ δ ≫ (F.mapIso i).hom⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _
    (F.mapIso i).symm (F.mapIso j).symm (F.mapIso k).symm ?_ ?_ ?_)
  · simp only [Triangle.mk_mor₁, Iso.symm_hom, Functor.mapIso_inv, ← Functor.map_comp,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Triangle.mk_mor₂, Iso.symm_hom, Functor.mapIso_inv, ← Functor.map_comp,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp

/-- One attachment contributes the evaluation at its node to the derived
normalization triangle. The bundle on the source need not be globally generated. -/
theorem bigJFixed_derived {C M L R : StackInGroupoids.{0}}
    (hC : IsDeligneMumford C) (hM : IsDeligneMumford M)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R)
    (π : StackInGroupoids.Hom C M) (l : StackInGroupoids.Hom L C)
    (r : StackInGroupoids.Hom R C) (σ : StackInGroupoids.Hom M C)
    (N : ModEt[C]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[C]) N) :
    let A := inducedEtaleRingedToposMorphism l hC hL
    let B := inducedEtaleRingedToposMorphism r hC hR
    let Z := inducedEtaleRingedToposMorphism σ hC hM
    let left := (Sheaf.moduleDirectImage A).obj (𝟙_ (ModEt[L]))
    let right := (Sheaf.moduleDirectImage B).obj (𝟙_ (ModEt[R]))
    let node := (Sheaf.moduleDirectImage Z).obj (𝟙_ (ModEt[M]))
    let branchL := (Sheaf.moduleDirectImage A).obj
      ((Sheaf.modulePullback (RingEt[C]) (RingEt[L]) A).obj N)
    let branchR := (Sheaf.moduleDirectImage B).obj
      ((Sheaf.modulePullback (RingEt[C]) (RingEt[R]) B).obj N)
    let value := (Sheaf.moduleDirectImage Z).obj
      ((Sheaf.modulePullback (RingEt[C]) (RingEt[M]) Z).obj N)
    let F := DerivedCategory.singleFunctor (ModEt[C]) 0 ⋙
      unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)
    ∀ {a : 𝟙_ (ModEt[C]) ⟶ left} {b : 𝟙_ (ModEt[C]) ⟶ right}
      {f : left ⟶ node} {g : right ⟶ node} (sq : IsPullback a b f g) [Epi f],
      ∃ (T : ShortComplex (ModEt[C])) (_ : T = sq.shortComplex'.map (tensorRight N))
        (e₁ : T.X₁ ≅ N) (e₂ : T.X₂ ≅ branchL ⊞ branchR) (e₃ : T.X₃ ≅ value)
        (δ : F.obj value ⟶ (F.obj N)⟦(1 : ℤ)⟧),
        T.ShortExact ∧ Triangle.mk (F.map (e₁.inv ≫ T.f ≫ e₂.hom))
          (F.map (e₂.inv ≫ T.g ≫ e₃.hom)) δ ∈ distTriang _ := by
  intro A B Z left right node branchL branchR value F a b f g sq hf
  let T := sq.shortComplex'.map (tensorRight N)
  obtain ⟨hT, δ, hδ⟩ := trrNormalizationTriangle hC hM π sq.shortComplex'
    (trr_normalization_shortExact sq) N hN
  obtain ⟨iL⟩ := projection_unit l hC hL N hN
  obtain ⟨iR⟩ := projection_unit r hC hR N hN
  obtain ⟨iZ⟩ := projection_unit σ hC hM N hN
  let e₁ : T.X₁ ≅ N := λ_ N
  have : (tensorRight N).Additive := inferInstance
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (tensorRight N)
  let e₂ : T.X₂ ≅ branchL ⊞ branchR :=
    (tensorRight N).mapBiprod left right ≪≫ biprod.mapIso iL iR
  let e₃ : T.X₃ ≅ value := iZ
  obtain ⟨d, hd⟩ := bigJFixed_transport_triangle F T.f T.g δ hδ e₁ e₂ e₃
  exact ⟨T, rfl, e₁, e₂, e₃, d, hT, hd⟩

end HodgeAtoms
