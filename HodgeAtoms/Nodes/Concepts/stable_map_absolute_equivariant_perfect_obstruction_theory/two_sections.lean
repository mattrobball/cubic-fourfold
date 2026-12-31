module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
universe w

theorem isZero_of_two_sections
    {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms B]
    {L : A ⥤ B} {G : B ⥤ A} (a : L ⊣ G) (M : B)
    (T : B ⥤ B) (i j : 𝟭 B ⟶ T)
    (h : ∀ X, i.app (L.obj X) = j.app (L.obj X))
    (r : T.obj M ⟶ M) (hi : i.app M ≫ r = 𝟙 M) (hj : j.app M ≫ r = 0) :
    IsZero (G.obj M) := by
  have kill (f : L.obj (G.obj M) ⟶ M) : f = 0 := by
    have e : f ≫ i.app M = f ≫ j.app M :=
      (i.naturality f).trans (by rw [h]; exact (j.naturality f).symm)
    have eq := congrArg (fun m => m ≫ r) e
    simpa only [Category.assoc, hi, hj, Category.comp_id, comp_zero] using eq
  apply (IsZero.iff_id_eq_zero _).2
  apply (a.homEquiv (G.obj M) M).symm.injective
  exact (kill _).trans (kill _).symm

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

theorem directImage_isZero_of_two_sections (φ : RingedToposMorphism R S) (M : (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))))
    (T : (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) ⥤ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)))) (i j : 𝟭 (DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) ⟶ T)
    (h : ∀ X, i.app ((ringedToposTotalLeftPullback R S φ).obj X) =
      j.app ((ringedToposTotalLeftPullback R S φ).obj X))
    (r : T.obj M ⟶ M) (hi : i.app M ≫ r = 𝟙 M) (hj : j.app M ≫ r = 0) :
    IsZero ((unboundedTotalDirectImage φ).obj M) :=
  isZero_of_two_sections (ringedToposDerivedAdjunction R S φ
    (modulePullbackDirectImageAdjunction R S φ)) M T i j h r hi hj

end HodgeAtoms.Stack
