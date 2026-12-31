module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.homology_right_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.top_homology_single_right
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_rhom_plus_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.api

public section

namespace HodgeAtoms

open CategoryTheory MonoidalCategory Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

/-- The bottom cohomology of the dual of a bounded above complex is
the ordinary internal dual of its top cohomology. -/
theorem derivedDual_bottom_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (E : DerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))) (n : ℤ) [E.IsLE n] :
    letI := derived_monoidal_structure R
    ∀ c : MonoidalClosed (DerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))),
      letI := c
      Nonempty ((DerivedCategory.homologyFunctor _ (-n)).obj ((ihom E).obj (𝟙_ _)) ≅
        (ihom ((DerivedCategory.homologyFunctor _ n).obj E)).obj (𝟙_ _)) := by
  let := derived_monoidal_structure R
  intro c
  let := c
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let S := DerivedCategory.singleFunctor A 0
  let U := 𝟙_ (DerivedCategory.{w} A)
  let L := tensorLeft E
  let H := DerivedCategory.homologyFunctor A 0
  let T := S ⋙ shiftFunctor (DerivedCategory A) n
  obtain ⟨⟨cs⟩, hb, ⟨ht⟩⟩ := derivedTensor_top_single R E n
  let : L.CommShift ℤ := cs
  let s : T ⋙ DerivedCategory.homologyFunctor A (-n) ≅ 𝟭 A :=
    Functor.isoWhiskerLeft S (H.shiftIso n (-n) 0 (by omega)) ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
  let t : T ⋙ L ⋙ H ≅ tensorLeft ((DerivedCategory.homologyFunctor A n).obj E) :=
    Functor.isoWhiskerLeft S (Functor.isoWhiskerRight (L.commShiftIso n) H) ≪≫
      Functor.isoWhiskerLeft (S ⋙ L) (H.shiftIso n 0 n (by omega)) ≪≫ ht
  have hs (X : A) : (T.obj X).IsLE (-n) := by
    have h : (S.obj X).IsLE 0 := by infer_instance
    exact DerivedCategory.TStructure.t.isLE_shift (S.obj X) 0 n (-n) (by omega)
  have hL (X : A) : (L.obj (T.obj X)).IsLE 0 := by
    have h : (L.obj (S.obj X)).IsLE n := hb X
    have h' := DerivedCategory.TStructure.t.isLE_shift (L.obj (S.obj X)) n n 0 (by omega)
    have hbound : DerivedCategory.TStructure.t.IsLE
        ((L ⋙ shiftFunctor (DerivedCategory A) n).obj (S.obj X)) 0 := h'
    exact DerivedCategory.TStructure.t.isLE_of_iso ((L.commShiftIso n).app (S.obj X)).symm 0
  obtain ⟨u₀⟩ := derivedMonoidalUnit_nonempty_iso R
  let u₁ : U ≅ S.obj (𝟙_ A) :=
    u₀ ≪≫ ((DerivedCategory.singleFunctorIsoCompQ A 0).app (𝟙_ A)).symm
  have hU : U.IsGE 0 := DerivedCategory.TStructure.t.isGE_of_iso u₁.symm 0
  have hd : ((ihom E).obj U).IsGE (-n) := by
    have h := dmStackDualRHomBounded R n E inferInstance
    obtain ⟨iso⟩ := nonempty_iso_dualHom_of_monoidalClosed (derivedSheafMonoidalClosed R).some c E
    exact DerivedCategory.TStructure.t.isGE_of_iso iso (-n)
  let M := (DerivedCategory.homologyFunctor A n).obj E
  obtain ⟨cmp⟩ := homology_rightAdjoint_of_top_comparison
    (ihom.adjunction E) (ihom.adjunction M) T (-n) 0 s t hs hL U hU hd
  exact ⟨cmp ≪≫ (ihom M).mapIso (H.mapIso u₁ ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app (𝟙_ A))⟩

end HodgeAtoms
