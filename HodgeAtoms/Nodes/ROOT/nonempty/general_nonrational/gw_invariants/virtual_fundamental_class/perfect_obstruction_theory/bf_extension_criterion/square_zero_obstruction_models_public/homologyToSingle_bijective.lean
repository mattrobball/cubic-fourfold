module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u







namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap










section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]









end





section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf τ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]



end

section

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]

/-- A morphism from a complex with cohomology in degrees at most `n` to an
object placed in degree `n` is determined by its map on that cohomology. -/
theorem homologyToSingle_bijective (K : DerivedCategory M) (n : ℤ)
    (hK : K.IsLE n) (J : M) :
    Function.Bijective (fun f : K ⟶ (DerivedCategory.singleFunctor M n).obj J =>
      (DerivedCategory.homologyFunctor M n).map f ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso M n).hom.app J) := by
  let t := (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory M))
  let S := DerivedCategory.singleFunctor M n
  let H := DerivedCategory.homologyFunctor M n
  let b := DerivedCategory.singleFunctorCompHomologyFunctorIso M n
  let T := (t.triangleLTGE n).obj K
  let q := (t.truncGEπ n).app K
  have hT := t.triangleLTGE_distinguished n K
  have : t.IsLE T.obj₁ (n - 1) := t.isLE_truncLT_obj K n (n - 1)
  have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (n - 2) :=
    t.isLE_shift T.obj₁ (n - 1) 1 (n - 2) (by omega)
  have hShift : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) n := t.isLE_of_le _ (n - 2) n (by omega)
  have : T.obj₃.IsLE n :=
    t.isLE₂ T.rotate (Pretriangulated.rot_of_distTriang _ hT) n hK hShift
  have : T.obj₃.IsGE n := t.isGE_truncGE_obj K n n
  obtain ⟨A, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ n
  have isZero (m : ℤ) (hm : n - 1 < m) :
      IsZero ((DerivedCategory.homologyFunctor M m).obj T.obj₁) :=
    (DerivedCategory.isLE_iff T.obj₁ (n - 1)).mp inferInstance m hm
  have : Mono (H.map q) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT n).mpr
      ((isZero n (by omega)).eq_of_src _ _)
  have : Epi (H.map q) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1)).mpr
      ((isZero (n + 1) (by omega)).eq_of_tgt _ _)
  have : IsIso (H.map q) := isIso_of_mono_of_epi _
  let c : H.obj K ≅ A := asIso (H.map q) ≪≫ H.mapIso e ≪≫ b.app A
  have repr (f : K ⟶ S.obj J) : ∃ a : A ⟶ J, f = q ≫ e.hom ≫ S.map a := by
    let u : T.obj₃ ⟶ S.obj J := t.descTruncGE f n
    obtain ⟨a, ha⟩ := S.map_surjective (e.inv ≫ u)
    refine ⟨a, ?_⟩
    rw [ha]
    exact (t.π_descTruncGE f n).symm.trans
      (congrArg (fun z : T.obj₃ ⟶ S.obj J => q ≫ z) (e.hom_inv_id_assoc u).symm)
  have compute (a : A ⟶ J) :
      H.map (q ≫ e.hom ≫ S.map a) ≫ b.hom.app J = c.hom ≫ a := by
    have hb := b.hom.naturality a
    change H.map (S.map a) ≫ b.hom.app J = b.hom.app A ≫ a at hb
    calc
      _ = (H.map q ≫ H.map (e.hom ≫ S.map a)) ≫ b.hom.app J :=
        congrArg (fun z => z ≫ b.hom.app J) (H.map_comp q (e.hom ≫ S.map a))
      _ = (H.map q ≫ (H.map e.hom ≫ H.map (S.map a))) ≫ b.hom.app J :=
        congrArg (fun z => (H.map q ≫ z) ≫ b.hom.app J) (H.map_comp e.hom (S.map a))
      _ = H.map q ≫ H.map e.hom ≫ (H.map (S.map a) ≫ b.hom.app J) := by
        simp only [Category.assoc]
      _ = H.map q ≫ H.map e.hom ≫ (b.hom.app A ≫ a) :=
        congrArg (fun z => H.map q ≫ H.map e.hom ≫ z) hb
      _ = c.hom ≫ a := by
        simp only [c, Iso.trans_hom, asIso_hom, Category.assoc]
        rfl
  change Function.Bijective (fun f : K ⟶ S.obj J => H.map f ≫ b.hom.app J)
  constructor
  · intro f g h
    obtain ⟨a, rfl⟩ := repr f
    obtain ⟨a', rfl⟩ := repr g
    change H.map (q ≫ e.hom ≫ S.map a) ≫ b.hom.app J =
      H.map (q ≫ e.hom ≫ S.map a') ≫ b.hom.app J at h
    rw [compute a, compute a'] at h
    exact congrArg (fun z => q ≫ e.hom ≫ S.map z) ((cancel_epi c.hom).mp h)
  · intro a
    refine ⟨q ≫ e.hom ≫ S.map (c.inv ≫ a), ?_⟩
    change H.map (q ≫ e.hom ≫ S.map (c.inv ≫ a)) ≫ b.hom.app J = a
    exact (compute (c.inv ≫ a)).trans (c.hom_inv_id_assoc a)


end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
