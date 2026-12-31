module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.TensorHomAdjunction

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

section DualFrames

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {X : C}


theorem isFiniteLocallyFree_dual_of_frames (N : SheafOfModules.{u} (ringCatSheaf R))
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N.dual := by
  apply isFiniteLocallyFree_of_cover_isColimitCofan (R := R)
  intro U
  obtain ⟨I, V, f, h, hv⟩ := exists_cover_isColimitCofan_of_isFiniteLocallyFree (R := R) N hN U
  refine ⟨I, V, f, h, fun i => ?_⟩
  obtain ⟨n, ι, ⟨hi⟩⟩ := hv i
  let Z := V i
  let A := (ringCatSheaf R).over Z
  let : MonoidalCategory (SheafOfModules.{u} A) := TauCeti.SheafOfModules.monoidalCategory (R.over Z)
  let : MonoidalClosed (SheafOfModules.{u} A) := TauCeti.SheafOfModules.monoidalClosed (R.over Z)
  let b := fun _ : Fin n => SheafOfModules.unit A
  let w : SheafOfModules.free (R := A) (ULift.{u} (Fin n)) ≅ ∐ b :=
    Sigma.whiskerEquiv (g := b) Equiv.ulift (fun _ => Iso.refl _)
  let e : SheafOfModules.free (R := A) (ULift.{u} (Fin n)) ≅ N.over Z :=
    w ≪≫ colimit.isoColimitCocone ⟨_, hi⟩
  let t : (∐ b) ≅ (N.dual).over Z :=
    w.symm ≪≫ (TauCeti.SheafOfModules.dualFreeIso (R := R.over Z) (ULift.{u} (Fin n))).symm ≪≫
      (Stacks.CategoryTheory.MonoidalClosed.preIso e).symm.app _ ≪≫
      (SheafOfModules.overDualIso (R := R) (X := Z) N).symm
  exact ⟨n, fun k => Sigma.ι b k ≫ t.hom,
    ⟨IsColimit.ofIsoColimit (coproductIsCoproduct _) (Cocone.ext t (fun _ => rfl))⟩⟩

end DualFrames

theorem rankData_of_derivedDouble {B : Type 1} [Category.{1} B]
    {J : GrothendieckTopology B} {R : Sheaf J CommRingCat.{1}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ V : B, HasSheafify (J.over V) AddCommGrpCat.{1}]
    [∀ V : B, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    (f g : Arrow (SheafOfModules.{1} (ringCatSheaf R)))
    (e : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj f) ≅
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj g))
    (hf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) f.left)
    {a c : ℕ}
    (hc : ∃ q : f.right.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin c))
    (hd : ∃ q : g.right.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin c))
    (ha : ∃ q : g.left.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin a)) :
    ∃ q : f.left.LocalGeneratorsData.{1}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin a) := by
  let T := cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf R)) 0
  have lo (x : Arrow (SheafOfModules.{1} (ringCatSheaf R))) : (T.obj x).IsStrictlyGE 0 :=
    ((T.obj x).isStrictlyGE_iff 0).mpr fun i hi =>
      HomologicalComplex.isZero_double_X x.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
        (by decide) i (by omega) (by omega)
  have up (x : Arrow (SheafOfModules.{1} (ringCatSheaf R))) : (T.obj x).IsStrictlyLE 1 :=
    ((T.obj x).isStrictlyLE_iff 1).mpr fun i hi =>
      HomologicalComplex.isZero_double_X x.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
        (by decide) i (by omega) (by omega)
  let left (x : Arrow (SheafOfModules.{1} (ringCatSheaf R))) : (T.obj x).X 0 ≅ x.left :=
    HomologicalComplex.doubleXIso₀ x.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) (by decide)
  let right (x : Arrow (SheafOfModules.{1} (ringCatSheaf R))) : (T.obj x).X 1 ≅ x.right :=
    HomologicalComplex.doubleXIso₁ x.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) (by decide) (by decide)
  have := lo f
  have := lo g
  have := up f
  have := up g
  exact rankData_of_moduleIso (left f) (rankData_of_twoTermDerivedExtension (R := R) (T.obj f) (T.obj g) e
    ((SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso (left f).symm hf)
    (rankData_of_moduleIso (right f).symm hc) (rankData_of_moduleIso (right g).symm hd)
    (rankData_of_moduleIso (left g).symm ha))

end HodgeAtoms.Stack
