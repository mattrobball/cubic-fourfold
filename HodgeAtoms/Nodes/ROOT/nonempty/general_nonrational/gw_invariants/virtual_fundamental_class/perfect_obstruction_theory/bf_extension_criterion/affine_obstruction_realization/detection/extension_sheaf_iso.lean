module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_sheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_iso_of_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_extension_sheaf_iso
    {U V : Scheme.{u}} [IsAffine U] [IsAffine V] (j : U ⟶ V)
    (hj : IsSquareZeroThickening j)
    {M : SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf (Struct U))}
    (hM : M.IsQuasicoherent)
    {B : Sheaf (Jet U) CommRingCat.{u+1}} {φ : B ⟶ Struct U}
    (E : Stacks.Deformation.AlgebraExtension.{u+1,u+1,u+1} φ M)
    (d : Γ(V, ⊤) ≃+* E.extension.obj.obj (op (schemeEtaleObj U (𝟙 U))))
    (hd : ∀ x : Γ(V, ⊤), schemeEtaleRingEquiv U (𝟙 U) (j.appTop x) =
          (E.reduction.hom.app (op (schemeEtaleObj U (𝟙 U)))).hom (d x)) :
    let K := (ringedInverseImage (Morph j).geometric).obj (Struct V)
    ∃ i : E.extension ≅ K, i.hom ≫ (Morph j).structureMap = E.reduction := by
  intro K
  have : IsClosedImmersion j := hj.1
  have hsur : Function.Surjective j.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker j ⟨2, hj.2⟩).surj
  obtain ⟨t, ht, hb⟩ := affineObstruction_extension_sheaf_map j hsur hM E d hd
  let _ := Stacks.SheafOfModules.hasDerivedCategory
    (TauCeti.SheafOfModules.ringCatSheaf (Struct U))
  let s : K ⟶ Struct U := (Morph j).structureMap
  let N := cotangentKernelInQuotientRing.{u+1} s
  have hN : N.IsQuasicoherent := comparisonIdeal_isQuasicoherent_of_affine j hj
  obtain ⟨hs, hsq⟩ := squareZeroEtaleQuotient j hj
  obtain ⟨m, -, hinj, hr, hm⟩ := (cotangentSquareZeroKernel_existsUnique.{u+1} s hs hsq).exists
  let P : Stacks.Deformation.AlgebraExtension.{u+1,u+1,u+1} s N :=
    { extension := K
      reduction := s
      locallySurjective := hs
      squareZero := by
        intro Z
        rw [pow_two, eq_bot_iff, Ideal.mul_le]
        intro x hx y hy
        obtain ⟨x', rfl⟩ := (hr Z.unop x).mp (RingHom.mem_ker.mp hx)
        obtain ⟨y', rfl⟩ := (hr Z.unop y).mp (RingHom.mem_ker.mp hy)
        exact Ideal.mem_bot.mpr (hm Z.unop x' y')
      algebraMap := 𝟙 K
      algebraMap_reduction := Category.id_comp _
      kernelInclusion := m
      kernelZero := fun Z x => (hr Z.unop _).mpr ⟨x, rfl⟩
      kernelUniversal := by
        intro Z x hx
        obtain ⟨y, hy⟩ := (hr Z.unop x).mp hx
        exact ⟨y, hy, fun z hz => hinj Z.unop (hz.trans hy.symm)⟩ }
  let Q : Stacks.Deformation.AlgebraExtension.{u+1,u+1,u+1} s M :=
    { extension := E.extension
      reduction := E.reduction
      locallySurjective := E.locallySurjective
      squareZero := E.squareZero
      algebraMap := t
      algebraMap_reduction := ht
      kernelInclusion := E.kernelInclusion
      kernelZero := E.kernelZero
      kernelUniversal := E.kernelUniversal }
  have : IsIso t := affineObstruction_extension_iso_of_terminal hN hM P Q t ht
    (Category.id_comp _) hb
  exact ⟨(asIso t).symm, (IsIso.inv_comp_eq t).2 ht.symm⟩

end HodgeAtoms.Stack
