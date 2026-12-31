module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle
public import StacksFrontier.Deformation.AlgebraExtension.ExtClass
public import StacksFrontier.Deformation.AlgebraExtension.BaseRestriction
public import StacksFrontier.Deformation.AlgebraExtension.PushoutFunctor
import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentHocolim
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedComplex
import StacksFrontier.Deformation.RingThickening.CotangentObstructionClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.tower_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.self_extension

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Deformation (AlgebraExtension)
namespace HodgeAtoms.Stack
universe u
theorem affineObstruction_universal_class
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (φ : A ⟶ B)
    [hd : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (M : SheafOfModules.{u} (ringCatSheaf B))  (P : AlgebraExtension φ M) (N : SheafOfModules.{u} (ringCatSheaf B))
    (h : ∀ Q : AlgebraExtension φ N, ∃! f : M ⟶ N, Nonempty (AlgebraExtension.MapAlong f P Q)) :
    let _ : HasDerivedCategory.{u} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
    Function.Bijective (fun f : M ⟶ N => AlgebraExtension.extOneMap f P.extClass) := by
  let _ : HasDerivedCategory.{u} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
  constructor
  · intro f g hfg
    have hf := AlgebraExtension.pushoutAlongι f P
    have hg := AlgebraExtension.pushoutAlongι g P
    obtain ⟨e⟩ := AlgebraExtension.nonempty_iso_of_extClass_eq
      ((AlgebraExtension.extClass_mapAlong hf).trans
        (hfg.trans (AlgebraExtension.extClass_mapAlong hg).symm))
    exact (h _).unique ⟨hf.comp e.hom (Category.comp_id f)⟩ ⟨hg⟩
  · intro z
    obtain ⟨Q, rfl⟩ := AlgebraExtension.exists_extClass_eq (a := φ) (M := N) z
    obtain ⟨f, ⟨α⟩, -⟩ := h Q
    exact ⟨f, (AlgebraExtension.extClass_mapAlong α).symm⟩

theorem affineObstruction_full_restriction
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (φ : A ⟶ B)
    [hd : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (M : SheafOfModules.{u} (ringCatSheaf B)) :
  let F := DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf B)) 0 ⋙
    shiftFunctor _ (1 : ℤ)
  ∀ ξ : (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf B))).obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J φ) ⟶ F.obj M,
    ∃ (E : AlgebraExtension φ M) (x : (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf B))).obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J E.reduction) ⟶ F.obj M),
      (∀ N, Function.Bijective (fun f : M ⟶ N => x ≫ F.map f)) ∧
      ((DerivedCategory.Q (C := SheafOfModules (ringCatSheaf B))).map
        (eqToHom (congrArg (Stacks.CategoryTheory.Sheaf.cotangentComplex _) E.algebraMap_reduction.symm) ≫
          Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase _ E.algebraMap E.reduction)) ≫ x = ξ := by
  let _ : HasDerivedCategory.{u} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hd
  let _ : HasDerivedCategory.{u} (Stacks.CategoryTheory.Sheaf.targetModules.{u,u,u} J B) := hd
  intro F ξ
  have hb : ∀ {D : Sheaf J CommRingCat.{u}} (r : D ⟶ B)
      (N : SheafOfModules.{u} (ringCatSheaf B)),
      Function.Bijective (fun z : AlgebraExtension.ExtOne r N =>
        DerivedCategory.Q.map (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u,u,u} J r) ≫ z) := by
    intro D r N
    let c := Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u,u,u} J r
    let t := DerivedCategory.TStructure.t (C := SheafOfModules.{u} (ringCatSheaf B))
    have hc : IsIso ((t.truncGE (-1)).map (DerivedCategory.Q.map c)) :=
      (Stacks.PseudoCoherentHocolim.isIso_truncGE_map_iff _ _).2 fun i hi =>
        Stacks.CategoryTheory.isIso_homologyFunctor_map_Q_map c i
          (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison_isIso_homologyMap.{u,u,u} J r i hi)
    have hN : t.IsGE (F.obj N) (-1) := t.isGE_shift ((DerivedCategory.singleFunctor _ 0).obj N) 0 1 (-1) (by decide)
    exact Stacks.bijective_comp_of_isIso_truncGE (C := SheafOfModules.{u} (ringCatSheaf B))
      (Z := F.obj N) (DerivedCategory.Q.map c) (-1)
  obtain ⟨z, hz⟩ := (hb φ M).2 ξ
  obtain ⟨P, rfl⟩ := Stacks.Deformation.AlgebraExtension.exists_extClass_eq (a := φ) (M := M) z
  obtain ⟨E, he, ⟨α⟩⟩ := affineObstruction_self_extension P
  let c := Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u,u,u} J P.reduction
  refine ⟨P, DerivedCategory.Q.map c ≫ E.extClass, ?_, ?_⟩
  · intro N
    have hn := (hb P.reduction N).comp (affineObstruction_universal_class P.reduction M E N (he N))
    have hfun : (fun f : M ⟶ N => (DerivedCategory.Q.map c ≫ E.extClass) ≫ F.map f) =
        (fun f : M ⟶ N => DerivedCategory.Q.map c ≫ E.extClass ≫ F.map f) := by
      funext f
      exact Category.assoc _ _ _
    erw [hfun]
    exact hn
  · have hcast : ∀ {ψ : A ⟶ B} (h : φ = ψ),
        DerivedCategory.Q.map (eqToHom (congrArg
          (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J) h)) ≫
        DerivedCategory.Q.map (Stacks.CategoryTheory.Sheaf.canonicalNaiveComparison.{u,u,u} J ψ) ≫
        (h ▸ P : AlgebraExtension ψ M).extClass = ξ := by
      intro ψ h
      subst ψ
      simpa using hz
    have hα := AlgebraExtension.extClass_mapAlong α
    have ha : (P.algebraMap_reduction.symm ▸ P : AlgebraExtension (P.algebraMap ≫ P.reduction) M).extClass = (E.restrictAlong P.algebraMap).extClass := by
      rw [hα]
      change _ ≫ ((DerivedCategory.singleFunctor _ 0).map (𝟙 _))⟦(1 : ℤ)⟧' = _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have hh := hcast P.algebraMap_reduction.symm
    rw [ha, affineObstruction_tower_class P.reduction M P.algebraMap E] at hh
    erw [CategoryTheory.Functor.map_comp, Category.assoc]
    exact hh

end HodgeAtoms.Stack
