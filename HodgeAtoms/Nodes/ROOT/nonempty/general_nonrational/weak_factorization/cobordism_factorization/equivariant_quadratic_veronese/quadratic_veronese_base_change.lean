module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The canonical quadratic Veronese map commutes with pullback along any
scheme morphism, using the symmetric-square comparison on the target. -/
@[blueprint "quadratic_veronese_base_change"]
theorem quadraticVeroneseMap_baseChange {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) :
    let M : Y.Modules := (Scheme.Modules.pullback f).obj D.obj
    letI : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f D.obj
    let Df : QuasicoherentSheaf Y := ⟨M, inferInstance⟩
    let S : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj D.obj
    let N : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf 2).obj M
    let c : (Scheme.Modules.pullback f).obj S ≅ N :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj)
    Scheme.Modules.projectiveBundleMap f D.obj M (Iso.refl M).hom ≫
        quadraticVeroneseMap D =
      quadraticVeroneseMap Df ≫ Scheme.Modules.projectiveBundleMap f S N c.hom := by
  intro M Df S N c
  have hM : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f D.obj
  let Good : Type _ :=
    {V : Y.affineOpens // ∃ U : X.affineOpens, (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)}
  let 𝒰 : Scheme.OpenCover M.projectiveBundle :=
    { I₀ := Good
      X := fun i => (projectiveBundleFunctor M).obj i.1
      f := fun i => colimit.ι (projectiveBundleGluingData M).functor i.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => (projectiveBundleGluingData M).cover.map_prop i.1⟩
        obtain ⟨U, hUaff, hfxU, -⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
            (TopologicalSpace.Opens.mem_top (f (M.projectiveBundleπ x)))
        obtain ⟨V, hVaff, hxV, hVU⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
            (show M.projectiveBundleπ x ∈ f ⁻¹ᵁ U from hfxU)
        refine ⟨⟨⟨V, hVaff⟩, ⟨⟨U, hUaff⟩, hVU⟩⟩, ?_⟩
        have hxrange : x ∈ (projectiveBundleGluingData M).toBase ⁻¹'
            Set.range (Y.directedAffineCover.f ⟨V, hVaff⟩) :=
          ⟨⟨M.projectiveBundleπ x, hxV⟩, rfl⟩
        rwa [(projectiveBundleGluingData M).preimage_toBase_eq_range_ι ⟨V, hVaff⟩] at hxrange }
  refine 𝒰.hom_ext _ _ fun (i : Good) => ?_
  obtain ⟨V, U, hVU⟩ := i
  letI : Module Γ(X, (U : X.Opens)) Γ(D.obj, (U : X.Opens)) := ModuleCat.isModule _
  have h := Scheme.Modules.projectiveBundleMap_chart f D.obj M (Iso.refl M).hom U V hVU
  obtain ⟨m, hm, hs, hi⟩ := h
  have hm' : ∀ s, m s = f.pullbackSectionsLE D.obj (U : X.Opens) (V : Y.Opens) hVU s := by
    intro s
    exact hm s
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ quadraticVeroneseMap D) hi).trans <|
      (Category.assoc _ _ _).trans <|
        quadraticVeroneseMap_baseChange_chart f D U V hVU m hm' hs

end HodgeAtoms
