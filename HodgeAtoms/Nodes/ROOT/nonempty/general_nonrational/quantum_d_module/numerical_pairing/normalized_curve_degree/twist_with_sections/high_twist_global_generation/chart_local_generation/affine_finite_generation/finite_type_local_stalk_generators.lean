module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_local_stalk_generators"]
lemma affine_finite_generation_finite_type_local_stalk_generators
    {X : Scheme} (F : X.Modules) [F.IsQuasicoherent]
    (hF : F.IsFiniteType) :
    ∀ y : X, ∃ (W : X.Opens) (_hy : (y : X) ∈ W) (r : ℕ)
      (s : Fin r → (F.restrict W.ι).sections),
      ∀ z : W,
        Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat z).map
            (AlgebraicGeometry.Scheme.Modules.Hom.mapPresheaf
              ((SheafOfModules.freeHomEquiv (F.restrict W.ι) (I := ULift (Fin r))).symm
                (fun i => s i.down)))) := by
  set_option backward.isDefEq.respectTransparency false in
    classical
    have hFiniteType := hF
    obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
    have hcov := (Opens.coversTop_iff (U := σ.X)).mp σ.coversTop
    intro y
    obtain ⟨i, hi⟩ : ∃ i, y ∈ σ.X i :=
      TopologicalSpace.Opens.mem_iSup.mp
        (hcov.symm ▸ TopologicalSpace.Opens.mem_top y : y ∈ ⨆ i, σ.X i)
    let W : X.Opens := σ.X i
    let Φ := (AlgebraicGeometry.Scheme.Modules.overEquiv W).functor
    have hPreserves : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} Φ :=
      (AlgebraicGeometry.Scheme.Modules.overEquiv W).toAdjunction.leftAdjoint_preservesColimits
    have hGeneratorsFinite := hσ.isFiniteType i
    let G := ((σ.generators i).map Φ
      (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit W X.ringCatSheaf).symm).ofEpi
      ((AlgebraicGeometry.Scheme.Modules.overFunctorEquiv W).app F).hom
    let : Fintype G.I := Fintype.ofFinite G.I
    let r := Fintype.card G.I
    let e : ULift (Fin r) ≃ G.I := Equiv.ulift.trans (Fintype.equivFin G.I).symm
    let s : Fin r → (F.restrict W.ι).sections := fun j => G.s (e ⟨j⟩)
    let φ := (SheafOfModules.freeHomEquiv (F.restrict W.ι) (I := ULift (Fin r))).symm
      (fun j => s j.down)
    have hφ : φ = SheafOfModules.freeMap e ≫ G.π := by
      apply (SheafOfModules.freeHomEquiv _).injective
      funext j
      simp [φ, s, SheafOfModules.freeHomEquiv_comp_apply,
        SheafOfModules.freeHomEquiv_freeMap,
        SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
    have hFreeEpi : Epi (SheafOfModules.freeMap (R := W.toScheme.ringCatSheaf) e) := by
      have hMapEpi : Epi
          ((SheafOfModules.freeFunctor (R := W.toScheme.ringCatSheaf)).map e.toIso.hom) :=
        inferInstance
      simpa only [SheafOfModules.freeFunctor_obj, SheafOfModules.freeFunctor_map,
        Equiv.toIso, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using hMapEpi
    have hPhiEpi : Epi φ := by
      rw [hφ]
      infer_instance
    refine ⟨W, hi, r, s, ?_⟩
    intro z
    let ψ := (SheafOfModules.toSheaf W.toScheme.ringCatSheaf).map φ
    have hPsiEpi : Epi ψ := by
      dsimp [ψ]
      infer_instance
    exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks ψ.hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi ψ).mpr inferInstance) z

end HodgeAtoms
