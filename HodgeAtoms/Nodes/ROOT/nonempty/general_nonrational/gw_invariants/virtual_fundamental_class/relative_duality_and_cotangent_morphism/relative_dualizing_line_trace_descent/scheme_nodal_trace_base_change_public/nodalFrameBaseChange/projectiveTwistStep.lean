module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projChartDefs.api
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

/-- The twisting-sheaf base change map sends the pulled-back standard generator to the
base-changed standard generator. -/
theorem projTwist_twist_gen
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hθ : ∀ m : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ m))
    (i : Fin (n + 1))
    (hle : projChartU n b' i ≤
      (Proj.map ψ hψ) ⁻¹ᵁ projChartU n b i) :
    (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)).hom.val.app
      (op (projChartU n b' i))
      ((Proj.map ψ hψ).pullbackSectionsLE
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))
        (projChartU n b i) (projChartU n b' i) hle (projChartGen n b i)) =
      projChartGen n b' i := by
  let h := Proj.map ψ hψ
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let T' := Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))
  let U := projChartU n b i
  let U' := projChartU n b' i
  let θ := Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))
  let s := h.pullbackSections T U (projChartGen n b i)
  have hnat : (ConcreteCategory.hom (Scheme.Modules.Hom.app θ U'))
      (((pullback h).obj T).presheaf.map (homOfLE hle).op s) =
      T'.presheaf.map (homOfLE hle).op ((ConcreteCategory.hom (Scheme.Modules.Hom.app θ (h ⁻¹ᵁ U))) s) :=
    Scheme.Modules.Hom.naturality_apply θ (homOfLE hle) s
  have hval : (ConcreteCategory.hom (Scheme.Modules.Hom.app θ (h ⁻¹ᵁ U))) s =
      Proj.twistingSheaf.comap ψ hψ (U := U) Set.Subset.rfl (projChartGen n b i) := by
    dsimp only [θ, s, h, T, U]
    exact Proj.pullbackTwistingSheafMap_app_pullbackSections ψ hψ (-(n + 1 : ℤ)) U
      (projChartGen n b i)
  have hcomap : Proj.twistingSheaf.comap ψ hψ (V := U') (U := U)
      (fun _ hy => hle hy) (projChartGen n b i) =
      projChartGen n b' i := by
    have hle' : (projChartU n b' i).carrier ⊆
        (ProjectiveSpectrum.comap ψ hψ) ⁻¹' (projChartU n b i).carrier :=
      fun _ hy => hle hy
    have hspow : SymmetricAlgebra.ι R M (b (ULift.up i)) ^ (n + 1) ∈
        homogeneousSubmodule R M (n + 1) := by
      simpa using SetLike.pow_mem_graded (n + 1)
        (ι_mem_homogeneousSubmodule R M (b (ULift.up i)))
    have hU : projChartU n b i ≤ Proj.basicOpen (homogeneousSubmodule R M)
        (SymmetricAlgebra.ι R M (b (ULift.up i)) ^ (n + 1)) := by
      dsimp only [projChartU]
      rw [Proj.basicOpen_pow _ _ _ (by omega)]
    have h := Proj.twistingSheaf.comap_const (f := ψ) (hf := hψ)
      (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
      (h := by push_cast; omega) (r := 1)
      (s := SymmetricAlgebra.ι R M (b (ULift.up i)) ^ (n + 1))
      (hr := SetLike.GradedOne.one_mem) (hs := hspow)
      (U := projChartU n b i) (hU := hU)
      (V := projChartU n b' i) (hUV := hle')
    have hden : ψ (SymmetricAlgebra.ι R M (b (ULift.up i)) ^ (n + 1)) =
        SymmetricAlgebra.ι R' M' (b' (ULift.up i)) ^ (n + 1) := by
      rw [map_pow, hψb]
    dsimp only [projChartGen] at h ⊢
    rw [h]
    simp only [map_one, hden]
  dsimp only [θ]
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  change (ConcreteCategory.hom (Scheme.Modules.Hom.app
      (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) U'))
      ((((pullback h).obj T).presheaf.map (homOfLE hle).op) s) = projChartGen n b' i
  rw [hnat]
  rw [show (ConcreteCategory.hom (Scheme.Modules.Hom.app
      (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (h ⁻¹ᵁ U))) s =
      Proj.twistingSheaf.comap ψ hψ (U := U) Set.Subset.rfl (projChartGen n b i) from hval]
  dsimp only [T']
  refine (Proj.twistingSheaf.res_comap (f := ψ) (hf := hψ) (n := -(n + 1 : ℤ))
    (U := projChartU n b i) (V := h ⁻¹ᵁ projChartU n b i)
    (hUV := Set.Subset.rfl) (V' := projChartU n b' i) (i := homOfLE hle) (s := projChartGen n b i)).trans ?_
  exact hcomap

end HodgeAtoms
