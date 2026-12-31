module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.atlas_frame_vector
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.dual_stalk
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.FittingIdealStalkBasis

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- The two models of the stalk of a sheaf of modules are the same module. -/
private theorem exists_stalkModelEquiv {Y : Scheme.{0}} (E : Y.Modules) (z : Y) :
    ∃ θ : (Stacks.Duality.modulesStalkFunctor z).obj E ≃ₗ[Y.presheaf.stalk z] E.presheaf.stalk z,
      ∀ (U : Y.Opens) (hz : z ∈ U) (s : Γ(E, U)),
        θ (Stacks.AlgebraicGeometry.Scheme.Modules.stalkGerm E z U hz s) =
          E.presheaf.germ U z hz s := by
  let θ : (Stacks.Duality.modulesStalkFunctor z).obj E ≃+ E.presheaf.stalk z :=
    AddEquiv.refl (E.presheaf.stalk z)
  have hθ : ∀ (U : Y.Opens) (hz : z ∈ U) (s : Γ(E, U)),
      θ (Stacks.AlgebraicGeometry.Scheme.Modules.stalkGerm E z U hz s) =
        E.presheaf.germ U z hz s := fun _ _ _ => rfl
  refine ⟨θ.toLinearEquiv fun c x => ?_, hθ⟩
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf c
  obtain ⟨V, hV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq E.presheaf (θ x)
  have hx : x = Stacks.AlgebraicGeometry.Scheme.Modules.stalkGerm E z V hV s :=
    θ.injective (hs.symm.trans (hθ V hV s).symm)
  have hW : z ∈ U ⊓ V := ⟨hU, hV⟩
  have hxW : x = Stacks.AlgebraicGeometry.Scheme.Modules.stalkGerm E z (U ⊓ V) hW
      (E.presheaf.map (homOfLE inf_le_right).op s) :=
    hx.trans (Stacks.AlgebraicGeometry.Scheme.Modules.stalkGerm_map E z inf_le_right hW s).symm
  rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE inf_le_left : U ⊓ V ⟶ U) z hW a, hxW,
    ← Stacks.AlgebraicGeometry.Scheme.Modules.germAddHom_smul_modulesStalk E z (U ⊓ V) hW,
    hθ, hθ]
  exact Scheme.Modules.germ_smul E z (U ⊓ V) hW _ _

/-- The germs of the vectors of a frame form a basis of the stalk. -/
theorem exists_basis_germ_atlasFrameVector {Y : Over (Spec (CommRingCat.of ℂ))} {r : ℕ}
    {E : Y.left.Modules} (a : TopologicalVectorBundleOnPointsAtlas Y r E) (i : a.I) (z : Y.left)
    (hz : z ∈ a.X i) :
    ∃ β : Module.Basis (Fin r) (Y.left.presheaf.stalk z) (E.presheaf.stalk z),
      ∀ k, β k = E.presheaf.germ (a.X i) z hz (atlasFrameVector a i le_rfl k) := by
  obtain ⟨c, hc⟩ := exists_basis_atlasFrameVector a i (le_refl (a.X i))
  obtain ⟨β, hβ, -⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.exists_stalkBasis E hz c
    fun V hVU => by
      obtain ⟨b, hbV⟩ := exists_basis_atlasFrameVector a i hVU
      refine ⟨b, fun k => (hbV k).trans ?_⟩
      refine (atlasFrameVector_restrict a i le_rfl hVU k).symm.trans ?_
      exact congrArg (E.presheaf.map (homOfLE hVU).op) (hc k).symm
  obtain ⟨θ, hθ⟩ := exists_stalkModelEquiv E z
  refine ⟨β.map θ, fun k => ?_⟩
  refine (Module.Basis.map_apply β θ k).trans ((congrArg θ (hβ k)).trans ((hθ _ _ _).trans ?_))
  exact congrArg (E.presheaf.germ (a.X i) z hz) (hc k)

/-- Frames of the dual of a finitely presented sheaf `M` with finite free stalks, read as
functionals on the stalks of `M`: at each point they are the coordinates of a basis, two frames
are related by their transition matrix, and the values on a section are regular functions. -/
theorem exists_frameFunctionals {Y : Over (Spec (CommRingCat.of ℂ))} (M E : Y.left.Modules) [M.IsFinitePresentation]
    (hfree : ∀ z : Y.left, Module.Free (Y.left.presheaf.stalk z) (M.presheaf.stalk z))
    (hfin : ∀ z : Y.left, Module.Finite (Y.left.presheaf.stalk z) (M.presheaf.stalk z))
    (ε : E ≅ SheafOfModules.dual M) {r : ℕ} (a : TopologicalVectorBundleOnPointsAtlas Y r E) :
    ∃ τ : ∀ (i : a.I) (z : Y.left), z ∈ a.X i → Fin r →
        (M.presheaf.stalk z →ₗ[Y.left.presheaf.stalk z] Y.left.presheaf.stalk z),
      (∀ i z hz, ∃ m : Fin r → M.presheaf.stalk z,
        (∀ k l, τ i z hz k (m l) = if k = l then 1 else 0) ∧
          ∀ x, x = ∑ k, τ i z hz k x • m k) ∧
      (∀ (i j : a.I) (G : Matrix (Fin r) (Fin r) Γ(Y.left, a.X i ⊓ a.X j)),
        (∀ k, atlasFrameVector a i inf_le_left k =
          ∑ l, G l k • atlasFrameVector a j inf_le_right l) →
        ∀ (z : Y.left) (hz : z ∈ a.X i ⊓ a.X j) (k : Fin r) (x : M.presheaf.stalk z),
          τ i z hz.1 k x = ∑ l, Y.left.presheaf.germ (a.X i ⊓ a.X j) z hz (G l k) * τ j z hz.2 l x) ∧
      ∀ (i : a.I) (W : Y.left.Opens) (hW : W ≤ a.X i) (s : Γ(M, W)) (k : Fin r), ∃ g : Γ(Y.left, W),
        ∀ (z : Y.left) (hz : z ∈ W), τ i z (hW hz) k (M.presheaf.germ W z hz s) =
          Y.left.presheaf.germ W z hz g := by
  obtain ⟨ν, hν⟩ := exists_dualStalkEquiv M E ε
  let gE (i : a.I) (z : Y.left) (hz : z ∈ a.X i) (k : Fin r) : E.presheaf.stalk z :=
    E.presheaf.germ (a.X i) z hz (atlasFrameVector a i le_rfl k)
  refine ⟨fun i z hz k => ν z (gE i z hz k), ?_, ?_, ?_⟩
  · intro i z hz
    haveI := hfree z
    haveI := hfin z
    obtain ⟨β, hβ⟩ := exists_basis_germ_atlasFrameVector a i z hz
    obtain ⟨m, hm1, hm2⟩ := exists_dual_family (ν z) β
    refine ⟨m, fun k l => ?_, fun x => ?_⟩
    · rw [← hm1 k l]
      exact congrArg (fun y => ν z y (m l)) (hβ k).symm
    · refine (hm2 x).trans (Finset.sum_congr rfl fun k _ => ?_)
      exact congrArg (fun y => ν z y x • m k) (hβ k)
  · intro i j G hG z hz k x
    have hres : ∀ (i' : a.I) (f : a.X i ⊓ a.X j ≤ a.X i') (l : Fin r),
        gE i' z (f hz) l =
          E.presheaf.germ (a.X i ⊓ a.X j) z hz (atlasFrameVector a i' f l) := by
      intro i' f l
      refine (TopCat.Presheaf.germ_res_apply E.presheaf (homOfLE f) z hz _).symm.trans ?_
      exact congrArg _ (atlasFrameVector_restrict a i' le_rfl f l)
    have hrel : gE i z hz.1 k = ∑ l, Y.left.presheaf.germ (a.X i ⊓ a.X j) z hz (G l k) • gE j z hz.2 l := by
      refine (hres i inf_le_left k).trans ?_
      rw [hG k, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine (Scheme.Modules.germ_smul E z (a.X i ⊓ a.X j) hz _ _).trans ?_
      exact congrArg _ (hres j inf_le_right l).symm
    change ν z (gE i z hz.1 k) x = _
    rw [hrel, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  · intro i W hW s k
    obtain ⟨g, hg⟩ := hν (a.X i) (atlasFrameVector a i le_rfl k) W hW s
    exact ⟨g, fun z hz => hg z (hW hz) hz⟩

end HodgeAtoms
