module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.pullback_stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.ideal_functional
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.tangent_kernel

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry Manifold ContDiff

namespace HodgeAtoms

/-- The derivative of a germ is additive in the tangent vector. -/
theorem germDerivFun_add_vector {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v v' : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α : Y.left.presheaf.stalk w.underlying) :
    germDerivFun d w (v + v') α = germDerivFun d w v α + germDerivFun d w v' α := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.left.presheaf α
  rw [← germDerivFun_eq d w _ _ U hU s rfl, ← germDerivFun_eq d w _ _ U hU s rfl,
    ← germDerivFun_eq d w _ _ U hU s rfl]
  exact map_add _ v v'

/-- The derivative of a germ is homogeneous in the tangent vector. -/
theorem germDerivFun_smul_vector {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y) (c : ℂ)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α : Y.left.presheaf.stalk w.underlying) :
    germDerivFun d w (c • v) α = c * germDerivFun d w v α := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.left.presheaf α
  rw [← germDerivFun_eq d w _ _ U hU s rfl, ← germDerivFun_eq d w _ _ U hU s rfl]
  exact map_smul _ c v

/-- Functionals `τ` on the conormal stalk forming the coordinates of a basis define linear
coordinates `c` on the tangent space of `X` at a point of `Z`: the derivative along `v` of a
function vanishing on `Z` is the combination of the values of the `τ` on its conormal class with
coefficients `c v`. These coordinates are unique, and they vanish exactly on the vectors tangent
to `Z`. -/
theorem exists_normal_coordinates {X Z : Over (Spec (CommRingCat.of ℂ))} (i : Z ⟶ X) (d m : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension m Z.hom]
    [IsClosedImmersion i.left] {M : Z.left.Modules}
    (e : (Scheme.Modules.pullback i.left).obj i.left.ker.sheaf ≅ M) (z : ComplexPoint Z) {r : ℕ}
    (τ : Fin r → (M.presheaf.stalk z.underlying →ₗ[Z.left.presheaf.stalk z.underlying]
      Z.left.presheaf.stalk z.underlying))
    (hτ : ∃ b : Fin r → M.presheaf.stalk z.underlying,
      (∀ k l, τ k (b l) = if k = l then 1 else 0) ∧ ∀ x, x = ∑ k, τ k x • b k) :
    ∃ c : TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z) →ₗ[ℂ] (Fin r → ℂ),
      (∀ v (V : X.left.Opens) (hz : z.underlying ∈ i.left ⁻¹ᵁ V) (s : Γ(i.left.ker.sheaf, V)),
        germDerivFun d (Point.map i z) v (X.left.presheaf.germ V (Point.map i z).underlying hz
            (Scheme.Modules.Hom.app i.left.ker.sheafι V s)) =
          ∑ k, z.stalkHom (τ k (M.presheaf.germ (i.left ⁻¹ᵁ V) z.underlying hz
            (pullbackSection i.left i.left.ker.sheaf e V s))) * c v k) ∧
      (∀ v (w : Fin r → ℂ),
        (∀ (V : X.left.Opens) (hz : z.underlying ∈ i.left ⁻¹ᵁ V) (s : Γ(i.left.ker.sheaf, V)),
          germDerivFun d (Point.map i z) v (X.left.presheaf.germ V (Point.map i z).underlying hz
              (Scheme.Modules.Hom.app i.left.ker.sheafι V s)) =
            ∑ k, z.stalkHom (τ k (M.presheaf.germ (i.left ⁻¹ᵁ V) z.underlying hz
              (pullbackSection i.left i.left.ker.sheaf e V s))) * w k) → w = c v) ∧
      ∀ v, c v = 0 ↔ ∃ u : TangentSpace 𝓘(ℂ, Fin m → ℂ) z,
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) (Point.map i : ComplexPoint Z → ComplexPoint X)
          z u = v := by
  obtain ⟨b, hb1, hb2⟩ := hτ
  choose δ hδ1 hδ2 using fun v => exists_conormal_functional i d e z v
  have hexp : ∀ v x, δ v x = ∑ k, z.stalkHom (τ k x) * δ v (b k) := by
    intro v x
    conv_lhs => rw [hb2 x, map_sum]
    exact Finset.sum_congr rfl fun k _ => hδ1 v _ _
  have huniq : ∀ v (w : Fin r → ℂ),
      (∀ (V : X.left.Opens) (hz : z.underlying ∈ i.left ⁻¹ᵁ V) (s : Γ(i.left.ker.sheaf, V)),
        germDerivFun d (Point.map i z) v (X.left.presheaf.germ V (Point.map i z).underlying hz
            (Scheme.Modules.Hom.app i.left.ker.sheafι V s)) =
          ∑ k, z.stalkHom (τ k (M.presheaf.germ (i.left ⁻¹ᵁ V) z.underlying hz
            (pullbackSection i.left i.left.ker.sheaf e V s))) * w k) →
      w = fun k => δ v (b k) := by
    intro v w hw
    funext l
    obtain ⟨V, hz, s, hs⟩ := exists_germ_pullbackSection_eq i.left i.left.ker.sheaf e z.underlying
      (i.left.stalkMap_surjective z.underlying) (b l)
    have h := (hδ2 v V hz s).trans (hw V hz s)
    rw [hs] at h
    rw [h, Finset.sum_eq_single l]
    · rw [hb1, ite_eq_left rfl, map_one, one_mul]
    · intro k _ hk
      rw [hb1, ite_eq_right hk, map_zero, zero_mul]
    · exact fun hl => absurd (Finset.mem_univ l) hl
  have hval : ∀ v (V : X.left.Opens) (hz : z.underlying ∈ i.left ⁻¹ᵁ V)
      (s : Γ(i.left.ker.sheaf, V)),
      germDerivFun d (Point.map i z) v (X.left.presheaf.germ V (Point.map i z).underlying hz
          (Scheme.Modules.Hom.app i.left.ker.sheafι V s)) =
        ∑ k, z.stalkHom (τ k (M.presheaf.germ (i.left ⁻¹ᵁ V) z.underlying hz
          (pullbackSection i.left i.left.ker.sheaf e V s))) * δ v (b k) :=
    fun v V hz s => (hδ2 v V hz s).symm.trans (hexp v _)
  let c : TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun v k => δ v (b k)
      map_add' := fun v v' => by
        refine (huniq (v + v') ((fun k => δ v (b k)) + fun k => δ v' (b k)) ?_).symm
        intro V hz s
        rw [germDerivFun_add_vector, hval, hval, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => (mul_add _ _ _).symm
      map_smul' := fun a v => by
        refine (huniq (a • v) (a • fun k => δ v (b k)) ?_).symm
        intro V hz s
        rw [germDerivFun_smul_vector, hval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨c, hval, huniq, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · refine exists_tangent_of_ideal_differentials_eq_zero i d m z v fun α hα => ?_
    obtain ⟨V, hz, s, rfl⟩ := exists_ideal_section_germ_eq i.left z.underlying α hα
    refine (hval v V hz s).trans (Finset.sum_eq_zero fun k _ => ?_)
    exact (congrArg _ (congrFun hv k)).trans (mul_zero _)
  · rintro ⟨u, rfl⟩
    refine (huniq _ 0 fun V hz s => ?_).symm
    rw [germDerivFun_mfderiv_map]
    have h0 : i.left.stalkMap z.underlying (X.left.presheaf.germ V (Point.map i z).underlying hz
        (Scheme.Modules.Hom.app i.left.ker.sheafι V s)) = 0 := by
      refine (Scheme.Hom.germ_stalkMap_apply i.left V z.underlying hz _).trans ?_
      rw [app_sheafι_ker_eq_zero, map_zero]
    rw [h0]
    have h1 := germDerivFun_add m z u 0 0
    rw [add_zero] at h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact left_eq_add.mp h1

/-- Near a point the coordinates of a frame come from local equations: there are functions
vanishing on `Z` whose conormal classes are dual to the frame at every nearby point. -/
theorem exists_dual_local_equations {X Z : Scheme.{0}} (f : Z ⟶ X) [IsClosedImmersion f]
    {M : Z.Modules} (e : (Scheme.Modules.pullback f).obj f.ker.sheaf ≅ M) (U : Z.Opens) {r : ℕ}
    (τ : ∀ z : Z, z ∈ U → Fin r → (M.presheaf.stalk z →ₗ[Z.presheaf.stalk z] Z.presheaf.stalk z))
    (hA : ∀ z hz, ∃ b : Fin r → M.presheaf.stalk z,
      (∀ k l, τ z hz k (b l) = if k = l then 1 else 0) ∧ ∀ x, x = ∑ k, τ z hz k x • b k)
    (hC : ∀ (W : Z.Opens) (hW : W ≤ U) (s : Γ(M, W)) (k : Fin r), ∃ g : Γ(Z, W),
      ∀ (z : Z) (hz : z ∈ W), τ z (hW hz) k (M.presheaf.germ W z hz s) = Z.presheaf.germ W z hz g)
    (z₀ : Z) (hz₀ : z₀ ∈ U) :
    ∃ (V : X.Opens) (_ : z₀ ∈ f ⁻¹ᵁ V) (hV : f ⁻¹ᵁ V ≤ U) (s : Fin r → Γ(f.ker.sheaf, V)),
      ∀ (z : Z) (hz : z ∈ f ⁻¹ᵁ V) (k l : Fin r), τ z (hV hz) k (M.presheaf.germ (f ⁻¹ᵁ V) z hz
        (pullbackSection f f.ker.sheaf e V (s l))) = if k = l then 1 else 0 := by
  classical
  have hind : ∀ W : Z.Opens, ∃ O : X.Opens, f ⁻¹ᵁ O = W := fun W => by
    obtain ⟨O, hO, hOW⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
    exact ⟨⟨O, hO⟩, Opens.ext hOW⟩
  obtain ⟨b, hb1, -⟩ := hA z₀ hz₀
  choose V hzV s hs using fun l => exists_germ_pullbackSection_eq f f.ker.sheaf e z₀
    (f.stalkMap_surjective z₀) (b l)
  obtain ⟨O, hO⟩ := hind U
  let V₁ : X.Opens := (⨅ l, V l) ⊓ O
  have hV₁l : ∀ l, V₁ ≤ V l := fun l => inf_le_left.trans (iInf_le V l)
  have hV₁U : f ⁻¹ᵁ V₁ ≤ U := fun y hy => hO ▸ (show y ∈ f ⁻¹ᵁ O from hy.2)
  have hz₁ : z₀ ∈ f ⁻¹ᵁ V₁ := by
    refine ⟨?_, (show z₀ ∈ f ⁻¹ᵁ O from hO ▸ hz₀)⟩
    have : f z₀ ∈ ((⨅ l, V l : X.Opens) : Set X) := by
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.mpr hzV
    exact this
  choose g hg using fun k l => hC (f ⁻¹ᵁ V₁) hV₁U (pullbackSection f f.ker.sheaf e V₁
    (f.ker.sheaf.presheaf.map (homOfLE (hV₁l l)).op (s l))) k
  have hg₀ : ∀ k l, Z.presheaf.germ (f ⁻¹ᵁ V₁) z₀ hz₁ (g k l) =
      Z.presheaf.germ (f ⁻¹ᵁ V₁) z₀ hz₁ (if k = l then 1 else 0) := by
    intro k l
    rw [← hg k l z₀ hz₁, germ_pullbackSection_res f f.ker.sheaf e (hV₁l l) (s l) z₀ hz₁]
    refine (congrArg (τ z₀ hz₀ k) (hs l)).trans ((hb1 k l).trans ?_)
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  choose W hzW i₁ i₂ hW using fun k l => Z.presheaf.germ_eq z₀ hz₁ hz₁ _ _ (hg₀ k l)
  obtain ⟨O', hO'⟩ := hind (⨅ k, ⨅ l, W k l)
  have hz₀O' : z₀ ∈ f ⁻¹ᵁ O' := by
    rw [hO']
    have : z₀ ∈ ((⨅ k, ⨅ l, W k l : Z.Opens) : Set Z) := by
      rw [Opens.coe_iInf]
      refine Set.mem_iInter.mpr fun k => ?_
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.mpr (hzW k)
    exact this
  let V₂ : X.Opens := V₁ ⊓ O'
  refine ⟨V₂, ⟨hz₁, hz₀O'⟩, fun y hy => hV₁U hy.1, fun l =>
    f.ker.sheaf.presheaf.map (homOfLE (inf_le_left.trans (hV₁l l) : V₂ ≤ V l)).op (s l),
    fun z hz k l => ?_⟩
  have hz1 : z ∈ f ⁻¹ᵁ V₁ := hz.1
  have hzkl : z ∈ W k l := by
    have h : z ∈ (⨅ k, ⨅ l, W k l : Z.Opens) := hO' ▸ (show z ∈ f ⁻¹ᵁ O' from hz.2)
    exact (iInf_le (fun l => W k l) l) ((iInf_le (fun k => ⨅ l, W k l) k) h)
  rw [germ_pullbackSection_res f f.ker.sheaf e _ (s l) z hz,
    ← germ_pullbackSection_res f f.ker.sheaf e (hV₁l l) (s l) z hz1]
  refine (hg k l z hz1).trans ?_
  have h1 := congrArg (Z.presheaf.germ (W k l) z hzkl) (hW k l)
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h1
  refine h1.trans ?_
  split_ifs
  · exact map_one _
  · exact map_zero _

end HodgeAtoms
