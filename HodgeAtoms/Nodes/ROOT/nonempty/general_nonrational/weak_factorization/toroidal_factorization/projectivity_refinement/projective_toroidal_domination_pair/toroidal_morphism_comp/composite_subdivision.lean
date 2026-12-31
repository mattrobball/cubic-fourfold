module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_face_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.canonical_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.stratum_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.subdivision_of_cone_fans
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import TauCeti.Geometry.Toric.Algebraic.Cone.Basic

/-!
# The subdivision describing a composite of realizations
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The rays of the image of a cone under an injective linear map are the images of its rays. -/
private theorem exists_toricRay_map_equiv {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (f : V →ₗ[ℝ] V') (hf : Function.Injective f)
    (σ : PointedCone ℝ V) (τ : PointedCone ℝ V') (hτ : τ = PointedCone.map f σ) :
    ∃ e : ToricRay σ ≃ ToricRay τ, ∀ ρ, (e ρ).toPointedCone = PointedCone.map f ρ.toPointedCone := by
  subst hτ
  have hfin (ρ : PointedCone ℝ V) :
      Module.finrank ℝ (Submodule.span ℝ ((PointedCone.map f ρ : PointedCone ℝ V') : Set V')) =
        Module.finrank ℝ (Submodule.span ℝ (ρ : Set V)) := by
    have h1 : Submodule.span ℝ ((PointedCone.map f ρ : PointedCone ℝ V') : Set V') =
        (Submodule.span ℝ (ρ : Set V)).map f := by
      rw [Submodule.map_span]
      rfl
    rw [h1]
    exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm
  let F (ρ : ToricRay σ) : ToricRay (PointedCone.map f σ) :=
    ⟨⟨PointedCone.map f ρ.toPointedCone, ρ.val.isFaceOf.map f hf⟩, (hfin _).trans ρ.2⟩
  have hF : Function.Injective F := by
    intro ρ ρ' h
    have h1 : PointedCone.map f ρ.toPointedCone = PointedCone.map f ρ'.toPointedCone :=
      congrArg (fun κ : ToricRay (PointedCone.map f σ) => κ.toPointedCone) h
    exact ToricRay.toPointedCone_injective (Submodule.map_injective_of_injective
      (f := f.restrictScalars {c : ℝ // 0 ≤ c}) hf h1)
  have hFs : Function.Surjective F := by
    intro κ
    let ρ₀ : PointedCone ℝ V := PointedCone.comap f κ.toPointedCone
    have h1 : PointedCone.map f ρ₀ = κ.toPointedCone := by
      refine le_antisymm (Submodule.map_comap_le _ _) fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := κ.val.isFaceOf.le hx
      exact ⟨y, hx, rfl⟩
    have h2 : ρ₀.IsFaceOf σ :=
      PointedCone.IsFaceOf.of_map_injective hf (h1.symm ▸ κ.val.isFaceOf)
    have h3 : Module.finrank ℝ (Submodule.span ℝ (ρ₀ : Set V)) = 1 := by
      rw [← hfin, h1]
      exact κ.2
    refine ⟨⟨⟨ρ₀, h2⟩, h3⟩, ToricRay.toPointedCone_injective h1⟩
  exact ⟨Equiv.ofBijective F ⟨hF, hFs⟩, fun ρ => rfl⟩

/-- The images of the cones of a fan under an injective compatible map form a fan. -/
private theorem exists_fan_map {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
    [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
    (Φ : Fan i) (hi' : IsIntegralLattice i') (f : N →+ N') (g : V →ₗ[ℝ] V')
    (hfg : ∀ n, g (i n) = i' (f n)) (hg : Function.Injective g) :
    ∃ Ψ : Fan i', Ψ.cones = PointedCone.map g '' Φ.cones := by
  have hinj : Function.Injective (g.restrictScalars {c : ℝ // 0 ≤ c}) := hg
  refine ⟨⟨hi', PointedCone.map g '' Φ.cones, Φ.finite_cones.image _, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact (Φ.isToricCone hσ).map hfg hg
  · rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    have h1 : PointedCone.map g (PointedCone.comap g τ) = τ := by
      refine le_antisymm (Submodule.map_comap_le _ _) fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := hτ.le hx
      exact ⟨y, hx, rfl⟩
    refine ⟨PointedCone.comap g τ, Φ.mem_of_isFaceOf hσ ?_, h1⟩
    exact PointedCone.IsFaceOf.of_map_injective hg (h1.symm ▸ hτ)
  · rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    have h1 : PointedCone.map g σ ⊓ PointedCone.map g τ = PointedCone.map g (σ ⊓ τ) :=
      (Submodule.map_inf (g.restrictScalars {c : ℝ // 0 ≤ c}) hinj).symm
    rw [h1]
    exact (Φ.inf_isFaceOf_left hσ hτ).map g hg

/-- Extending coordinates from a face in two steps is extending them in one step. -/
private theorem faceExtend_faceExtend {K : ConeComplex.{0}} {e d c : K.Cell}
    (h₁ : K.rays e ⊆ K.rays d) (h₂ : K.rays d ⊆ K.rays c) (v : K.rays e → ℝ) :
    ConeComplex.faceExtend h₂ (ConeComplex.faceExtend h₁ v) =
      ConeComplex.faceExtend (h₁.trans h₂) v := by
  classical
  funext r
  rw [ConeComplex.faceExtend_apply, ConeComplex.faceExtend_apply]
  by_cases hd : r.1 ∈ K.rays d
  · rw [dite_eq_left hd, ConeComplex.faceExtend_apply]
  · rw [dite_eq_right hd, dite_eq_right fun he => hd (h₁ he)]

/-- Let `g` realize `Δ` and let `Δf` subdivide the boundary complex of the source. There is a
regular subdivision of the target complex refining `Δ` whose cones inside a cone `σ` of `Δ` are
the cones of `Δf` over the source cell of `σ`, carried into `σ` ray by ray. -/
@[blueprint "exists_composite_subdivision"]
theorem exists_composite_subdivision {W₂ W₃ : Over 𝐒}
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    [Smooth W₂.hom]
    [IsIntegral W₃.left] [IsSeparated W₃.hom] [LocallyOfFiniteType W₃.hom] [QuasiCompact W₃.hom]
    {U₃ : W₃.left.Opens} {hK : (toroidalBoundaryComplex W₃.left (U₃ : Set W₃.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {g : W₂ ⟶ W₃}
    (hg : RealizesSubdivision W₃ W₂ U₃ hK Δ g) (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (U₂ : W₂.left.Opens) (hU₂ : U₂ = g.left ⁻¹ᵁ U₃) (hU : IsToroidalEmbedding W₂ U₂)
    (hK₂ : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (Δf : (ConeComplex.mk _ hK₂).Subdivision) (hΔf : ∀ d, (Δf.fan d).IsRegular) :
    ∃ D : (ConeComplex.mk _ hK).Subdivision, (∀ c, (D.fan c).IsSubdivision (Δ.fan c)) ∧
      (∀ c, (D.fan c).IsRegular) ∧
      ∀ (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones),
        ∃ (k : Type) (_ : Finite k)
          (L : (ToricRay σ.1 → ℤ) × (k → ℤ) ≃+ ((ConeComplex.mk _ hK).rays c → ℤ))
          (LR : ((ToricRay σ.1 → ℝ) × (k → ℝ)) ≃ₗ[ℝ] ((ConeComplex.mk _ hK).rays c → ℝ))
          (d : (ConeComplex.mk _ hK₂).Cell) (e : ToricRay σ.1 ≃ (ConeComplex.mk _ hK₂).rays d),
          (∀ x y, LR ((Int.castAddHom ℝ).compLeft _ x, (Int.castAddHom ℝ).compLeft _ y) =
            (Int.castAddHom ℝ).compLeft _ (L (x, y))) ∧
          PointedCone.map LR.toLinearMap
            ((PointedCone.positive ℝ (ToricRay σ.1 → ℝ)).prod (⊥ : PointedCone ℝ (k → ℝ))) =
              σ.1 ∧
          (∀ [DecidableEq (ToricRay σ.1)] (ρ : ToricRay σ.1),
            LR (Pi.single ρ 1, 0) ∈ ρ.toPointedCone) ∧
          (∀ (ρ : ToricRay σ.1) (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
            (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
            (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
            (ConeComplex.mk _ hK).faceLE c₁ c →
            ρ.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr) →
            (toroidalBoundaryComplex.component (e ρ).1 : Set W₂.left) =
              closure (hg.stratum c₁ τ₁ hτ₁)) ∧
          (∀ (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
            (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
            (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
            (ConeComplex.mk _ hK).faceLE c₁ c →
            σ.1 = τ₁.1.map (ConeComplex.faceExtend hr) →
            hg.stratum c₁ τ₁ hτ₁ ⊆ toroidalBoundaryComplex.carrier d) ∧
          {κ | κ ∈ (D.fan c).cones ∧ κ ≤ σ.1} =
            PointedCone.map (LR.toLinearMap ∘ₗ
              LinearMap.inl ℝ (ToricRay σ.1 → ℝ) (k → ℝ) ∘ₗ
              (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap) '' (Δf.fan d).cones := by
  classical
  have := hK.finite_ray
  have := hK₂.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  let _ : ∀ d : (ConeComplex.mk _ hK₂).Cell, Fintype ((ConeComplex.mk _ hK₂).rays d) :=
    fun d => Fintype.ofFinite _
  obtain ⟨-, -, hrefl, htrans, -, hmono, -, -⟩ := PreConeComplex.isRegular_iff.1 hK
  obtain ⟨-, -, -, -, -, hmono₂, hface₂, -⟩ := PreConeComplex.isRegular_iff.1 hK₂
  -- The data of one cone.
  have hdata (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) :
      ∃ (k : Type) (_ : Finite k)
        (L : (ToricRay σ.1 → ℤ) × (k → ℤ) ≃+ ((ConeComplex.mk _ hK).rays c → ℤ))
        (LR : ((ToricRay σ.1 → ℝ) × (k → ℝ)) ≃ₗ[ℝ] ((ConeComplex.mk _ hK).rays c → ℝ))
        (d : (ConeComplex.mk _ hK₂).Cell) (e : ToricRay σ.1 ≃ (ConeComplex.mk _ hK₂).rays d),
        (∀ x y, LR ((Int.castAddHom ℝ).compLeft _ x, (Int.castAddHom ℝ).compLeft _ y) =
          (Int.castAddHom ℝ).compLeft _ (L (x, y))) ∧
        PointedCone.map LR.toLinearMap
          ((PointedCone.positive ℝ (ToricRay σ.1 → ℝ)).prod (⊥ : PointedCone ℝ (k → ℝ))) =
            σ.1 ∧
        (∀ ρ : ToricRay σ.1, LR (Pi.single ρ 1, 0) =
          (Int.castAddHom ℝ).compLeft _ (primitiveGenerator (Δ.fan c).lattice
            ((Δ.fan c).isToricCone σ.2) ρ)) ∧
        (∀ (ρ : ToricRay σ.1) (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
          (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
          (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
          (ConeComplex.mk _ hK).faceLE c₁ c →
          ρ.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr) →
          (toroidalBoundaryComplex.component (e ρ).1 : Set W₂.left) =
            closure (hg.stratum c₁ τ₁ hτ₁)) ∧
        ∀ (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
          (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
          (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
          (ConeComplex.mk _ hK).faceLE c₁ c →
          σ.1 = τ₁.1.map (ConeComplex.faceExtend hr) →
          hg.stratum c₁ τ₁ hτ₁ ⊆ toroidalBoundaryComplex.carrier d := by
    have hσr : IsRegularCone ((Int.castAddHom ℝ).compLeft ((ConeComplex.mk _ hK).rays c)) σ.1 :=
      Fan.isRegular_iff.1 (hΔ c) _ σ.2
    obtain ⟨k, hk, _, L, LR, hL, hprim, hσ⟩ := exists_orthant_coordinates (Δ.fan c).lattice hσr
    obtain ⟨c₀, hr₀, τ, hle₀, hστ, hτ⟩ := Δ.exists_interior_face_cone c σ
    obtain ⟨d, eτ, hsub, hcomp⟩ := exists_stratum_boundary_cell hg hΔ U₂ hU₂ c₀ τ hτ
    have hinj : Function.Injective (ConeComplex.faceExtend hr₀) :=
      Function.LeftInverse.injective (ConeComplex.funLeft_faceExtend hr₀)
    obtain ⟨m, hm⟩ := exists_toricRay_map_equiv (ConeComplex.faceExtend hr₀) hinj τ.1 σ.1 hστ
    refine ⟨k, hk, L, LR, d, m.symm.trans eτ, hL, hσ, fun ρ => hprim ρ, ?_, ?_⟩
    · intro ρ c₁ τ₁ hτ₁ hr hle hρ
      obtain ⟨ρ₀, rfl⟩ := m.surjective ρ
      rw [Equiv.trans_apply, m.symm_apply_apply]
      obtain ⟨c₂, hr₂, τ₂, hle₂, hρ₂, hτ₂⟩ := Δ.exists_interior_face_cone c₀
        ⟨ρ₀.toPointedCone, (Δ.fan c₀).mem_of_isFaceOf τ.2 ρ₀.val.isFaceOf⟩
      rw [hcomp ρ₀ c₂ τ₂ hτ₂ hr₂ hle₂ hρ₂]
      have h1 : τ₂.1.map (ConeComplex.faceExtend (hr₂.trans hr₀)) =
          τ₁.1.map (ConeComplex.faceExtend hr) := by
        have hρ₂' : ρ₀.toPointedCone = τ₂.1.map (ConeComplex.faceExtend hr₂) := hρ₂
        rw [← hρ, hm, hρ₂', PointedCone.map_map]
        refine congrArg (fun f => PointedCone.map f τ₂.1) (LinearMap.ext fun v => ?_)
        exact (faceExtend_faceExtend hr₂ hr₀ v).symm
      exact Δ.interior_face_cone_unique c
        (fun c' τ' hτ' => closure (hg.stratum c' τ' hτ'))
        (htrans _ _ _ hle₂ hle₀) hle hτ₂ hτ₁ h1
    · intro c₁ τ₁ hτ₁ hr hle hσ₁
      have h1 : hg.stratum c₀ τ hτ = hg.stratum c₁ τ₁ hτ₁ :=
        Δ.interior_face_cone_unique c (fun c' τ' hτ' => hg.stratum c' τ' hτ') hle₀ hle hτ hτ₁
          (hστ.symm.trans hσ₁)
      exact h1 ▸ hsub
  choose k hk L LR d e hL hσ hprim hcomp hcarrier using hdata
  have hk' := hk
  let h (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) :
      ((ConeComplex.mk _ hK₂).rays (d c σ) → ℝ) →ₗ[ℝ] ((ConeComplex.mk _ hK).rays c → ℝ) :=
    (LR c σ).toLinearMap ∘ₗ LinearMap.inl ℝ (ToricRay σ.1 → ℝ) (k c σ → ℝ) ∘ₗ
      (LinearEquiv.funCongrLeft ℝ ℝ (e c σ)).toLinearMap
  have hinj (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) :
      Function.Injective (h c σ) :=
    (LR c σ).injective.comp (LinearMap.inl_injective.comp
      (LinearEquiv.funCongrLeft ℝ ℝ (e c σ)).injective)
  have hsingle (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) (ρ : ToricRay σ.1) :
      h c σ (Pi.single (e c σ ρ) 1) = (Int.castAddHom ℝ).compLeft _
        (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone σ.2) ρ) := by
    have h1 : LinearEquiv.funCongrLeft ℝ ℝ (e c σ) (Pi.single (e c σ ρ) 1) = Pi.single ρ 1 := by
      funext ρ'
      rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      simp [Pi.single_apply]
    change LR c σ (LinearEquiv.funCongrLeft ℝ ℝ (e c σ) (Pi.single (e c σ ρ) 1), 0) = _
    rw [h1]
    exact hprim c σ ρ
  have hfan (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) :
      ∃ Ψ : Fan ((ConeComplex.mk _ hK).cellLattice c),
        Ψ.cones = PointedCone.map (h c σ) '' (Δf.fan (d c σ)).cones := by
    refine exists_fan_map (Δf.fan (d c σ)) (Δ.fan c).lattice
      { toFun := fun x => L c σ (x ∘ e c σ, 0)
        map_zero' := by
          rw [show ((0 : (ConeComplex.mk _ hK₂).rays (d c σ) → ℤ) ∘ e c σ) = 0 from rfl]
          exact map_zero (L c σ)
        map_add' := fun x y => by
          rw [← map_add, Prod.mk_add_mk, add_zero]
          rfl } (h c σ) (fun x => ?_) (hinj c σ)
    change LR c σ (LinearEquiv.funCongrLeft ℝ ℝ (e c σ) ((Int.castAddHom ℝ).compLeft _ x), 0) =
      (Int.castAddHom ℝ).compLeft _ (L c σ (x ∘ e c σ, 0))
    rw [← hL c σ, map_zero]
    rfl
  choose Ψ hΨ using hfan
  -- The image of the orthant is the cone.
  have hpos (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) :
      PointedCone.map (h c σ) (PointedCone.positive ℝ
        ((ConeComplex.mk _ hK₂).rays (d c σ) → ℝ)) = σ.1 := by
    refine Eq.trans ?_ (hσ c σ)
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (e c σ) x, 0), ⟨?_, zero_mem _⟩, rfl⟩
      exact (PointedCone.mem_positive ℝ _).2 fun ρ =>
        (PointedCone.mem_positive ℝ _).1 hx (e c σ ρ)
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      obtain rfl : b = 0 := (Submodule.mem_bot _).1 hb
      refine ⟨a ∘ (e c σ).symm, (PointedCone.mem_positive ℝ _).2 fun r =>
        (PointedCone.mem_positive ℝ _).1 ha _, ?_⟩
      change LR c σ (LinearEquiv.funCongrLeft ℝ ℝ (e c σ) (a ∘ (e c σ).symm), 0) = LR c σ (a, 0)
      have h1 : LinearEquiv.funCongrLeft ℝ ℝ (e c σ) (a ∘ (e c σ).symm) = a := by
        funext ρ
        rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_apply,
          (e c σ).symm_apply_apply]
      rw [h1]
  have hsupp (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) :
      (Ψ c σ).support = (σ.1 : Set ((ConeComplex.mk _ hK).rays c → ℝ)) := by
    have h1 : (σ.1 : Set ((ConeComplex.mk _ hK).rays c → ℝ)) =
        h c σ '' (Δf.fan (d c σ)).support := by
      rw [Δf.support_eq, ← hpos c σ]
      rfl
    rw [h1]
    ext v
    rw [(Ψ c σ).mem_support, hΨ]
    constructor
    · rintro ⟨_, ⟨κ, hκ, rfl⟩, x, hx, rfl⟩
      exact ⟨x, (Δf.fan (d c σ)).mem_support.2 ⟨κ, hκ, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨κ, hκ, hxκ⟩ := (Δf.fan (d c σ)).mem_support.1 hx
      exact ⟨_, ⟨κ, hκ, rfl⟩, x, hxκ, rfl⟩
  have hreg (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) : (Ψ c σ).IsRegular := by
    rw [Fan.isRegular_iff]
    intro κ' hκ'
    rw [hΨ] at hκ'
    obtain ⟨κ, hκ, rfl⟩ := hκ'
    have h1 : IsRegularCone ((Int.castAddHom ℝ).compLeft _) κ :=
      Fan.isRegular_iff.1 (hΔf (d c σ)) _ hκ
    have h2 := IsRegularCone.map_equiv (i' := (Int.castAddHom ℝ).compLeft (ToricRay σ.1))
      (f := (LinearEquiv.funCongrLeft ℤ ℤ (e c σ)).toAddEquiv)
      (e := LinearEquiv.funCongrLeft ℝ ℝ (e c σ)) (fun _ => rfl) h1
    have := Fintype.ofFinite (k c σ)
    have h3 := h2.prod (isRegularCone_bot (isIntegralLattice_intCast_compLeft (k c σ)))
    have h4 := IsRegularCone.map_equiv (i' := (Int.castAddHom ℝ).compLeft _) (f := L c σ)
      (e := LR c σ) (fun x => hL c σ x.1 x.2) h3
    have h5 : PointedCone.map (h c σ) κ = PointedCone.map (LR c σ).toLinearMap
        (Submodule.prod (PointedCone.map (LinearEquiv.funCongrLeft ℝ ℝ (e c σ)).toLinearMap κ)
          ⊥) := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(LinearEquiv.funCongrLeft ℝ ℝ (e c σ) x, 0), ⟨⟨x, hx, rfl⟩, zero_mem _⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨x, hx, rfl⟩, hb⟩, rfl⟩
        obtain rfl : b = 0 := (Submodule.mem_bot _).1 hb
        exact ⟨x, hx, rfl⟩
    rw [h5]
    exact h4
  -- Cones of one fan inside the image of another are carried from the source face.
  have key (c c' : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones) (σ' : (Δ.fan c').cones)
      (ι : ((ConeComplex.mk _ hK).rays c' → ℝ) →ₗ[ℝ] ((ConeComplex.mk _ hK).rays c → ℝ))
      (hx : ∃ x, x ∈ toroidalBoundaryComplex.carrier (d c σ) ∧
        x ∈ closure (toroidalBoundaryComplex.carrier (d c' σ')))
      (hray : ∀ ρ' : ToricRay σ'.1, ∃ ρ : ToricRay σ.1,
        ι (h c' σ' (Pi.single (e c' σ' ρ') 1)) = h c σ (Pi.single (e c σ ρ) 1) ∧
          (e c σ ρ).1 = (e c' σ' ρ').1) :
      {κ | κ ∈ (Ψ c σ).cones ∧ κ ≤ PointedCone.map ι σ'.1} =
        PointedCone.map ι '' (Ψ c' σ').cones := by
    have hsubrays : (ConeComplex.mk _ hK₂).rays (d c' σ') ⊆
        (ConeComplex.mk _ hK₂).rays (d c σ) := by
      intro a ha
      let ρ' := (e c' σ').symm ⟨a, ha⟩
      obtain ⟨ρ, -, h1⟩ := hray ρ'
      have h2 : (e c' σ' ρ').1 = a := congrArg Subtype.val ((e c' σ').apply_symm_apply _)
      rw [h2] at h1
      exact h1 ▸ (e c σ ρ).2
    have hfle : (ConeComplex.mk _ hK₂).faceLE (d c' σ') (d c σ) := by
      obtain ⟨d'', ⟨hd'', hr''⟩, -⟩ := hface₂ (d c σ) _ hsubrays
      obtain ⟨x, hx1, hx2⟩ := hx
      have h1 : x ∈ closure (toroidalBoundaryComplex.carrier d'') :=
        (toroidalBoundaryComplex.faceLE_iff _ _).1 hd'' hx1
      obtain rfl : d'' = d c' σ' :=
        toroidalBoundaryComplex_eq_of_mem_closure_of_rays_eq W₂ U₂ hU x d'' (d c' σ') hr'' h1 hx2
      exact hd''
    have hlin : h c σ ∘ₗ ConeComplex.faceExtend hsubrays = ι ∘ₗ h c' σ' := by
      refine (Pi.basisFun ℝ _).ext fun a => ?_
      rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      let ρ' := (e c' σ').symm a
      have ha : e c' σ' ρ' = a := (e c' σ').apply_symm_apply a
      obtain ⟨ρ, h1, h2⟩ := hray ρ'
      rw [ha] at h1 h2
      have h3 : ConeComplex.faceExtend hsubrays (Pi.single a 1) = Pi.single (e c σ ρ) 1 := by
        funext r
        rw [ConeComplex.faceExtend_apply]
        by_cases hr : r.1 ∈ (ConeComplex.mk _ hK₂).rays (d c' σ')
        · rw [dite_eq_left hr]
          have hiff : (⟨r.1, hr⟩ : (ConeComplex.mk _ hK₂).rays (d c' σ')) = a ↔
              r = e c σ ρ := by
            rw [Subtype.ext_iff, Subtype.ext_iff, h2]
          simp only [Pi.single_apply, hiff]
        · rw [dite_eq_right hr, Pi.single_eq_of_ne]
          rintro rfl
          exact hr (h2 ▸ a.2)
      rw [h3]
      exact h1.symm
    have hrest (κ : PointedCone ℝ ((ConeComplex.mk _ hK₂).rays (d c σ) → ℝ))
        (hκ : ∀ v ∈ κ, ∀ r : (ConeComplex.mk _ hK₂).rays (d c σ),
          r.1 ∉ (ConeComplex.mk _ hK₂).rays (d c' σ') → v r = 0) :
        PointedCone.map ι (PointedCone.map (h c' σ')
          (κ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsubrays)))) =
          PointedCone.map (h c σ) κ := by
      rw [PointedCone.map_map, ← hlin, ← PointedCone.map_map,
        ConeComplex.map_faceExtend_restrict hsubrays hκ]
    have hiff (κ : PointedCone ℝ ((ConeComplex.mk _ hK₂).rays (d c σ) → ℝ))
        (hκ : κ ∈ (Δf.fan (d c σ)).cones) :
        PointedCone.map (h c σ) κ ≤ PointedCone.map ι σ'.1 ↔
          ∀ v ∈ κ, ∀ r : (ConeComplex.mk _ hK₂).rays (d c σ),
            r.1 ∉ (ConeComplex.mk _ hK₂).rays (d c' σ') → v r = 0 := by
      have h1 : PointedCone.map ι σ'.1 = PointedCone.map (h c σ) (PointedCone.map
          (ConeComplex.faceExtend hsubrays) (PointedCone.positive ℝ _)) := by
        rw [← hpos c' σ', PointedCone.map_map, ← hlin, PointedCone.map_map]
      rw [h1]
      constructor
      · intro hle v hv r hr
        obtain ⟨w, ⟨u, -, hu⟩, hwv⟩ := hle ⟨v, hv, rfl⟩
        obtain rfl := hinj c σ hwv
        rw [← hu]
        change ConeComplex.faceExtend hsubrays u r = 0
        rw [ConeComplex.faceExtend_apply, dite_eq_right hr]
      · rintro hsup _ ⟨v, hv, rfl⟩
        refine ⟨v, ⟨LinearMap.funLeft ℝ ℝ (Set.inclusion hsubrays) v, ?_,
          ConeComplex.faceExtend_funLeft hsubrays (hsup v hv)⟩, rfl⟩
        have h2 : v ∈ (Δf.fan (d c σ)).support := (Δf.fan (d c σ)).mem_support.2 ⟨κ, hκ, hv⟩
        rw [Δf.support_eq] at h2
        exact (PointedCone.mem_positive ℝ _).2 fun r =>
          (PointedCone.mem_positive ℝ _).1 h2 _
    have hcompat := Δf.face_compat (d c σ) (d c' σ') hsubrays hfle
    ext κ'
    rw [Set.mem_ofPred_eq, hΨ, hΨ, hcompat]
    constructor
    · rintro ⟨⟨κ, hκ, rfl⟩, hle⟩
      have h1 := (hiff κ hκ).1 hle
      exact ⟨_, ⟨_, ⟨κ, ⟨hκ, h1⟩, rfl⟩, rfl⟩, hrest κ h1⟩
    · rintro ⟨_, ⟨_, ⟨κ, ⟨hκ, h1⟩, rfl⟩, rfl⟩, rfl⟩
      rw [hrest κ h1]
      exact ⟨⟨κ, hκ, rfl⟩, (hiff κ hκ).2 h1⟩
  have hstratum (c : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c).cones)
      (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c, 0 < v r) :
      (hg.stratum c τ hτ).Nonempty :=
    closure_nonempty_iff.1 (hg.isConnected_closure_stratum hΔ c τ hτ).nonempty
  have hcompat (c : (ConeComplex.mk _ hK).Cell) (σ τ : (Δ.fan c).cones)
      (hτσ : τ.1.IsFaceOf σ.1) :
      (Ψ c τ).cones = {κ | κ ∈ (Ψ c σ).cones ∧ κ ≤ τ.1} := by
    have h1 := key c c σ τ LinearMap.id ?_ ?_
    · rw [PointedCone.map_id] at h1
      rw [h1]
      simp only [PointedCone.map_id, Set.image_id']
    · obtain ⟨c₀, hr₀, τ₀, hle₀, hστ, hτ₀⟩ := Δ.exists_interior_face_cone c σ
      have hinj₀ : Function.Injective (ConeComplex.faceExtend hr₀) :=
        Function.LeftInverse.injective (ConeComplex.funLeft_faceExtend hr₀)
      have h2 : PointedCone.comap (ConeComplex.faceExtend hr₀) τ.1 ≤ τ₀.1 := by
        intro v hv
        obtain ⟨w, hw, hwv⟩ := (hστ ▸ hτσ.le) hv
        exact hinj₀ hwv ▸ hw
      have h3 : PointedCone.map (ConeComplex.faceExtend hr₀)
          (PointedCone.comap (ConeComplex.faceExtend hr₀) τ.1) = τ.1 := by
        refine le_antisymm (Submodule.map_comap_le _ _) fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := (hστ ▸ hτσ.le) hx
        exact ⟨y, hx, rfl⟩
      have h4 : (PointedCone.comap (ConeComplex.faceExtend hr₀) τ.1).IsFaceOf τ₀.1 := by
        refine PointedCone.IsFaceOf.of_map_injective hinj₀ ?_
        rw [h3, ← hστ]
        exact hτσ
      let τ' : (Δ.fan c₀).cones := ⟨_, (Δ.fan c₀).mem_of_isFaceOf τ₀.2 h4⟩
      obtain ⟨c₁, hr₁, τ₁, hle₁, hτ'τ, hτ₁⟩ := Δ.exists_interior_face_cone c₀ τ'
      have h5 : τ.1 = τ₁.1.map (ConeComplex.faceExtend (hr₁.trans hr₀)) := by
        have h6 : PointedCone.comap (ConeComplex.faceExtend hr₀) τ.1 =
            τ₁.1.map (ConeComplex.faceExtend hr₁) := hτ'τ
        rw [← h3, h6, PointedCone.map_map]
        refine congrArg (fun f => PointedCone.map f τ₁.1) (LinearMap.ext fun v => ?_)
        exact faceExtend_faceExtend hr₁ hr₀ v
      obtain ⟨x, hx⟩ := hstratum c₀ τ₀ hτ₀
      refine ⟨x, hcarrier c σ c₀ τ₀ hτ₀ hr₀ hle₀ hστ hx, ?_⟩
      have h7 := stratum_subset_closure_stratum hg hΔ c₀ τ₀ τ' hτ₀ h4 c₁ τ₁ hτ₁ hr₁ hle₁
        hτ'τ hx
      exact closure_mono (hcarrier c τ c₁ τ₁ hτ₁ (hr₁.trans hr₀) (htrans _ _ _ hle₁ hle₀) h5) h7
    · intro ρ'
      let ρ := ToricRay.faceEmbedding hτσ ρ'
      refine ⟨ρ, ?_, ?_⟩
      · rw [LinearMap.id_apply, hsingle, hsingle,
          primitiveGenerator_faceEmbedding (Δ.fan c).lattice ((Δ.fan c).isToricCone σ.2) hτσ]
      · obtain ⟨c₁, hr₁, τ₁, hle₁, hρ, hτ₁⟩ := Δ.exists_interior_face_cone c
          ⟨ρ'.toPointedCone, (Δ.fan c).mem_of_isFaceOf τ.2 ρ'.val.isFaceOf⟩
        have hρ' : ρ.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr₁) :=
          (ToricRay.toPointedCone_faceEmbedding hτσ ρ').trans hρ
        refine toroidalBoundaryComplex.component_injective
          (TopologicalSpace.IrreducibleCloseds.ext ?_)
        rw [hcomp c σ ρ c₁ τ₁ hτ₁ hr₁ hle₁ hρ', hcomp c τ ρ' c₁ τ₁ hτ₁ hr₁ hle₁ hρ]
  have hcell (c c' : (ConeComplex.mk _ hK).Cell)
      (hr : (ConeComplex.mk _ hK).rays c' ⊆ (ConeComplex.mk _ hK).rays c)
      (hle : (ConeComplex.mk _ hK).faceLE c' c) (σ : (Δ.fan c).cones) (σ' : (Δ.fan c').cones)
      (hsup : ∀ v ∈ σ.1, ∀ r : (ConeComplex.mk _ hK).rays c,
        r.1 ∉ (ConeComplex.mk _ hK).rays c' → v r = 0)
      (hσσ : σ'.1 = σ.1.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hr))) :
      (Ψ c' σ').cones =
        (fun κ => κ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hr))) '' (Ψ c σ).cones := by
    have hσfe : σ.1 = PointedCone.map (ConeComplex.faceExtend hr) σ'.1 := by
      rw [hσσ, ConeComplex.map_faceExtend_restrict hr hsup]
    have hinjf : Function.Injective (ConeComplex.faceExtend hr) :=
      Function.LeftInverse.injective (ConeComplex.funLeft_faceExtend hr)
    obtain ⟨m, hm⟩ := exists_toricRay_map_equiv (ConeComplex.faceExtend hr) hinjf σ'.1 σ.1 hσfe
    obtain ⟨c₀, hr₀, τ₀, hle₀, hστ, hτ₀⟩ := Δ.exists_interior_face_cone c' σ'
    have hσ₀ : σ.1 = τ₀.1.map (ConeComplex.faceExtend (hr₀.trans hr)) := by
      rw [hσfe, hστ, PointedCone.map_map]
      refine congrArg (fun f => PointedCone.map f τ₀.1) (LinearMap.ext fun v => ?_)
      exact faceExtend_faceExtend hr₀ hr v
    have h1 := key c c' σ σ' (ConeComplex.faceExtend hr) ?_ ?_
    · rw [← hσfe] at h1
      have h2 : {κ | κ ∈ (Ψ c σ).cones ∧ κ ≤ σ.1} = (Ψ c σ).cones := by
        refine Set.ext fun κ => ⟨fun h => h.1, fun h => ⟨h, fun v hv => ?_⟩⟩
        exact (hsupp c σ).le ((Ψ c σ).mem_support.2 ⟨κ, h, hv⟩)
      rw [← h2, h1, Set.image_image]
      have h3 (κ : PointedCone ℝ ((ConeComplex.mk _ hK).rays c' → ℝ)) :
          PointedCone.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hr))
            (PointedCone.map (ConeComplex.faceExtend hr) κ) = κ := by
        rw [PointedCone.map_map]
        have h4 : (LinearMap.funLeft ℝ ℝ (Set.inclusion hr)) ∘ₗ ConeComplex.faceExtend hr =
            LinearMap.id := LinearMap.ext (ConeComplex.funLeft_faceExtend hr)
        rw [h4, PointedCone.map_id]
      simp only [h3, Set.image_id']
    · obtain ⟨x, hx⟩ := hstratum c₀ τ₀ hτ₀
      exact ⟨x, hcarrier c σ c₀ τ₀ hτ₀ (hr₀.trans hr) (htrans _ _ _ hle₀ hle) hσ₀ hx,
        subset_closure (hcarrier c' σ' c₀ τ₀ hτ₀ hr₀ hle₀ hστ hx)⟩
    · intro ρ'
      refine ⟨m ρ', ?_, ?_⟩
      · rw [hsingle, hsingle]
        have h2 : IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft _) (m ρ')
            (ConeComplex.faceExtendInt hr (primitiveGenerator (Δ.fan c').lattice
              ((Δ.fan c').isToricCone σ'.2) ρ')) := by
          have h3 : (Int.castAddHom ℝ).compLeft _ (ConeComplex.faceExtendInt hr
              (primitiveGenerator (Δ.fan c').lattice ((Δ.fan c').isToricCone σ'.2) ρ')) =
              ConeComplex.faceExtend hr ((Int.castAddHom ℝ).compLeft _
                (primitiveGenerator (Δ.fan c').lattice ((Δ.fan c').isToricCone σ'.2) ρ')) := by
            funext r
            change ((ConeComplex.faceExtendInt hr _ r : ℤ) : ℝ) = ConeComplex.faceExtend hr _ r
            rw [ConeComplex.faceExtend_apply, ConeComplex.faceExtendInt_apply]
            split_ifs <;> simp
          refine isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩
          · rw [h3]
            change _ ∈ (m ρ').toPointedCone
            rw [hm]
            exact ⟨_, primitiveGenerator_mem _ _ ρ', rfl⟩
          · obtain ⟨φ, hφ⟩ := TauCeti.isPrimitive_def.1 (primitiveGenerator_isPrimitive
              (Δ.fan c').lattice ((Δ.fan c').isToricCone σ'.2) ρ')
            refine TauCeti.isPrimitive_def.2 ⟨φ.comp (LinearMap.funLeft ℤ ℤ
              (Set.inclusion hr)), ?_⟩
            refine Eq.trans (congrArg φ (funext fun r => ?_)) hφ
            change ConeComplex.faceExtendInt hr _ (Set.inclusion hr r) = _
            rw [ConeComplex.faceExtendInt_apply, dite_eq_left (show (Set.inclusion hr r).1 ∈
              (ConeComplex.mk _ hK).rays c' from r.2)]
        rw [← h2.eq_primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone σ.2)]
        funext r
        change ConeComplex.faceExtend hr _ r = ((ConeComplex.faceExtendInt hr _ r : ℤ) : ℝ)
        rw [ConeComplex.faceExtend_apply, ConeComplex.faceExtendInt_apply]
        split_ifs <;> simp
      · obtain ⟨c₁, hr₁, τ₁, hle₁, hρ, hτ₁⟩ := Δ.exists_interior_face_cone c'
          ⟨ρ'.toPointedCone, (Δ.fan c').mem_of_isFaceOf σ'.2 ρ'.val.isFaceOf⟩
        have hρm : (m ρ').toPointedCone = τ₁.1.map (ConeComplex.faceExtend (hr₁.trans hr)) := by
          have h2 : ρ'.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr₁) := hρ
          rw [hm, h2, PointedCone.map_map]
          refine congrArg (fun f => PointedCone.map f τ₁.1) (LinearMap.ext fun v => ?_)
          exact faceExtend_faceExtend hr₁ hr v
        refine toroidalBoundaryComplex.component_injective
          (TopologicalSpace.IrreducibleCloseds.ext ?_)
        rw [hcomp c σ (m ρ') c₁ τ₁ hτ₁ (hr₁.trans hr) (htrans _ _ _ hle₁ hle) hρm,
          hcomp c' σ' ρ' c₁ τ₁ hτ₁ hr₁ hle₁ hρ]
  obtain ⟨D, hD, hDσ, hDreg⟩ := Δ.exists_of_cone_fans Ψ hsupp hcompat hcell
  refine ⟨D, hD, hDreg hreg, fun c σ => ⟨k c σ, hk c σ, L c σ, LR c σ, d c σ, e c σ, hL c σ,
    hσ c σ, fun ρ => ?_, hcomp c σ, hcarrier c σ, (hDσ c σ).trans (hΨ c σ)⟩⟩
  have h1 := hprim c σ ρ
  have h2 : (Int.castAddHom ℝ).compLeft _
      (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone σ.2) ρ) ∈ ρ.toPointedCone :=
    primitiveGenerator_mem (Δ.fan c).lattice ((Δ.fan c).isToricCone σ.2) ρ
  rw [← h1] at h2
  convert h2

end HodgeAtoms
